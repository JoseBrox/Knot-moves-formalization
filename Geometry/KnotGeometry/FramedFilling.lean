import KnotGeometry.SphereFilling
import KnotGeometry.LinkFilling

/-!
Topological surgery defined independently of diagrams: remove the open
interiors of disjoint embedded solid tori and attach new solid tori
by the specified boundary maps. A parametrized tube incorporates a
framing; its integer relative to a preferred longitude is not yet
computed from a projection.

This is infrastructure for the semantic target, not a declaration that
any of the diagram rules preserves that target.
-/
noncomputable section

namespace KnotGeometry

open Set

def tubeInterior : Set Torus := {t | ‖(t.1 : ℂ)‖ < 1}

/-- A finite collection of disjoint parametrized topological tubes in
    the ambient space. The open-interior requirement is part of the
    geometric data, not a surgery invariance assumption. -/
structure FramedTubes (X : Type*) (ι : Type*) [TopologicalSpace X] where
  tube : ι → Torus → X
  continuous_tube : ∀ i, Continuous (tube i)
  injective_tube : ∀ i, Function.Injective (tube i)
  component_of_eq : ∀ {i j a b}, tube i a = tube j b → i = j
  interior_open : ∀ i, IsOpen (tube i '' tubeInterior)

namespace FramedTubes

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def removed (L : FramedTubes X ι) : Set X :=
  ⋃ i, L.tube i '' tubeInterior

theorem mem_removed (L : FramedTubes X ι) (x : X) :
    x ∈ L.removed ↔ ∃ i t, ‖(t.1 : ℂ)‖ < 1 ∧ L.tube i t = x := by
  simp [removed,tubeInterior,Set.mem_iUnion,Set.mem_image]

theorem removed_open (L : FramedTubes X ι) : IsOpen L.removed :=
  isOpen_iUnion L.interior_open

abbrev Exterior (L : FramedTubes X ι) := Cut L.removed
abbrev Piece (ι : Type*) := Σ _ : ι, Torus
abbrev Port (ι : Type*) := ι × Boundary

theorem boundary_avoids (L : FramedTubes X ι) (i : ι) (b : Boundary) :
    L.tube i (fillingInclusion b) ∉ L.removed := by
  intro h
  obtain ⟨j,t,ht,he⟩ := (mem_removed L _).mp h
  have e : j = i := L.component_of_eq he
  subst j
  have hh := L.injective_tube i he
  rw [hh] at ht
  change ‖(b.1 : ℂ)‖ < 1 at ht
  rw [circleNorm] at ht
  exact (lt_irrefl (1 : ℝ)) ht

def pieceInclusion (b : Port ι) : Piece ι := ⟨b.1,fillingInclusion b.2⟩

/-- Attaching the old tube in its original parametrization. -/
def originalAttach (L : FramedTubes X ι) (b : Port ι) : Exterior L :=
  ⟨L.tube b.1 (fillingInclusion b.2), L.boundary_avoids b.1 b.2⟩

/-- Surgery exchanges the new meridian and the old framed longitude.
    The actual framing is encoded by the parametrized tube. -/
def surgeryAttach (L : FramedTubes X ι) (b : Port ι) : Exterior L :=
  L.originalAttach (b.1,(b.2.2,b.2.1))

abbrev Restored (L : FramedTubes X ι) := Glued L.originalAttach pieceInclusion
abbrev Filled (L : FramedTubes X ι) := Glued L.surgeryAttach pieceInclusion

/-- Push the entire tube system forward by an actual ambient homeomorphism. -/
def push (L : FramedTubes X ι) (F : X ≃ₜ Y) : FramedTubes Y ι where
  tube := fun i t => F (L.tube i t)
  continuous_tube := fun i => F.continuous.comp (L.continuous_tube i)
  injective_tube := fun i _ _ h => L.injective_tube i (F.injective h)
  component_of_eq := fun h => L.component_of_eq (F.injective h)
  interior_open := by
    intro i
    change IsOpen ((F ∘ L.tube i) '' tubeInterior)
    rw [Set.image_comp]
    exact F.isOpenMap _ (L.interior_open i)

theorem push_removed_iff (L : FramedTubes X ι) (F : X ≃ₜ Y) (y : Y) :
    y ∈ (L.push F).removed ↔ F.symm y ∈ L.removed := by
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    change F (L.tube i t) = y at he
    exact ⟨i,t,ht,by simpa only [F.symm_apply_apply] using congrArg F.symm he⟩
  · rintro ⟨i,t,ht,he⟩
    exact ⟨i,t,ht,by
      change F (L.tube i t) = y
      rw [he,F.apply_symm_apply]⟩

def pushExterior (L : FramedTubes X ι) (F : X ≃ₜ Y) :
    Exterior L ≃ₜ Exterior (L.push F) := by
  let f : Exterior L → Exterior (L.push F) := fun x =>
    ⟨F x,fun h => x.property (by
      have hh := (push_removed_iff L F (F x)).mp h
      simpa only [F.symm_apply_apply] using hh)⟩
  let g : Exterior (L.push F) → Exterior L := fun y =>
    ⟨F.symm y,fun h => y.property ((push_removed_iff L F y).mpr h)⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    exact Subtype.ext (F.symm_apply_apply _)
  · intro y
    exact Subtype.ext (F.apply_symm_apply _)
  · exact (F.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (F.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Actual filling invariance under transport of the parametrized
    tubes. This supplies the geometric consequence of an ambient
    isotopy once its action on the framed tubes has been proved. -/
def filledPush (L : FramedTubes X ι) (F : X ≃ₜ Y) :
    Filled L ≃ₜ Filled (L.push F) :=
  changeGluingBetween L.surgeryAttach (L.push F).surgeryAttach
    pieceInclusion (pushExterior L F) (fun _ => Subtype.ext rfl)

/-! Recover the original ambient space from the original tube gluing.
    The argument is a continuous bijection between compact and
    Hausdorff spaces, not a definition of the topology via the result.
-/

def restoreMap (L : FramedTubes X ι) : Restored L → X :=
  Quot.lift (Sum.elim Subtype.val (fun t : Piece ι => L.tube t.1 t.2))
    (by intro a b h; cases h; rfl)

theorem continuous_restoreMap (L : FramedTubes X ι) : Continuous L.restoreMap := by
  apply continuous_quot_lift
  exact continuous_sum_dom.mpr ⟨continuous_subtype_val,continuous_sigma L.continuous_tube⟩

theorem restore_seam (L : FramedTubes X ι) (x : Exterior L) (i : ι) (t : Torus)
    (h : x.val = L.tube i t) :
    Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inl x) =
      Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inr ⟨i,t⟩) := by
  have hn : ‖(t.1 : ℂ)‖ = 1 := le_antisymm (diskNorm t.1)
    (le_of_not_gt (fun hl => x.property ((mem_removed L x.val).mpr ⟨i,t,hl,h.symm⟩)))
  let b : Boundary := (circleOf t.1.val hn,t.2)
  have ht : fillingInclusion b = t := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  have hx : x = L.originalAttach (i,b) := by
    apply Subtype.ext
    change x.val = L.tube i (fillingInclusion b)
    rw [ht]
    exact h
  calc
    _ = Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inl (L.originalAttach (i,b))) :=
      congrArg (fun u : Exterior L => Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inl u)) hx
    _ = Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inr (pieceInclusion (i,b))) :=
      Quot.sound (Seam.join (i,b))
    _ = _ := congrArg (fun u : Torus =>
      Quot.mk (Seam L.originalAttach pieceInclusion) (Sum.inr ⟨i,u⟩)) ht

theorem restoreMap_injective (L : FramedTubes X ι) : Function.Injective L.restoreMap := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e : x = y := Subtype.ext h
      rw [e]
    | inr y => exact restore_seam L x y.1 y.2 h
  | inr x =>
    cases y with
    | inl y => exact (restore_seam L y x.1 x.2 h.symm).symm
    | inr y =>
      rcases x with ⟨i,t⟩
      rcases y with ⟨j,u⟩
      change L.tube i t = L.tube j u at h
      have e : i = j := L.component_of_eq h
      subst j
      have he := L.injective_tube i h
      rw [he]

theorem restoreMap_surjective (L : FramedTubes X ι) : Function.Surjective L.restoreMap := by
  intro x
  by_cases hx : x ∈ L.removed
  · obtain ⟨i,t,_,he⟩ := (mem_removed L x).mp hx
    exact ⟨Quot.mk _ (.inr ⟨i,t⟩),he⟩
  · exact ⟨Quot.mk _ (.inl ⟨x,hx⟩),rfl⟩

/-- Reattaching the original tubes restores the ambient compact
    Hausdorff space, using the usual quotient topology. -/
def restoredHomeo [CompactSpace X] [T2Space X] [Finite ι] (L : FramedTubes X ι) :
    Restored L ≃ₜ X := by
  letI : CompactSpace (Exterior L) :=
    isCompact_iff_compactSpace.mp L.removed_open.isClosed_compl.isCompact
  exact (Equiv.ofBijective L.restoreMap
    ⟨L.restoreMap_injective,L.restoreMap_surjective⟩).toHomeomorphOfContinuousClosed
      L.continuous_restoreMap L.continuous_restoreMap.isClosedMap

#print axioms boundary_avoids
#print axioms filledPush
#print axioms restoreMap_injective
#print axioms restoredHomeo

end FramedTubes
end KnotGeometry
