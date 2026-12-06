import KnotGeometry.NestedGluing
import KnotGeometry.RelativeMeridianCancellation

/-! Localize the verified core/meridian cancellation in an actual
embedded solid torus in a compact Hausdorff ambient space, retaining
an arbitrary disjoint open cut and all its further attachments.
The local cut and the outer cut are defined independently of the
cancellation. No band-slide or source-specific embedding is assumed. -/
noncomputable section
namespace KnotGeometry.LocalTubeCancellation
open Set FramedTubes
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit)

/-- The interior of an embedded tube is an open chart for purposes of
transporting open sets: use compactness of the entire tube and
injectivity to subtract the image of the closed complement. -/
theorem open_image (S : Set Torus) (hS : IsOpen S) (hSub : S ⊆ tubeInterior) :
    IsOpen (Q.tube () '' S) := by
  have he : Q.tube () '' S = (Q.tube () '' tubeInterior) \ (Q.tube () '' Sᶜ) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,hSub ht,rfl⟩,?_⟩
      rintro ⟨v,hv,he⟩
      exact hv ((Q.injective_tube () he).symm ▸ ht)
    · rintro ⟨⟨t,ht,rfl⟩,hn⟩
      refine ⟨t,?_,rfl⟩
      by_contra ht'
      exact hn ⟨t,ht',rfl⟩
  rw [he]
  exact (Q.interior_open ()).sdiff
    ((Q.continuous_tube ()).isClosedMap _ hS.isClosed_compl)

variable (L : FramedTubes Torus ι)
variable (hin : ∀ i t,L.tube i t ∈ tubeInterior)

/-- The actual inner tubes, composed with the outer embedding. -/
def nestedTube : FramedTubes X ι where
  tube := fun i t => Q.tube () (L.tube i t)
  continuous_tube := fun i => (Q.continuous_tube ()).comp (L.continuous_tube i)
  injective_tube := fun i => (Q.injective_tube ()).comp (L.injective_tube i)
  component_of_eq := fun h => L.component_of_eq (Q.injective_tube () h)
  interior_open := by
    intro i
    change IsOpen ((Q.tube () ∘ L.tube i) '' tubeInterior)
    rw [Set.image_comp]
    apply open_image Q _ (L.interior_open i)
    rintro _ ⟨t,ht,rfl⟩
    exact hin i t

theorem nested_removed_iff (p : X) :
    p ∈ (nestedTube Q L hin).removed ↔ ∃ z ∈ L.removed,Q.tube () z=p := by
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    exact ⟨L.tube i t,(mem_removed L _).mpr ⟨i,t,ht,rfl⟩,he⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,t,ht,rfl⟩ := (mem_removed L z).mp hz
    exact ⟨i,t,ht,rfl⟩

theorem nested_removed_subset : (nestedTube Q L hin).removed ⊆ Q.removed := by
  intro p hp
  obtain ⟨i,t,ht,he⟩ := (mem_removed (nestedTube Q L hin) p).mp hp
  exact (mem_removed Q p).mpr ⟨(),L.tube i t,hin i t,he⟩

variable (U : Set X) (hU : ∀ t,Q.tube () t∉U)

abbrev Outer := Cut (Q.removed∪U)
abbrev Both := Cut ((nestedTube Q L hin).removed∪U)

def outerAttach (b : Boundary) : Outer Q U :=
  CutRestore.original Q U (fun _ => hU) ((),b)

def innerAttach (b : Boundary) : Exterior L :=
  ⟨fillingInclusion b,by
    intro hp
    obtain ⟨i,t,ht,he⟩ := (mem_removed L _).mp hp
    have hh := hin i t
    rw [he] at hh
    change ‖b.1.val‖<1 at hh
    rw [circleNorm] at hh
    exact (lt_irrefl _ hh)⟩

def outerMap (x : Outer Q U) : Both Q L hin U :=
  ⟨x.val,fun hp => hp.elim
    (fun h => x.property (Or.inl (nested_removed_subset Q L hin h)))
    (fun h => x.property (Or.inr h))⟩

def innerMap (x : Exterior L) : Both Q L hin U :=
  ⟨Q.tube () x.val,fun hp => hp.elim
    (fun h => by
      obtain ⟨z,hz,he⟩ := (nested_removed_iff Q L hin _).mp h
      exact x.property ((Q.injective_tube () he) ▸ hz))
    (hU x.val)⟩

abbrev ExteriorJoin := Glued (outerAttach Q U hU) (innerAttach L hin)

def joinMap : ExteriorJoin Q L hin U hU → Both Q L hin U :=
  Quot.lift (Sum.elim (outerMap Q L hin U) (innerMap Q L hin U hU))
    (by intro x y he; cases he; rfl)

theorem joinMap_continuous : Continuous (joinMap Q L hin U hU) := by
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  exact ⟨continuous_subtype_val.subtype_mk _,
    ((Q.continuous_tube ()).comp continuous_subtype_val).subtype_mk _⟩

theorem join_seam (x : Outer Q U) (y : Exterior L) (he : x.val=Q.tube () y.val) :
    Quot.mk (Seam (outerAttach Q U hU) (innerAttach L hin)) (.inl x)=
      Quot.mk (Seam (outerAttach Q U hU) (innerAttach L hin)) (.inr y) := by
  have hn : ‖y.val.1.val‖=1 := le_antisymm (diskNorm y.val.1)
    (le_of_not_gt (fun hl => x.property (Or.inl
      ((mem_removed Q x.val).mpr ⟨(),y.val,hl,he.symm⟩))))
  let b : Boundary := (circleOf y.val.1.val hn,y.val.2)
  have ht : fillingInclusion b=y.val := Prod.ext (Subtype.ext rfl) rfl
  have hx : x=outerAttach Q U hU b := by
    apply Subtype.ext
    change x.val=Q.tube () (fillingInclusion b)
    rw [ht]
    exact he
  have hy : y=innerAttach L hin b := Subtype.ext ht.symm
  rw [hx,hy]
  exact Quot.sound (Seam.join b)

theorem joinMap_injective : Function.Injective (joinMap Q L hin U hU) := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  have he := congrArg Subtype.val h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e : x=y := Subtype.ext he
      rw [e]
    | inr y => exact join_seam Q L hin U hU x y he
  | inr x =>
    cases y with
    | inl y => exact (join_seam Q L hin U hU y x he.symm).symm
    | inr y =>
      have e : x=y := Subtype.ext (Q.injective_tube () he)
      rw [e]

theorem joinMap_surjective : Function.Surjective (joinMap Q L hin U hU) := by
  intro x
  by_cases hx : x.val∈Q.removed
  · obtain ⟨i,t,ht,he⟩ := (mem_removed Q x.val).mp hx
    cases i
    have hn : t∉L.removed := fun h => x.property (Or.inl
      ((nested_removed_iff Q L hin _).mpr ⟨t,h,he⟩))
    exact ⟨Quot.mk _ (.inr ⟨t,hn⟩),Subtype.ext he⟩
  · exact ⟨Quot.mk _ (.inl ⟨x.val,fun h => h.elim hx
        (fun h => x.property (Or.inr h))⟩),Subtype.ext rfl⟩

variable (hopen : IsOpen U)

def exteriorJoin : ExteriorJoin Q L hin U hU ≃ₜ Both Q L hin U := by
  letI : CompactSpace (Outer Q U) :=
    isCompact_iff_compactSpace.mp (Q.removed_open.union hopen).isClosed_compl.isCompact
  letI : CompactSpace (Exterior L) :=
    isCompact_iff_compactSpace.mp L.removed_open.isClosed_compl.isCompact
  exact (Equiv.ofBijective (joinMap Q L hin U hU)
    ⟨joinMap_injective Q L hin U hU,joinMap_surjective Q L hin U hU⟩).toHomeomorphOfContinuousClosed
      (joinMap_continuous Q L hin U hU) (joinMap_continuous Q L hin U hU).isClosedMap

theorem exteriorJoin_outer (x : Outer Q U) :
    exteriorJoin Q L hin U hU hopen (Quot.mk _ (.inl x))=outerMap Q L hin U x := rfl

theorem exteriorJoin_inner (x : Exterior L) :
    exteriorJoin Q L hin U hU hopen (Quot.mk _ (.inr x))=innerMap Q L hin U hU x := rfl

def sourceAttach (b : Port ι) : Both Q L hin U :=
  innerMap Q L hin U hU (L.surgeryAttach b)

abbrev SourceFilling := Glued (sourceAttach Q L hin U hU) pieceInclusion

def innerBoundary (b : Boundary) : Filled L := Quot.mk _ (.inl (innerAttach L hin b))

def splitLocal : SourceFilling Q L hin U hU ≃ₜ
    Glued (outerAttach Q U hU) (innerBoundary L hin) :=
  (changeGluingBetween _ _ _ (exteriorJoin Q L hin U hU hopen).symm
    (fun b => by
      apply (exteriorJoin Q L hin U hU hopen).injective
      rw [Homeomorph.apply_symm_apply]
      rfl)).trans
    (NestedGluing.assoc (outerAttach Q U hU) (innerAttach L hin) L.surgeryAttach pieceInclusion)

def boundaryPort : Boundary ≃ Port Unit where
  toFun b := ((),b)
  invFun b := b.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟩,b⟩; rfl

def outerRestore : Glued (outerAttach Q U hU) fillingInclusion ≃ₜ Cut U :=
  (changeGluingBoth (outerAttach Q U hU) fillingInclusion
    (CutRestore.original Q U (fun _ => hU)) pieceInclusion
    (Homeomorph.refl (Outer Q U)) FramedUnknot.pieceHomeo.symm
    boundaryPort (fun _ => rfl) (fun _ => rfl)).trans
    (CutRestore.restoreCut Q U (fun _ => hU) hopen)

variable (H : Filled L ≃ₜ Torus)
variable (hH : ∀ b,H (innerBoundary L hin b)=fillingInclusion b)

/-- Replace the actual filled inner tubes by the original torus,
relative to the full complementary cut space. -/
def cancelLocal : SourceFilling Q L hin U hU ≃ₜ Cut U :=
  (splitLocal Q L hin U hU hopen).trans
    ((changeGluingBoth (outerAttach Q U hU) (innerBoundary L hin)
      (outerAttach Q U hU) fillingInclusion (Homeomorph.refl (Outer Q U))
      H (Equiv.refl Boundary) (fun _ => rfl) hH).trans (outerRestore Q U hU hopen))

theorem cancelLocal_outer (x : Outer Q U) :
    cancelLocal Q L hin U hU hopen H hH
      (Quot.mk _ (.inl (outerMap Q L hin U x)))=
      CutRestore.exteriorValue Q U x := by
  have he : (exteriorJoin Q L hin U hU hopen).symm (outerMap Q L hin U x)=
      Quot.mk _ (.inl x) := by
    apply (exteriorJoin Q L hin U hU hopen).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_outer]
  change outerRestore Q U hU hopen
    ((changeGluingBoth (outerAttach Q U hU) (innerBoundary L hin)
      (outerAttach Q U hU) fillingInclusion (Homeomorph.refl (Outer Q U))
      H (Equiv.refl Boundary) (fun _ => rfl) hH)
      (NestedGluing.assoc (outerAttach Q U hU) (innerAttach L hin) L.surgeryAttach pieceInclusion
        (Quot.mk _ (.inl ((exteriorJoin Q L hin U hU hopen).symm (outerMap Q L hin U x))))))=_
  rw [he] <;> rfl

section Others
variable {B V : Type*} [TopologicalSpace V] (e : B → Outer Q U) (j : B → V)

/-- Additional attachments whose ports lie in the unchanged exterior
are transported by the identity on the underlying ambient points. -/
def cancelWithOthers :
    Glued (fun b => (Quot.mk _ (.inl (outerMap Q L hin U (e b))) :
      SourceFilling Q L hin U hU)) j ≃ₜ
    Glued (fun b => CutRestore.exteriorValue Q U (e b)) j :=
  changeGluingBetween _ _ _ (cancelLocal Q L hin U hU hopen H hH)
    (fun b => cancelLocal_outer Q L hin U hU hopen H hH (e b))

theorem cancelWithOthers_piece (v : V) :
    cancelWithOthers Q L hin U hU hopen H hH e j (Quot.mk _ (.inr v))=
      Quot.mk _ (.inr v) := rfl
end Others

#print axioms open_image
#print axioms nestedTube
#print axioms nested_removed_iff
#print axioms nested_removed_subset
#print axioms joinMap_continuous
#print axioms joinMap_injective
#print axioms joinMap_surjective
#print axioms exteriorJoin
#print axioms exteriorJoin_outer
#print axioms exteriorJoin_inner
#print axioms splitLocal
#print axioms outerRestore
#print axioms cancelLocal
#print axioms cancelLocal_outer
#print axioms cancelWithOthers
#print axioms cancelWithOthers_piece
end KnotGeometry.LocalTubeCancellation
