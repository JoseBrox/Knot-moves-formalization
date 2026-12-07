import KnotGeometry.BlueNestedAssembly
import KnotGeometry.BlueCorrectedCoordinates

/-! Assemble the exact local angular exchange with the actual retained
framed exterior. The only remaining local filling is that of the
explicit exchanged blue tube, with the exchanged outer marking. -/
noncomputable section
namespace KnotGeometry.BlueCorrectedAssembly
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueCorrectedMeridian BlueCorrectedCoordinates
open CoreTubeFilling CoreMeridianTube LocalTubeCancellation SequentialGluing
open scoped Topology
set_option maxHeartbeats 3000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

open BlueNestedAssembly (J labels portLabels pieceLabels)

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R) (N : Corrected C)

def retained : FramedTubes Sphere3 J where
  tube := fun j => N.L.tube (labels (.inr j))
  continuous_tube := fun j => N.L.continuous_tube _
  injective_tube := fun j => N.L.injective_tube _
  component_of_eq := fun h => Sum.inr.inj (labels.injective (N.L.component_of_eq h))
  interior_open := fun j => N.L.interior_open _

abbrev localPair := DisjointPairFilling.pair
    (coreTube N.r N.pos N.lt_one)
    (meridianTube N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N))
    (core_disjoint_meridian N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N))

theorem local_inside (i : J) (t : Torus) : (localPair C N).tube i t∈tubeInterior := by
  rcases i with ⟨⟩|⟨⟩
  · exact FilledTubeCollar.inside N.r N.pos N.lt_one () t
  · change ‖((meridianTube N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N)).tube () t).1.val‖<1
    rw [exchanged_inverse]
    exact BlueCorrectedCoordinates.inside C N t

def inner := nestedTube N.outer (localPair C N) (local_inside C N)

theorem inner_value (i : J) (t : Torus) : (inner C N).tube i t=N.L.tube (labels (.inl i)) t := by
  rcases i with ⟨⟩|⟨⟩
  · exact (N.upper_concentric t).symm
  · change N.outer.tube () ((meridianTube N.r N.pos N.lt_one (exchanged C N) (exchanged_outside C N)).tube () t)=N.L.tube blueIndex t
    rw [exchanged_inverse]
    exact blueCoord_value C N t

theorem retained_disjoint (j : J) (t u : Torus) : N.outer.tube () t≠(retained C N).tube j u := by
  rcases j with ⟨⟩|⟨⟩
  · exact N.retained_avoid lowerIndex (Or.inl rfl) t u
  · exact N.retained_avoid BlueDiskNeighborhood.redIndex (Or.inr rfl) t u

theorem outside_cut (t : Torus) : N.outer.tube () t∉(retained C N).removed := by
  intro h
  obtain ⟨j,u,_,he⟩ := (mem_removed (retained C N) _).mp h
  exact retained_disjoint C N j t u he.symm

def retainedPort (b : Port J) : Outer N.outer (retained C N).removed :=
  ⟨((retained C N).surgeryAttach b).val,by
    intro h
    rcases h with h|h
    · obtain ⟨i,t,_,he⟩ := (mem_removed N.outer _).mp h
      cases i
      exact retained_disjoint C N b.1 t (fillingInclusion (swap b.2)) he
    · exact ((retained C N).surgeryAttach b).property h⟩

theorem removed_eq : (TubeRelabel.relabel N.L labels).removed=(inner C N).removed∪((retained C N).removed) := by
  ext x
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,hx⟩
    cases i with
    | inl i => exact Or.inl ((mem_removed (inner C N) x).mpr ⟨i,t,ht,(inner_value C N i t).trans hx⟩)
    | inr i => exact Or.inr ((mem_removed (retained C N) x).mpr ⟨i,t,ht,hx⟩)
  · rintro (h|h)
    · obtain ⟨i,t,ht,hx⟩ := (mem_removed (inner C N) x).mp h
      exact ⟨.inl i,t,ht,(inner_value C N i t).symm.trans hx⟩
    · obtain ⟨i,t,ht,hx⟩ := (mem_removed (retained C N) x).mp h
      exact ⟨.inr i,t,ht,hx⟩

def exterior : Exterior (TubeRelabel.relabel N.L labels) ≃ₜ Both N.outer (localPair C N) (local_inside C N) ((retained C N).removed) := DisjointPairFilling.cutEq (removed_eq C N)

def leftPort := sourceAttach N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N)
def rightPort (b : Port J) : Both N.outer (localPair C N) (local_inside C N) ((retained C N).removed) := outerMap N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (retainedPort C N b)

theorem exterior_attach (b : Port (J ⊕ J)) :
    exterior C N ((TubeRelabel.relabel N.L labels).surgeryAttach b)=Sum.elim (leftPort C N) (rightPort C N) (portLabels b) := by
  apply Subtype.ext
  change (exterior C N ((TubeRelabel.relabel N.L labels).surgeryAttach b)).val=_
  rw [exterior,DisjointPairFilling.cutEq_val]
  rcases b with ⟨i,b⟩
  cases i with
  | inl i => exact (inner_value C N i (fillingInclusion (swap b))).symm
  | inr i => rfl

def split : Filled N.L ≃ₜ Sequential (leftPort C N) pieceInclusion (rightPort C N) pieceInclusion :=
  (TubeRelabel.filled N.L labels).symm.trans
    ((changeGluingBoth (TubeRelabel.relabel N.L labels).surgeryAttach pieceInclusion
      (Sum.elim (leftPort C N) (rightPort C N)) (Sum.elim (Sum.inl ∘ pieceInclusion) (Sum.inr ∘ pieceInclusion))
      (exterior C N) pieceLabels portLabels (exterior_attach C N)
      (by rintro ⟨i,b⟩; cases i <;> rfl)).trans
      (stagedHomeo (leftPort C N) pieceInclusion (rightPort C N) pieceInclusion))

theorem exchanged_interior (i : Unit) (t : Torus) : (exchanged C N).tube i t∈tubeInterior := by
  cases i
  exact exchanged_inside C N t

def boundaryAfter (b : Boundary) : Filled (exchanged C N) :=
  innerBoundary (exchanged C N) (exchanged_interior C N) (swap b)

theorem exact_boundary (b : Boundary) :
    localFilling C N (innerBoundary (localPair C N) (local_inside C N) b)=boundaryAfter C N b := by
  obtain ⟨p,hp,he⟩ := local_boundary C N b
  have h₁ : innerBoundary (localPair C N) (local_inside C N) b=Quot.mk _ (.inl (CoreMeridianCancellation.outerSource N.r N.pos N.lt_one
    (exchanged C N) (exchanged_outside C N) (exchanged_inside C N) b)) := rfl
  rw [h₁,he]
  have h₂ : p=innerAttach (exchanged C N) (exchanged_interior C N) (swap b) := Subtype.ext hp
  rw [h₂]
  rfl

abbrev AfterLocal := Glued (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (boundaryAfter C N)

def localChange : SourceFilling N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N) ≃ₜ AfterLocal C N :=
  (splitLocal N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N) (retained C N).removed_open).trans
    (changeGluingBoth (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (innerBoundary (localPair C N) (local_inside C N))
      (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (boundaryAfter C N) (Homeomorph.refl _) (localFilling C N)
      (Equiv.refl Boundary) (fun _ => rfl) (exact_boundary C N))

theorem localChange_outer (x : Outer N.outer ((retained C N).removed)) :
    localChange C N (Quot.mk _ (.inl (outerMap N.outer (localPair C N) (local_inside C N) ((retained C N).removed) x)))=Quot.mk _ (.inl x) := by
  have he : (exteriorJoin N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N) (retained C N).removed_open).symm
      (outerMap N.outer (localPair C N) (local_inside C N) ((retained C N).removed) x)=Quot.mk _ (.inl x) := by
    apply (exteriorJoin N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N) (retained C N).removed_open).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_outer]
  change (changeGluingBoth (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (innerBoundary (localPair C N) (local_inside C N))
      (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (boundaryAfter C N) (Homeomorph.refl _) (localFilling C N)
      (Equiv.refl Boundary) (fun _ => rfl) (exact_boundary C N))
    (NestedGluing.assoc (outerAttach N.outer ((retained C N).removed) (outside_cut C N)) (innerAttach (localPair C N) (local_inside C N)) (localPair C N).surgeryAttach pieceInclusion
      (Quot.mk _ (.inl ((exteriorJoin N.outer (localPair C N) (local_inside C N) ((retained C N).removed) (outside_cut C N) (retained C N).removed_open).symm
        (outerMap N.outer (localPair C N) (local_inside C N) ((retained C N).removed) x)))))=_
  rw [he]
  rfl

def afterPort (b : Port J) : AfterLocal C N := Quot.mk _ (.inl (retainedPort C N b))

/-- Actual A surgery reduced to the single, explicitly exchanged blue
filling inside the original upper torus and the unchanged exterior
with its two original surviving attachments. -/
def actualReduction : Filled (BlueActualDetour.actual E.D) ≃ₜ Glued (afterPort C N) pieceInclusion :=
  N.filling.trans ((split C N).trans
    (changeGluingBetween _ _ _ (localChange C N) (fun b => localChange_outer C N (retainedPort C N b))))

#print axioms inner_value
#print axioms outside_cut
#print axioms retainedPort
#print axioms removed_eq
#print axioms split
#print axioms exact_boundary
#print axioms localChange_outer
#print axioms actualReduction
end KnotGeometry.BlueCorrectedAssembly
