import KnotGeometry.FramedTubeRestriction
import KnotGeometry.BlueStagedTransport

/-! Restrict a chosen member of an arbitrary indexed framed tube system.
The other parametrized tubes are literally unchanged, and the filling
homeomorphism is the actual concentric-tube filling equivalence. -/
noncomputable section
namespace KnotGeometry.FramedTubeRestrictionAt
open Set FramedTubes FramingCoordinates CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [DecidableEq I]
variable (L : FramedTubes X I) (i : I)

abbrev Keep (i : I) := {j : I // j ≠ i}

def labels (i : I) : Unit ⊕ Keep i ≃ I where
  toFun := Sum.elim (fun _ => i) Subtype.val
  invFun := fun j => if h : j=i then .inl () else .inr ⟨j,h⟩
  left_inv := by
    rintro (u|j)
    · cases u
      simp
    · change (if h : j.val=i then Sum.inl () else Sum.inr (⟨j.val,h⟩ : Keep i))=Sum.inr j
      rw [dif_neg j.property]
  right_inv := by
    intro j
    by_cases h : j=i
    · subst j
      simp
    · change Sum.elim (fun _ : Unit => i) Subtype.val
        (if h : j=i then Sum.inl () else Sum.inr (⟨j,h⟩ : Keep i))=j
      rw [dif_neg h]
      rfl

def single : FramedTubes X Unit := BluePreferredSystem.single L i

def rest : FramedTubes X (Keep i) where
  tube := fun j => L.tube j.val
  continuous_tube := fun j => L.continuous_tube j.val
  injective_tube := fun j => L.injective_tube j.val
  component_of_eq := fun h => Subtype.ext (L.component_of_eq h)
  interior_open := fun j => L.interior_open j.val

theorem disjoint (j : Keep i) (t u : Torus) : (single L i).tube () t≠(rest L i).tube j u := by
  intro h
  exact j.property (L.component_of_eq h).symm

theorem pair_eq : StagedTubeSystem.pair (single L i) (rest L i) (disjoint L i)=
    TubeRelabel.relabel L (labels i) := by
  apply TubeRelabel.eq_of_tubes
  funext j t
  cases j <;> rfl

variable (r : ℝ) (hr : 0<r) (hr' : r<1)

def pair := StagedTubeSystem.pair (FilledTubeCollar.source (single L i) r hr hr')
    (rest L i) (FramedTubeRestriction.restricted_disjoint (single L i) r hr hr' (rest L i) (disjoint L i))

def restrictAt : FramedTubes X I := TubeRelabel.relabel (pair L i r hr hr') (labels i).symm

theorem chosen (t : Torus) : (restrictAt L i r hr hr').tube i t=L.tube i (coreMap r hr hr' t) := by
  unfold restrictAt TubeRelabel.relabel
  change (pair L i r hr hr').tube (if h : i=i then .inl () else .inr (⟨i,h⟩ : Keep i)) t=_
  rw [dif_pos rfl]
  rfl

theorem other (j : I) (hj : j≠i) (t : Torus) : (restrictAt L i r hr hr').tube j t=L.tube j t := by
  unfold restrictAt TubeRelabel.relabel
  change (pair L i r hr hr').tube (if h : j=i then .inl () else .inr (⟨j,h⟩ : Keep i)) t=_
  rw [dif_neg hj]
  rfl

theorem core (j : I) (w : Circle) : (restrictAt L i r hr hr').tube j (zeroDisk,w)=L.tube j (zeroDisk,w) := by
  by_cases h : j=i
  · subst j
    rw [chosen]
    have he : coreMap r hr hr' (zeroDisk,w)=(zeroDisk,w) := by
      apply Prod.ext
      · apply Subtype.ext
        change r • zeroDisk.val=zeroDisk.val
        simp [zeroDisk,diskOf]
      · rfl
    rw [he]
  · exact other L i r hr hr' j h _

def filling : Filled (restrictAt L i r hr hr') ≃ₜ Filled L :=
  (TubeRelabel.filled (pair L i r hr hr') (labels i).symm).trans
    ((FramedTubeRestriction.restrictWithOthers (single L i) r hr hr' (rest L i) (disjoint L i)).trans
      ((FramedTubeRestriction.filledEq (pair_eq L i)).trans (TubeRelabel.filled L (labels i))))

#print axioms labels
#print axioms pair_eq
#print axioms restrictAt
#print axioms chosen
#print axioms other
#print axioms core
#print axioms filling
end KnotGeometry.FramedTubeRestrictionAt
