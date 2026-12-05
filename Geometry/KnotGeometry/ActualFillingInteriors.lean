import KnotGeometry.ActualFillingCollar

/-! The two open interior charts of the actual filling quotient. Together
with the signed collar these cover the entire quotient, and their
transition coordinates are explicit. This is a topological atlas cover;
smooth compatibility still requires the standard interior manifold atlas. -/
noncomputable section
namespace KnotGeometry.ActualFillingInteriors
open Set ActualFillingCollar
open scoped Topology

def innerSet : Set Torus := {x | ‖x.1.val‖ < 1}
abbrev Inner := ↥innerSet

local instance innerDecidable (x : Torus) : Decidable (x ∈ innerSet) :=
  Classical.propDecidable _

theorem inner_open : IsOpen innerSet :=
  isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const

theorem boundary_not_inner (b : Boundary) : fillingInclusion b ∉ innerSet := by
  change ¬ ‖b.1.val‖ < 1
  rw [circleNorm]
  exact lt_irrefl _

/-- A quotient invariant that remembers the point of one open side,
and is absent everywhere on the other side and on the seam. -/
def leftTag (h : Angular) : Q h → Option Torus :=
  Quot.lift (Sum.elim (fun x => if x ∈ innerSet then some x else none)
    (fun _ => none)) (by
      intro a b hab
      cases hab with
      | join b =>
        change (if fillingInclusion (h b) ∈ innerSet then some (fillingInclusion (h b)) else none) = none
        rw [if_neg (boundary_not_inner (h b))])

def rightTag (h : Angular) : Q h → Option Torus :=
  Quot.lift (Sum.elim (fun _ => none)
    (fun x => if x ∈ innerSet then some x else none)) (by
      intro a b hab
      cases hab with
      | join b =>
        change none = (if fillingInclusion b ∈ innerSet then some (fillingInclusion b) else none)
        rw [if_neg (boundary_not_inner b)])

def leftInner (h : Angular) (x : Inner) : Q h := left h x.val
def rightInner (h : Angular) (x : Inner) : Q h := right h x.val

theorem leftTag_inner (h : Angular) (x : Inner) :
    leftTag h (leftInner h x)=some x.val := by
  change (if x.val ∈ innerSet then some x.val else none)=some x.val
  rw [if_pos x.property]

theorem rightTag_inner (h : Angular) (x : Inner) :
    rightTag h (rightInner h x)=some x.val := by
  change (if x.val ∈ innerSet then some x.val else none)=some x.val
  rw [if_pos x.property]

theorem leftInner_injective (h : Angular) : Function.Injective (leftInner h) := by
  intro x y he
  apply Subtype.ext
  exact Option.some.inj ((leftTag_inner h x).symm.trans
    ((congrArg (leftTag h) he).trans (leftTag_inner h y)))

theorem rightInner_injective (h : Angular) : Function.Injective (rightInner h) := by
  intro x y he
  apply Subtype.ext
  exact Option.some.inj ((rightTag_inner h x).symm.trans
    ((congrArg (rightTag h) he).trans (rightTag_inner h y)))

theorem left_preimage (h : Angular) (s : Set Inner) :
    (@Quot.mk (Torus ⊕ Torus) (Seam (attach h) fillingInclusion)) ⁻¹' (leftInner h '' s) =
      (Sum.inl : Torus → Torus ⊕ Torus) '' (Subtype.val '' s) := by
  ext x
  cases x with
  | inl t =>
    constructor
    · rintro ⟨y,hy,he⟩
      have ht : leftTag h (left h t)=some y.val :=
        (congrArg (leftTag h) he).symm.trans (leftTag_inner h y)
      change (if t ∈ innerSet then some t else none)=some y.val at ht
      by_cases hi : t∈innerSet
      · rw [if_pos hi] at ht
        exact ⟨y.val,⟨y,hy,rfl⟩,congrArg Sum.inl (Option.some.inj ht).symm⟩
      · rw [if_neg hi] at ht
        cases ht
    · rintro ⟨u,⟨y,hy,rfl⟩,he⟩
      exact ⟨y,hy,congrArg (Quot.mk _) he⟩
  | inr t =>
    constructor
    · rintro ⟨y,hy,he⟩
      have ht := (congrArg (leftTag h) he).symm.trans (leftTag_inner h y)
      change none = some y.val at ht
      cases ht
    · rintro ⟨u,hu,he⟩
      cases he

theorem right_preimage (h : Angular) (s : Set Inner) :
    (@Quot.mk (Torus ⊕ Torus) (Seam (attach h) fillingInclusion)) ⁻¹' (rightInner h '' s) =
      (Sum.inr : Torus → Torus ⊕ Torus) '' (Subtype.val '' s) := by
  ext x
  cases x with
  | inr t =>
    constructor
    · rintro ⟨y,hy,he⟩
      have ht : rightTag h (right h t)=some y.val :=
        (congrArg (rightTag h) he).symm.trans (rightTag_inner h y)
      change (if t ∈ innerSet then some t else none)=some y.val at ht
      by_cases hi : t∈innerSet
      · rw [if_pos hi] at ht
        exact ⟨y.val,⟨y,hy,rfl⟩,congrArg Sum.inr (Option.some.inj ht).symm⟩
      · rw [if_neg hi] at ht
        cases ht
    · rintro ⟨u,⟨y,hy,rfl⟩,he⟩
      exact ⟨y,hy,congrArg (Quot.mk _) he⟩
  | inl t =>
    constructor
    · rintro ⟨y,hy,he⟩
      have ht := (congrArg (rightTag h) he).symm.trans (rightTag_inner h y)
      change none = some y.val at ht
      cases ht
    · rintro ⟨u,hu,he⟩
      cases he

theorem leftInner_openMap (h : Angular) : IsOpenMap (leftInner h) := by
  intro s hs
  have hq : Topology.IsQuotientMap (@Quot.mk (Torus ⊕ Torus) (Seam (attach h) fillingInclusion)) :=
    isQuotientMap_quot_mk
  apply hq.isOpen_preimage.mp
  rw [left_preimage]
  exact (Topology.IsOpenEmbedding.inl : Topology.IsOpenEmbedding
    (Sum.inl : Torus → Torus ⊕ Torus)).isOpenMap _ (inner_open.isOpenMap_subtype_val _ hs)

theorem rightInner_openMap (h : Angular) : IsOpenMap (rightInner h) := by
  intro s hs
  have hq : Topology.IsQuotientMap (@Quot.mk (Torus ⊕ Torus) (Seam (attach h) fillingInclusion)) :=
    isQuotientMap_quot_mk
  apply hq.isOpen_preimage.mp
  rw [right_preimage]
  exact (Topology.IsOpenEmbedding.inr : Topology.IsOpenEmbedding
    (Sum.inr : Torus → Torus ⊕ Torus)).isOpenMap _ (inner_open.isOpenMap_subtype_val _ hs)

theorem leftInner_openEmbedding (h : Angular) : Topology.IsOpenEmbedding (leftInner h) :=
  .of_continuous_injective_isOpenMap ((left_continuous h).comp continuous_subtype_val)
    (leftInner_injective h) (leftInner_openMap h)

theorem rightInner_openEmbedding (h : Angular) : Topology.IsOpenEmbedding (rightInner h) :=
  .of_continuous_injective_isOpenMap ((right_continuous h).comp continuous_subtype_val)
    (rightInner_injective h) (rightInner_openMap h)

theorem interiors_disjoint (h : Angular) :
    Disjoint (range (leftInner h)) (range (rightInner h)) := by
  rw [Set.disjoint_left]
  rintro q ⟨x,rfl⟩ ⟨y,he⟩
  have ht := (congrArg (leftTag h) he).trans (leftTag_inner h x)
  change none = some x.val at ht
  cases ht

theorem interior_collar_cover (h : Angular) :
    range (leftInner h) ∪ range (rightInner h) ∪ collarSet h = univ := by
  apply Set.eq_univ_of_forall
  intro q
  refine Quot.inductionOn q ?_
  intro x
  cases x with
  | inl t =>
    by_cases hi : t∈innerSet
    · exact Or.inl (Or.inl ⟨⟨t,hi⟩,rfl⟩)
    · apply Or.inr
      change 1/2<‖t.1.val‖
      change ¬ ‖t.1.val‖<1 at hi
      linarith
  | inr t =>
    by_cases hi : t∈innerSet
    · exact Or.inl (Or.inr ⟨⟨t,hi⟩,rfl⟩)
    · apply Or.inr
      change 1/2<‖t.1.val‖
      change ¬ ‖t.1.val‖<1 at hi
      linarith

theorem left_transition (h : Angular) (x : Inner)
    (hx : leftInner h x∈collarSet h) :
    (collarHomeo h ⟨leftInner h x,hx⟩).val =
      (h.symm (angle x.val),1-‖x.val.1.val‖) := rfl

theorem right_transition (h : Angular) (x : Inner)
    (hx : rightInner h x∈collarSet h) :
    (collarHomeo h ⟨rightInner h x,hx⟩).val =
      (angle x.val,‖x.val.1.val‖-1) := rfl

#print axioms left_preimage
#print axioms right_preimage
#print axioms leftInner_openEmbedding
#print axioms rightInner_openEmbedding
#print axioms interiors_disjoint
#print axioms interior_collar_cover
#print axioms left_transition
#print axioms right_transition
end KnotGeometry.ActualFillingInteriors
