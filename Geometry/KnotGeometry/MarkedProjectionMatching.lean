import KnotGeometry.MarkedCircleSubdivision

/-! A matching of all nonzero signed visits induces an actual
homeomorphism of the two compact projected graphs. This theorem concerns
all points of the projections, not only the crossing vertices. It does
not assert an extension to the ambient plane. -/
noncomputable section
namespace KnotGeometry.MarkedProjectionMatching
open Set PolygonCycle PolygonRealization
open scoped Topology
set_option maxHeartbeats 1500000

/-- A signed nonzero visit at a point of the abstract parameter link. -/
def Visit (L : Link) (x : Parameter L) (v : ℤ) : Prop :=
  ∃ e : E L, x=vertexLink L e ∧ (start L e).visit=v ∧ v≠0

theorem collision_iff (L : Link) (h : Good L) (x y : Parameter L) :
    projection (linkMap L x)=projection (linkMap L y) ↔
      x=y ∨ ∃ v : ℤ,Visit L x v ∧ Visit L y (-v) := by
  constructor
  · intro he
    by_cases hn : x=y
    · exact Or.inl hn
    · obtain ⟨e,f,_,hx,hy,hv,hv'⟩ := (signed_crossings L h x y).mp ⟨hn,he⟩
      exact Or.inr ⟨(start L e).visit,⟨e,hx,rfl,hv⟩,⟨f,hy,hv',neg_ne_zero.mpr hv⟩⟩
  · rintro (rfl|⟨v,⟨e,hx,he,hv⟩,⟨f,hy,hf,_⟩⟩)
    · rfl
    · have hne : e≠f := by intro hh; subst f; omega
      have hn : x≠y := by intro hh; exact hne (vertexLink_injective L (hx.symm.trans (hh.trans hy)))
      exact ((signed_crossings L h x y).mpr ⟨e,f,hne,hx,hy,by rw [he]; exact hv,by rw [he,hf]⟩).2

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable (L M : Link) (hL : Good L) (hM : Good M)
variable (A : K ≃ₜ Parameter L) (B : K ≃ₜ Parameter M)
variable (hmatch : ∀ x v, Visit L (A x) v ↔ Visit M (B x) v)

def projected (L : Link) (A : K ≃ₜ Parameter L) : K → R2 := projection ∘ linkMap L ∘ A

theorem projected_continuous : Continuous (projected L A) :=
  (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp ((continuous_linkMap L).comp A.continuous)

include hL hM hmatch in
theorem same_fibres (x y : K) : projected L A x=projected L A y ↔ projected M B x=projected M B y := by
  change projection (linkMap L (A x))=projection (linkMap L (A y)) ↔ projection (linkMap M (B x))=projection (linkMap M (B y))
  rw [collision_iff L hL,collision_iff M hM,A.injective.eq_iff,B.injective.eq_iff]
  simp only [hmatch]

/-- Generic descent of equal compact fibres to a homeomorphism of the
actual range subspaces. No planar isotopy extension is assumed. -/
def rangeEquiv {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : K → X) (g : K → Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y, f x=f y ↔ g x=g y) : ↥(range f) ≃ₜ ↥(range g) := by
  let p : K → ↥(range f) := fun x => ⟨f x,mem_range_self x⟩
  let q : K → ↥(range g) := fun x => ⟨g x,mem_range_self x⟩
  have hp : Continuous p := hf.subtype_mk _
  have hq : Continuous q := hg.subtype_mk _
  have hps : Function.Surjective p := by rintro ⟨x,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩
  have hqs : Function.Surjective q := by rintro ⟨x,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩
  let F : ↥(range f) → ↥(range g) := fun x => q (Classical.choose x.property)
  have he (x : K) : F (p x)=q x := by
    apply Subtype.ext
    apply (h _ _).mp
    exact Classical.choose_spec (p x).property
  have hF : Continuous F := by
    apply ((hp.isClosedMap.isQuotientMap hp hps).continuous_iff).mpr
    rw [show F ∘ p=q from funext he]
    exact hq
  have hFi : Function.Injective F := by
    intro x y heq
    obtain ⟨a,rfl⟩ := hps x
    obtain ⟨b,rfl⟩ := hps y
    apply Subtype.ext
    apply (h _ _).mpr
    rw [he,he] at heq
    exact congrArg Subtype.val heq
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨a,rfl⟩ := hqs y
    exact ⟨p a,he a⟩
  letI : CompactSpace ↥(range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  exact (Equiv.ofBijective F ⟨hFi,hFs⟩).toHomeomorphOfContinuousClosed hF hF.isClosedMap

theorem rangeEquiv_value {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : K → X) (g : K → Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y, f x=f y ↔ g x=g y) (x : K) :
    rangeEquiv f g hf hg h ⟨f x,mem_range_self x⟩=⟨g x,mem_range_self x⟩ := by
  apply Subtype.ext
  change g (Classical.choose (mem_range_self x : f x∈range f))=g x
  exact (h _ _).mp (Classical.choose_spec (mem_range_self x : f x∈range f))

include hL hM hmatch in
def graphHomeo : ↥(range (projected L A)) ≃ₜ ↥(range (projected M B)) :=
  rangeEquiv _ _ (projected_continuous L A) (projected_continuous M B) (same_fibres L M hL hM A B hmatch)

include hL hM hmatch in
theorem graphHomeo_value (x : K) :
    graphHomeo L M hL hM A B hmatch ⟨projected L A x,mem_range_self x⟩=⟨projected M B x,mem_range_self x⟩ :=
  rangeEquiv_value _ _ _ _ _ x

#print axioms collision_iff
#print axioms same_fibres
#print axioms rangeEquiv_value
#print axioms graphHomeo
#print axioms graphHomeo_value
end KnotGeometry.MarkedProjectionMatching
