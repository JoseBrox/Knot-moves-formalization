import KnotGeometry.MarkedProjectionMatching
import Mathlib.Topology.TietzeExtension

/-! Ambient comparison of two height functions with the same height
difference on every projection fibre. The difference descends to the
closed projected graph and extends to the plane by Tietze. The inverse
ambient shear is explicit. No ambient isotopy extension is assumed. -/
noncomputable section
namespace KnotGeometry.VerticalHeightShear
open Set PolygonRealization
open scoped Topology
set_option maxHeartbeats 1500000

variable {K P : Type*} [TopologicalSpace K] [CompactSpace K]
variable [TopologicalSpace P] [T2Space P] [NormalSpace P]

theorem extend_difference (p : K → P) (hp : Continuous p) (h : K → ℝ) (hh : Continuous h)
    (hf : ∀ x y,p x=p y → h x=h y) :
    ∃ d : P → ℝ,Continuous d ∧ ∀ x,d (p x)=h x := by
  let q : K → ↥(range p) := fun x => ⟨p x,mem_range_self x⟩
  have hq : Continuous q := hp.subtype_mk _
  have hqs : Function.Surjective q := by rintro ⟨x,⟨a,rfl⟩⟩; exact ⟨a,rfl⟩
  let f : ↥(range p) → ℝ := fun x => h (Classical.choose x.property)
  have he (x : K) : f (q x)=h x := hf _ _ (Classical.choose_spec (q x).property)
  have hfc : Continuous f := by
    apply ((hq.isClosedMap.isQuotientMap hq hqs).continuous_iff).mpr
    rw [show f ∘ q=h from funext he]
    exact hh
  obtain ⟨d,hd⟩ := ContinuousMap.exists_restrict_eq (isCompact_range hp).isClosed (⟨f,hfc⟩ : C(range p,ℝ))
  refine ⟨d,d.continuous,?_⟩
  intro x
  have hh := congrArg (fun g : C(range p,ℝ) => g (q x)) hd
  exact hh.trans (he x)

/-- The height change is a genuine ambient homeomorphism with explicit
inverse. It preserves the entire planar projection. -/
def shear (d : P → ℝ) (hd : Continuous d) : (P × ℝ) ≃ₜ (P × ℝ) where
  toFun x := (x.1,x.2+d x.1)
  invFun x := (x.1,x.2-d x.1)
  left_inv := by intro x; exact Prod.ext rfl (by ring)
  right_inv := by intro x; exact Prod.ext rfl (by ring)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hd.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hd.comp continuous_fst))

theorem ambient_lift (p : K → P) (hp : Continuous p) (h₀ h₁ : K → ℝ)
    (h₀c : Continuous h₀) (h₁c : Continuous h₁)
    (h : ∀ x y,p x=p y → h₁ x-h₀ x=h₁ y-h₀ y) :
    ∃ H : (P × ℝ) ≃ₜ (P × ℝ), (∀ x,(H x).1=x.1) ∧ ∀ x,H (p x,h₀ x)=(p x,h₁ x) := by
  obtain ⟨d,hd,he⟩ := extend_difference p hp (fun x => h₁ x-h₀ x) (h₁c.sub h₀c) h
  refine ⟨shear d hd,fun x => rfl,?_⟩
  intro x
  refine Prod.ext rfl ?_
  change h₀ x+d (p x)=h₁ x
  rw [he]
  ring

#print axioms extend_difference
#print axioms shear
#print axioms ambient_lift
end KnotGeometry.VerticalHeightShear
