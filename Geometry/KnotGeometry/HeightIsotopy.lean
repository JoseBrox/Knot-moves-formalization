import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
A geometric uniqueness statement for lifts of a *fixed* planar
projection. The over/under ordering on each projection fibre is enough
to connect two continuous lifts by a continuous isotopy through
embeddings. This is not an ambient isotopy extension theorem, nor does
it identify arbitrary planar drawings from their Gauss words.
-/
noncomputable section

namespace KnotGeometry

variable {K P : Type*}

abbrev Time := ↥(Set.Icc (0 : ℝ) 1)

def Compatible (p : K → P) (h₀ h₁ : K → ℝ) : Prop :=
  ∀ x y, x ≠ y → p x = p y →
    (h₀ x < h₀ y ∧ h₁ x < h₁ y) ∨
    (h₀ y < h₀ x ∧ h₁ y < h₁ x)

def heightLerp (t : Time) (a b : ℝ) : ℝ :=
  (1-(t : ℝ))*a+(t : ℝ)*b

theorem heightLerp_lt (t : Time) {a b c d : ℝ}
    (h₁ : a < c) (h₂ : b < d) :
    heightLerp t a b < heightLerp t c d := by
  have h₀ : 0 ≤ (t : ℝ) := t.property.1
  have htop : (t : ℝ) ≤ 1 := t.property.2
  unfold heightLerp
  rcases eq_or_lt_of_le h₀ with he | hp
  · simpa [← he] using h₁
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr htop))
      (mul_lt_mul_of_pos_left h₂ hp)

def liftAt (p : K → P) (h₀ h₁ : K → ℝ) (t : Time) (x : K) : P × ℝ :=
  (p x,heightLerp t (h₀ x) (h₁ x))

theorem liftAt_injective {p : K → P} {h₀ h₁ : K → ℝ}
    (hc : Compatible p h₀ h₁) (t : Time) : Function.Injective (liftAt p h₀ h₁ t) := by
  intro x y he
  by_contra hn
  have hp := congrArg Prod.fst he
  have hh := congrArg Prod.snd he
  rcases hc x y hn hp with ha | ha
  · exact (ne_of_lt (heightLerp_lt t ha.1 ha.2)) hh
  · exact (ne_of_lt (heightLerp_lt t ha.1 ha.2)) hh.symm

def startTime : Time := ⟨0,by simp⟩
def endTime : Time := ⟨1,by simp⟩

theorem liftAt_start (p : K → P) (h₀ h₁ : K → ℝ) (x : K) :
    liftAt p h₀ h₁ startTime x = (p x,h₀ x) := by
  simp [liftAt,heightLerp,startTime]

theorem liftAt_end (p : K → P) (h₀ h₁ : K → ℝ) (x : K) :
    liftAt p h₀ h₁ endTime x = (p x,h₁ x) := by
  simp [liftAt,heightLerp,endTime]

section Topology

variable [TopologicalSpace K] [TopologicalSpace P]

theorem continuous_liftJoint {p : K → P} {h₀ h₁ : K → ℝ}
    (hp : Continuous p) (h₀c : Continuous h₀) (h₁c : Continuous h₁) :
    Continuous (fun tx : Time × K => liftAt p h₀ h₁ tx.1 tx.2) := by
  have ht : Continuous (fun tx : Time × K => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (hp.comp continuous_snd).prodMk
    (((continuous_const.sub ht).mul (h₀c.comp continuous_snd)).add
      (ht.mul (h₁c.comp continuous_snd)))

theorem continuous_liftAt {p : K → P} {h₀ h₁ : K → ℝ}
    (hp : Continuous p) (h₀c : Continuous h₀) (h₁c : Continuous h₁) (t : Time) :
    Continuous (liftAt p h₀ h₁ t) :=
  (continuous_liftJoint hp h₀c h₁c).comp (continuous_const.prodMk continuous_id)

/-- Every intermediate lift of a compact domain is homeomorphic to its
actual subspace image. In particular this applies to a finite disjoint
union of circles, once the projection and two compatible lifts exist. -/
def liftImageHomeo [CompactSpace K] [T2Space P]
    {p : K → P} {h₀ h₁ : K → ℝ} (hc : Compatible p h₀ h₁)
    (hp : Continuous p) (h₀c : Continuous h₀) (h₁c : Continuous h₁) (t : Time) :
    K ≃ₜ ↥(Set.range (liftAt p h₀ h₁ t)) := by
  let f : K → ↥(Set.range (liftAt p h₀ h₁ t)) :=
    fun x => ⟨liftAt p h₀ h₁ t x,⟨x,rfl⟩⟩
  have hf : Continuous f := (continuous_liftAt hp h₀c h₁c t).subtype_mk _
  have hi : Function.Injective f := by
    intro x y he
    exact liftAt_injective hc t (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  exact (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

end Topology

#print axioms heightLerp_lt
#print axioms liftAt_injective
#print axioms continuous_liftJoint
#print axioms liftImageHomeo

end KnotGeometry
