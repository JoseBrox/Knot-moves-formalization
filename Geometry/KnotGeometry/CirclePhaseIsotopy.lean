import KnotGeometry.PeripheralBoundaryExtension
import KnotGeometry.CommonCoreAngularDegrees
import Mathlib.Topology.Order.IntermediateValue

/-! Convex interpolation of actual lifts of circle homeomorphisms.
 The positivity of the interpolated lift is proved from injectivity
 and periodicity, not from continuity of the real correction alone. -/
noncomputable section
namespace KnotGeometry.CirclePhaseIsotopy
open Set GlobalFraming PeripheralBoundaryExtension PolarCollar
open scoped Topology

def lift (a : Circle → ℝ) (x : ℝ) := x+a (Circle.exp x)
def liftAt (a : Circle → ℝ) (t : I) (x : ℝ) := x+t.val*a (Circle.exp x)
def value (a : Circle → ℝ) (t : I) (w : Circle) := w*unitExp (t.val*a w)

theorem lift_period (a : Circle → ℝ) (t : I) (x : ℝ) (n : ℤ) :
    liftAt a t (x+n*(2*Real.pi))=liftAt a t x+n*(2*Real.pi) := by
  have he : Circle.exp (x+n*(2*Real.pi))=Circle.exp x := Circle.exp_eq_exp.mpr ⟨n,rfl⟩
  unfold liftAt; rw [he]; ring

theorem lift_exp (a : Circle → ℝ) (t : I) (x : ℝ) :
    Circle.exp (liftAt a t x)=value a t (Circle.exp x) := Circle.exp_add _ _

theorem lift_strict (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => w*unitExp (a w))) : StrictMono (lift a) := by
  have hc : Continuous (lift a) := continuous_id.add (ha.comp Circle.exp.continuous)
  have hi : Function.Injective (lift a) := by
    intro x y he
    have h := hf (show (fun w : Circle => w*unitExp (a w)) (Circle.exp x)=(fun w : Circle => w*unitExp (a w)) (Circle.exp y) from by
      change (unitExp x)*unitExp (a (unitExp x))=(unitExp y)*unitExp (a (unitExp y))
      rw [← Circle.exp_add,← Circle.exp_add]; exact congrArg Circle.exp he)
    change x+a (Circle.exp x)=y+a (Circle.exp y) at he
    rw [h] at he; linarith
  rcases hc.strictMono_of_inj hi with h|h
  · exact h
  · have hlt := h (show (0:ℝ)<2*Real.pi by positivity)
    unfold lift at hlt
    rw [Circle.exp_two_pi,Circle.exp_zero] at hlt
    linarith [Real.pi_pos]

theorem liftAt_strict (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => w*unitExp (a w))) (t : I) : StrictMono (liftAt a t) := by
  intro x y hxy
  have h := lift_strict a ha hf hxy
  have ht := t.property
  change x+a (Circle.exp x)<y+a (Circle.exp y) at h
  change x+t.val*a (Circle.exp x)<y+t.val*a (Circle.exp y)
  have he : (1-t.val)*x+t.val*(x+a (Circle.exp x))=x+t.val*a (Circle.exp x) := by ring
  have he' : (1-t.val)*y+t.val*(y+a (Circle.exp y))=y+t.val*a (Circle.exp y) := by ring
  rw [← he,← he']
  by_cases ht0 : t.val=0
  · simp [ht0,hxy]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr ht.2)) (mul_lt_mul_of_pos_left h (lt_of_le_of_ne ht.1 (Ne.symm ht0)))

theorem value_injective (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => w*unitExp (a w))) (t : I) : Function.Injective (value a t) := by
  intro u v h
  let x := Complex.arg u.val
  let y := Complex.arg v.val
  have hx : Circle.exp x=u := Circle.exp_arg u
  have hy : Circle.exp y=v := Circle.exp_arg v
  have he : Circle.exp (liftAt a t x)=Circle.exp (liftAt a t y) := by rw [lift_exp,lift_exp,hx,hy,h]
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp he
  rw [← lift_period a t y n] at hn
  have he' := (liftAt_strict a ha hf t).injective hn
  rw [← hx,← hy]
  exact Circle.exp_eq_exp.mpr ⟨n,he'⟩

theorem value_surjective (a : Circle → ℝ) (ha : Continuous a) (t : I) : Function.Surjective (value a t) := by
  intro w
  let c := liftAt a t 0
  let u : Circle := w/unitExp c
  let y := Complex.arg u.val
  have hy : Circle.exp y=u := Circle.exp_arg u
  have hlo : -Real.pi<y := Complex.neg_pi_lt_arg _
  have hhi : y≤Real.pi := Complex.arg_le_pi _
  let z := if 0≤y then y else y+2*Real.pi
  have hz : z∈Icc (0:ℝ) (2*Real.pi) := by
    unfold z; split <;> constructor <;> linarith [Real.pi_pos]
  have hze : Circle.exp z=u := by
    unfold z; split
    · exact hy
    · rw [Circle.exp_add_two_pi,hy]
  have hc : Continuous (liftAt a t) := continuous_id.add (continuous_const.mul (ha.comp Circle.exp.continuous))
  have he : liftAt a t (2*Real.pi)=c+2*Real.pi := by
    simpa only [zero_add,Int.cast_one,one_mul] using lift_period a t 0 1
  have hcz : c+z∈Icc (liftAt a t 0) (liftAt a t (2*Real.pi)) := by rw [he]; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ)≤2*Real.pi by positivity) hc.continuousOn hcz
  refine ⟨Circle.exp x,?_⟩
  rw [← lift_exp,hx]
  change unitExp (c+z)=w
  rw [unitExp_add,show unitExp z=u from hze]
  simp [u,div_eq_mul_inv,mul_comm]

def positive (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => w*unitExp (a w))) (t : I) : Circle ≃ₜ Circle := by
  have hc : Continuous (value a t) := continuous_id.mul (unitExp_continuous.comp (continuous_const.mul ha))
  exact (Equiv.ofBijective _ ⟨value_injective a ha hf t,value_surjective a ha t⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

theorem sign_symm (s : Bool) : (circleSign s).symm=circleSign s := by cases s <;> rfl

def signedValue (s : Bool) (a : Circle → ℝ) (t : I) (w : Circle) := circleSign s w*unitExp (t.val*a w)

def signed (s : Bool) (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => circleSign s w*unitExp (a w))) (t : I) : Circle ≃ₜ Circle := by
  let b := a ∘ (circleSign s).symm
  have hb : Continuous b := ha.comp (circleSign s).symm.continuous
  have hi : Function.Injective (fun w : Circle => w*unitExp (b w)) := by
    have h := hf.comp (circleSign s).symm.injective
    simpa only [Function.comp_def,Homeomorph.apply_symm_apply,b] using h
  exact (circleSign s).trans (positive b hb hi t)

theorem signed_value (s : Bool) (a : Circle → ℝ) (ha : Continuous a)
    (hf : Function.Injective (fun w : Circle => circleSign s w*unitExp (a w))) (t : I) (w : Circle) :
    signed s a ha hf t w=signedValue s a t w := by
  change circleSign s w*unitExp (t.val*a ((circleSign s).symm (circleSign s w)))=_
  rw [Homeomorph.symm_apply_apply]; rfl

#print axioms lift_strict
#print axioms value_injective
#print axioms value_surjective
#print axioms positive
#print axioms signed_value
end KnotGeometry.CirclePhaseIsotopy
