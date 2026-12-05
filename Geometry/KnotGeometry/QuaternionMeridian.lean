import KnotGeometry.QuaternionCharacter
import KnotGeometry.BoundaryDegree

/-!
Regularization of the unique antipodal edge transport at an interior
point of an oriented polygon edge. For normalized endpoint directions
u = -A e - B w, v = A e - B w (A^2+B^2=1, B>0), the normalized
transport 1-v*u is exactly B+A e*w. This formula extends to B=0,
where the first factor is e*w.

The remaining edge factors must extend continuously to the midpoint.
If they do, their product at radius zero is independent of the
meridian angle and intertwines e with -e. The limiting character is
then a fixed unit times the positively oriented meridian variable.
The homotopy lemma below is independent of the choice of phase lift.
Application to the actual polygon and miter frame is a separate step.
-/
noncomputable section
namespace KnotGeometry.QuaternionMeridian
open Set QuaternionCharacter GlobalFraming FramingWinding BoundaryDegree
open scoped Quaternion

theorem pure_im_sq (u : Q) (hu : PureUnit u) :
    u.imI^2+u.imJ^2+u.imK^2=1 := by
  have h := Quaternion.normSq_eq_norm_mul_self u
  rw [hu.2,mul_one,Quaternion.normSq_def',hu.1,zero_pow (by decide : (2:ℕ)≠0),zero_add] at h
  exact h

theorem norm_one_of_sq (q : Q) (h : Quaternion.normSq q=1) : ‖q‖=1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

theorem dot_of_anticommute {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) : imagDot e w=0 := by
  have hh := congrArg (fun q : Q => q.re) h
  simp only [Quaternion.mul_re,Quaternion.neg_re,he.1,hw.1,zero_mul,zero_sub] at hh
  unfold imagDot
  nlinarith

theorem linear_pure_unit {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (a b : ℝ) (hab : a^2+b^2=1) :
    PureUnit (a • e+b • w) := by
  refine ⟨?_,norm_one_of_sq _ ?_⟩
  · simp [he.1,hw.1]
  · calc
      Quaternion.normSq (a • e+b • w) =
          a^2*(e.imI^2+e.imJ^2+e.imK^2)+
          b^2*(w.imI^2+w.imJ^2+w.imK^2)+2*a*b*imagDot e w := by
        rw [Quaternion.normSq_def']
        simp only [Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK,
          Quaternion.smul_re,Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,
          smul_eq_mul,he.1,hw.1,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
        unfold imagDot
        ring
      _ = 1 := by rw [pure_im_sq e he,pure_im_sq w hw,dot_of_anticommute he hw h]; linarith

theorem product_pure_unit {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) : PureUnit (e*w) := by
  refine ⟨?_,by rw [norm_mul,he.2,hw.2,mul_one]⟩
  have hh := dot_of_anticommute he hw h
  simp only [Quaternion.mul_re,he.1,hw.1,zero_mul,zero_sub]
  unfold imagDot at hh
  linarith

theorem scalar_pure_norm {w : Q} (hw : PureUnit w) (a b : ℝ)
    (h : a^2+b^2=1) : ‖b • (1:Q)+a • w‖=1 := by
  apply norm_one_of_sq
  calc
    Quaternion.normSq (b • (1:Q)+a • w) =
        b^2+a^2*(w.imI^2+w.imJ^2+w.imK^2) := by
      rw [Quaternion.normSq_def']
      simp only [Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK,
        Quaternion.smul_re,Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,
        Quaternion.one_re,Quaternion.one_imI,Quaternion.one_imJ,Quaternion.one_imK,
        smul_eq_mul,hw.1,mul_one,mul_zero,add_zero,zero_add]
      ring
    _ = 1 := by rw [pure_im_sq w hw,mul_one]; linarith

theorem normalize_pos_smul {q : Q} (hq : ‖q‖=1) {c : ℝ} (hc : 0<c) :
    normalize (c • q)=q := by
  unfold QuaternionCharacter.normalize
  rw [norm_smul,Real.norm_of_nonneg hc.le,hq,mul_one,
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

def minusDir (e w : Q) (A B : ℝ) : Q := (-A) • e+(-B) • w
def plusDir (e w : Q) (A B : ℝ) : Q := A • e+(-B) • w
def regularEdge (e w : Q) (A B : ℝ) : Q := B • (1:Q)+A • (e*w)

theorem edge_directions {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (A B : ℝ) (hab : A^2+B^2=1) :
    PureUnit (minusDir e w A B) ∧ PureUnit (plusDir e w A B) :=
  ⟨linear_pure_unit he hw h (-A) (-B) (by nlinarith),
    linear_pure_unit he hw h A (-B) (by nlinarith)⟩

theorem edge_regular_norm {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (A B : ℝ) (hab : A^2+B^2=1) :
    ‖regularEdge e w A B‖=1 :=
  scalar_pure_norm (product_pure_unit he hw h) A B hab

theorem edge_product {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (A B : ℝ) :
    plusDir e w A B * minusDir e w A B =
      (A^2-B^2) • (1:Q)+(-2*A*B) • (e*w) := by
  unfold plusDir minusDir
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,pure_square he,
    pure_square hw,h,smul_neg]
  apply Quaternion.ext <;>
    simp only [Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK,
      Quaternion.smul_re,Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,
      Quaternion.one_re,Quaternion.one_imI,Quaternion.one_imJ,Quaternion.one_imK,
      Quaternion.neg_re,Quaternion.neg_imI,Quaternion.neg_imJ,Quaternion.neg_imK,smul_eq_mul] <;> ring

/-- Cancel the vanishing radial factor before extending the transport
to the antipodal pair. No assertion about a singular normalization is
made at B=0. -/
theorem edge_raw_formula {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (A B : ℝ) (hab : A^2+B^2=1) :
    transportRaw (minusDir e w A B) (plusDir e w A B) =
      (2*B) • regularEdge e w A B := by
  unfold transportRaw regularEdge
  rw [edge_product he hw h]
  have hc : A^2-B^2=1-2*B^2 := by linarith
  rw [hc]
  apply Quaternion.ext <;>
    simp only [Quaternion.sub_re,Quaternion.sub_imI,Quaternion.sub_imJ,Quaternion.sub_imK,
      Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK,
      Quaternion.smul_re,Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,
      Quaternion.one_re,Quaternion.one_imI,Quaternion.one_imJ,Quaternion.one_imK,smul_eq_mul] <;> ring

theorem edge_transport {e w : Q} (he : PureUnit e) (hw : PureUnit w)
    (h : w*e= -(e*w)) (A B : ℝ) (hab : A^2+B^2=1) (hB : 0<B) :
    transport (minusDir e w A B) (plusDir e w A B)=regularEdge e w A B := by
  unfold transport
  rw [edge_raw_formula he hw h A B hab]
  exact normalize_pos_smul (edge_regular_norm he hw h A B hab) (by positivity)

theorem regular_zero (e w : Q) : regularEdge e w 1 0=e*w := by simp [regularEdge]

theorem edge_antipodal_intertwines {e w : Q} (he : PureUnit e)
    (h : w*e= -(e*w)) : (e*w)*(-e)=e*(e*w) := by
  rw [mul_neg,mul_assoc,h,mul_neg,neg_neg]

/-! Coordinate of the regularized product at radius zero. -/

theorem coord_linear (u h k : Q) (a b : ℝ) :
    coord (a • h+b • k) u=(a:ℂ)*coord h u+(b:ℂ)*coord k u := by
  apply Complex.ext <;>
    simp only [coord,imagDot,Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK,
      Quaternion.smul_re,Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem coord_right_axis (q u : Q) (hu : PureUnit u) :
    coord (q*u) u=coord q u*Complex.I := by
  apply Complex.ext
  · simp only [coord,imagDot,Quaternion.mul_re,hu.1,mul_zero,zero_sub,
      Complex.mul_re,Complex.I_re,Complex.I_im,mul_one]
    ring
  · change imagDot (q*u) u=q.re*1+imagDot q u*0
    rw [mul_one,mul_zero,add_zero]
    calc
      imagDot (q*u) u=q.re*(u.imI^2+u.imJ^2+u.imK^2) := by
        unfold imagDot
        simp only [Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK,hu.1,mul_zero]
        ring
      _=q.re := by rw [pure_im_sq u hu,mul_one]

theorem neg_pure_unit (e : Q) (he : PureUnit e) : PureUnit (-e) :=
  ⟨by simp [he.1],by rw [norm_neg,he.2]⟩

def transverse (e f : Q) (w : Circle) : Q :=
  w.val.re • f+w.val.im • (e*f)

theorem transverse_continuous (e f : Q) : Continuous (transverse e f) :=
  ((Complex.continuous_re.comp continuous_subtype_val).smul continuous_const).add
    ((Complex.continuous_im.comp continuous_subtype_val).smul continuous_const)

theorem circle_xy (w : Circle) : w.val.re^2+w.val.im^2=1 := by
  have h := Complex.sq_norm w.val
  rw [circleNorm,Complex.normSq_apply] at h
  nlinarith

theorem transverse_anti {e f : Q} (he : PureUnit e) (h : f*e= -(e*f))
    (w : Circle) : transverse e f w*e= -(e*transverse e f w) := by
  have h' : (e*f)*e= -(e*(e*f)) := by rw [mul_assoc,h,mul_neg]
  unfold transverse
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h,h',smul_neg,neg_add]

theorem transverse_unit {e f : Q} (he : PureUnit e) (hf : PureUnit f)
    (h : f*e= -(e*f)) (w : Circle) : PureUnit (transverse e f w) := by
  have h' : (e*f)*f= -(f*(e*f)) := by
    rw [mul_assoc,pure_square hf,mul_neg,mul_one,← mul_assoc,h,neg_mul,mul_assoc,
      pure_square hf,mul_neg,mul_one,neg_neg]
  exact linear_pure_unit hf (product_pure_unit he hf h) h' _ _ (circle_xy w)

theorem limiting_product {e f : Q} (he : PureUnit e) (h : f*e= -(e*f))
    (R : Q) (w : Circle) :
    R*(e*transverse e f w)=
      w.val.re • (R*(e*f))+w.val.im • ((R*(e*f))*(-e)) := by
  have h1 : e*(e*f)= -f := by rw [← mul_assoc,pure_square he,neg_mul,one_mul]
  have h2 : (e*f)*(-e)= -f := by
    rw [mul_neg,mul_assoc,h,mul_neg,← mul_assoc,pure_square he,neg_mul,one_mul,neg_neg]
  unfold transverse
  simp only [mul_add,mul_smul_comm]
  rw [h1,mul_assoc R (e*f) (-e),h2]

theorem limiting_coord {e f : Q} (he : PureUnit e) (h : f*e= -(e*f))
    (R : Q) (w : Circle) :
    coord (R*(e*transverse e f w)) (-e)=
      coord (R*(e*f)) (-e)*w.val := by
  rw [limiting_product he h,coord_linear,coord_right_axis _ _ (neg_pure_unit e he)]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

/-- A continuous meridian family whose endpoint is the regularized
positive meridian rotation has degree one at the other endpoint.
The homotopy is a genuine map into the circle on the compact
annulus; no choice of the initial angle is required. -/
theorem meridian_homotopy_degree (H : Interval × Circle → Circle)
    (hH : Continuous H) (c : Circle) (h0 : ∀ w, H (lo,w)=c*w) :
    ∃ a : AngleLift (fun t => H (hi,Circle.exp (2*Real.pi*t))), increment a=1 := by
  obtain ⟨g,hg,hge⟩ := TubeBoundaryCharacter.homotopy_correction H hH
  let L : AngleLift (fun t => H (hi,Circle.exp (2*Real.pi*t))) :=
    { angle := fun t => Complex.arg c.val+2*Real.pi*t+g (Circle.exp (2*Real.pi*t))
      continuous_angle := (continuous_const.add (continuous_const.mul continuous_id) |>.add
        (hg.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))).continuousOn
      covers := by
        intro t ht
        rw [Circle.exp_add,Circle.exp_add,Circle.exp_arg]
        have he := hge (Circle.exp (2*Real.pi*t))
        change H (hi,Circle.exp (2*Real.pi*t))=H (lo,Circle.exp (2*Real.pi*t))*
          unitExp (g (Circle.exp (2*Real.pi*t))) at he
        rw [h0] at he
        exact he.symm }
  refine ⟨L,?_⟩
  unfold increment
  change (Complex.arg c.val+2*Real.pi*1+g (Circle.exp (2*Real.pi*1))-
      (Complex.arg c.val+2*Real.pi*0+g (Circle.exp (2*Real.pi*0))))/(2*Real.pi)=1
  rw [mul_one,mul_zero,Circle.exp_zero]
  have hp : Circle.exp (2*Real.pi)=1 := by simpa using Circle.exp_int_mul_two_pi (1:ℤ)
  rw [hp]
  field_simp [Real.pi_ne_zero] <;> ring

#print axioms pure_im_sq
#print axioms linear_pure_unit
#print axioms product_pure_unit
#print axioms edge_directions
#print axioms edge_regular_norm
#print axioms edge_raw_formula
#print axioms edge_transport
#print axioms edge_antipodal_intertwines
#print axioms transverse_unit
#print axioms transverse_anti
#print axioms limiting_coord
#print axioms meridian_homotopy_degree
end KnotGeometry.QuaternionMeridian
