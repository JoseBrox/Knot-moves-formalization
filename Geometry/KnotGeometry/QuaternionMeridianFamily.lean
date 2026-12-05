import KnotGeometry.QuaternionMeridian

/-! Regularize the complete cyclic holonomy, rather than only its
singular first factor. Cyclic change of initial vertex preserves the
complex character exactly. A continuous family of radial directions
with one singular edge yields a genuine circle-valued meridian homotopy
and degree one. The hypotheses here are local geometric hypotheses on
the directions, not assumed winding numbers. -/
noncomputable section
namespace KnotGeometry.QuaternionMeridianFamily
open QuaternionCharacter QuaternionMeridian BoundaryDegree FramingWinding GlobalFraming
open scoped Quaternion

theorem real_trace (a b : Q) : (a*b).re=(b*a).re := by
  simp only [Quaternion.mul_re]
  ring

theorem imagDot_real (a u : Q) (hu : PureUnit u) :
    imagDot a u= - (a*u).re := by
  simp only [imagDot,Quaternion.mul_re,hu.1,mul_zero,zero_sub]
  ring

theorem coord_cycle (q R u v : Q) (hu : PureUnit u) (hv : PureUnit v)
    (hR : R*v=u*R) :
    coord (R*q) u=coord (q*R) v := by
  apply Complex.ext
  · exact real_trace R q
  · change imagDot (R*q) u=imagDot (q*R) v
    rw [imagDot_real _ _ hu,imagDot_real _ _ hv]
    have he : ((R*q)*u).re=((q*R)*v).re := by
      calc
        _ = (R*(q*u)).re := by rw [mul_assoc]
        _ = ((q*u)*R).re := real_trace _ _
        _ = (q*(u*R)).re := by rw [mul_assoc]
        _ = ((q*R)*v).re := by rw [← hR,← mul_assoc]
    rw [he]

def shift (u : ℕ → Q) : ℕ → Q := fun i => u (i+1)

theorem product_shift (u : ℕ → Q) (n : ℕ) :
    product u (n+1)=product (shift u) n*transport (u 0) (u 1) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    change transport (u (n+1)) (u (n+1+1))*product u (n+1)=
      (transport (u (n+1)) (u (n+1+1))*product (shift u) n)*
        transport (u 0) (u 1)
    rw [ih,mul_assoc]

/-- Rotate the starting vertex by one, without changing the character. -/
theorem cyclic_coord (u : ℕ → Q) (n : ℕ) (hu : ∀ i,PureUnit (u i))
    (h0 : u (n+1)=u 0) (h1 : u (n+1+1)=u 1) :
    coord (product u (n+1)) (u 0)=
      coord (product (shift u) (n+1)) (u 1) := by
  have hR : product (shift u) n*u 1=u 0*product (shift u) n := by
    have hh := product_intertwines (shift u) (fun i => hu (i+1)) n
    change product (shift u) n*u 1=u (n+1)*product (shift u) n at hh
    rwa [h0] at hh
  have he : product (shift u) (n+1)=
      transport (u 0) (u 1)*product (shift u) n := by
    change transport (u (n+1)) (u (n+1+1))*product (shift u) n=_
    rw [h0,h1]
  rw [product_shift,he]
  exact coord_cycle _ _ _ _ (hu 0) (hu 1) hR

/-- Beyond the final radial direction the sequence may be extended
constantly. Consequently the nonsingular-tail condition is harmless
outside the finite list. -/
structure Family (e f : Q) (n : ℕ) where
  A : Interval → ℝ
  B : Interval → ℝ
  A_cont : Continuous A
  B_cont : Continuous B
  unit : ∀ t,A t^2+B t^2=1
  A_zero : A lo=1
  B_zero : B lo=0
  B_pos : ∀ t, t≠lo → 0<B t
  u : Interval × Circle → ℕ → Q
  u_cont : ∀ i,Continuous (fun p => u p i)
  u_pure : ∀ p i,PureUnit (u p i)
  first : ∀ p,u p 0=minusDir e (transverse e f p.2) (A p.1) (B p.1)
  second : ∀ p,u p 1=plusDir e (transverse e f p.2) (A p.1) (B p.1)
  closed : ∀ p,u p (n+1)=u p 0
  tail_regular : ∀ p i,u p (i+1+1)≠ -(u p (i+1))
  zero_indep : ∀ w i,u (lo,w) (i+1)=u (lo,1) (i+1)

variable {e f : Q} {n : ℕ}

def tail (M : Family e f n) (p : Interval × Circle) : Q :=
  product (shift (M.u p)) n

theorem tail_norm (M : Family e f n) (p : Interval × Circle) : ‖tail M p‖=1 :=
  product_norm _ (fun i => M.u_pure p (i+1)) (M.tail_regular p) _

theorem tail_continuous (M : Family e f n) : Continuous (tail M) :=
  product_continuous (fun p => shift (M.u p)) (fun i => M.u_cont (i+1))
    (fun p i => M.u_pure p (i+1)) M.tail_regular _

theorem tail_intertwines (M : Family e f n) (p : Interval × Circle) :
    tail M p*M.u p 1=M.u p 0*tail M p := by
  have hh := product_intertwines (shift (M.u p)) (fun i => M.u_pure p (i+1)) n
  change tail M p*M.u p 1=M.u p (n+1)*tail M p at hh
  rwa [M.closed p] at hh

def firstRegular (M : Family e f n) (p : Interval × Circle) : Q :=
  regularEdge e (transverse e f p.2) (M.A p.1) (M.B p.1)

theorem firstRegular_continuous (M : Family e f n) : Continuous (firstRegular M) :=
  ((M.B_cont.comp continuous_fst).smul continuous_const).add
    ((M.A_cont.comp continuous_fst).smul
      (continuous_const.mul ((transverse_continuous e f).comp continuous_snd)))

theorem firstRegular_norm (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) :
    ‖firstRegular M p‖=1 :=
  edge_regular_norm he (transverse_unit he hf ha p.2)
    (transverse_anti he ha p.2) _ _ (M.unit p.1)

theorem firstRegular_eq (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) (hp : p.1≠lo) :
    firstRegular M p=transport (M.u p 0) (M.u p 1) := by
  rw [M.first,M.second]
  exact (edge_transport he (transverse_unit he hf ha p.2)
    (transverse_anti he ha p.2) _ _ (M.unit p.1) (M.B_pos p.1 hp)).symm

theorem first_zero (M : Family e f n) (w : Circle) : M.u (lo,w) 0= -e := by
  rw [M.first,M.A_zero,M.B_zero]
  simp [minusDir]

theorem second_zero (M : Family e f n) (w : Circle) : M.u (lo,w) 1=e := by
  rw [M.second,M.A_zero,M.B_zero]
  simp [plusDir]

theorem firstRegular_zero (M : Family e f n) (w : Circle) :
    firstRegular M (lo,w)=e*transverse e f w := by
  unfold firstRegular
  rw [M.A_zero,M.B_zero]
  exact regular_zero _ _

theorem firstRegular_intertwines (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) :
    firstRegular M p*M.u p 0=M.u p 1*firstRegular M p := by
  by_cases hp : p.1=lo
  · rcases p with ⟨t,w⟩
    change t=lo at hp
    subst t
    rw [firstRegular_zero,first_zero,second_zero]
    exact edge_antipodal_intertwines he (transverse_anti he ha w)
  · rw [firstRegular_eq M he hf ha p hp]
    exact transport_intertwines (M.u_pure p 0) (M.u_pure p 1)

def regularProduct (M : Family e f n) (p : Interval × Circle) : Q :=
  tail M p*firstRegular M p

theorem regularProduct_continuous (M : Family e f n) : Continuous (regularProduct M) :=
  (tail_continuous M).mul (firstRegular_continuous M)

theorem regularProduct_norm (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) :
    ‖regularProduct M p‖=1 := by
  rw [regularProduct,norm_mul,tail_norm,firstRegular_norm M he hf ha,mul_one]

theorem regularProduct_commutes (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) :
    regularProduct M p*M.u p 0=M.u p 0*regularProduct M p := by
  unfold regularProduct
  rw [mul_assoc,firstRegular_intertwines M he hf ha,← mul_assoc,tail_intertwines,mul_assoc]

def regularCharacter (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) : Circle :=
  circleCoord (regularProduct M p) (M.u p 0) (regularProduct_norm M he hf ha p)
    (M.u_pure p 0) (regularProduct_commutes M he hf ha p)

theorem regularCharacter_continuous (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) : Continuous (regularCharacter M he hf ha) :=
  (coord_continuous (regularProduct M) (fun p => M.u p 0)
    (regularProduct_continuous M) (M.u_cont 0)).subtype_mk _

theorem tail_zero (M : Family e f n) (w : Circle) : tail M (lo,w)=tail M (lo,1) := by
  unfold tail
  congr 1
  funext i
  exact M.zero_indep w i

theorem regularProduct_zero (M : Family e f n) (w : Circle) :
    regularProduct M (lo,w)=tail M (lo,1)*(e*transverse e f w) := by
  rw [regularProduct,tail_zero,firstRegular_zero]

theorem transverse_one (e f : Q) : transverse e f 1=f := by
  simp [transverse]

theorem regularCharacter_zero (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (w : Circle) :
    regularCharacter M he hf ha (lo,w)=regularCharacter M he hf ha (lo,1)*w := by
  apply Subtype.ext
  change coord (regularProduct M (lo,w)) (M.u (lo,w) 0)=
    coord (regularProduct M (lo,1)) (M.u (lo,1) 0)*w.val
  rw [regularProduct_zero,regularProduct_zero,first_zero,first_zero,transverse_one]
  exact limiting_coord he ha _ w

theorem regularCharacter_actual (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (p : Interval × Circle) (hp : p.1≠lo) :
    (regularCharacter M he hf ha p:ℂ)=coord (product (M.u p) (n+1)) (M.u p 0) := by
  change coord (regularProduct M p) (M.u p 0)=_
  rw [regularProduct,firstRegular_eq M he hf ha p hp,product_shift]
  rfl

/-- The fully regularized holonomy proves the actual endpoint degree
when its nonzero-radius coordinates are those of the given circle map. -/
theorem meridian_degree (M : Family e f n) (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (C : Circle → Circle)
    (hC : ∀ w,(C w:ℂ)=coord (product (M.u (hi,w)) (n+1)) (M.u (hi,w) 0)) :
    ∃ a : AngleLift (fun t => C (Circle.exp (2*Real.pi*t))), increment a=1 := by
  obtain ⟨a,ha'⟩ := meridian_homotopy_degree (regularCharacter M he hf ha)
    (regularCharacter_continuous M he hf ha) (regularCharacter M he hf ha (lo,1))
    (regularCharacter_zero M he hf ha)
  have hh : hi≠lo := by
    intro h
    have h' := congrArg Subtype.val h
    norm_num [hi,lo] at h'
  have heq : ∀ w, regularCharacter M he hf ha (hi,w)=C w := fun w =>
    Subtype.ext ((regularCharacter_actual M he hf ha (hi,w) hh).trans (hC w).symm)
  refine ⟨⟨a.angle,a.continuous_angle,?_⟩,ha'⟩
  intro t ht
  exact (a.covers t ht).trans (heq _)

#print axioms coord_cycle
#print axioms product_shift
#print axioms cyclic_coord
#print axioms tail_continuous
#print axioms firstRegular_intertwines
#print axioms regularProduct_commutes
#print axioms regularCharacter_continuous
#print axioms regularCharacter_zero
#print axioms regularCharacter_actual
#print axioms meridian_degree
end KnotGeometry.QuaternionMeridianFamily
