import KnotGeometry.QuaternionMeridianFamily

/-! Geometric meridian normalization of the polygon character.

The annular family is the actual perpendicular disk at the midpoint of
an edge, with the center removed for positive radii. Its only singular
transport at radius zero belongs to the selected edge. Rebase the cyclic
holonomy at that edge and regularize it by QuaternionMeridianFamily.
This proves degree +1, not a local crossing count. -/
noncomputable section
namespace KnotGeometry.PolygonMeridian
open Set PolygonCycle PolygonRealization QuaternionCharacter QuaternionMeridian
open QuaternionMeridianFamily BoundaryDegree FramingWinding MiterTube
open scoped Quaternion

def midpointTime : Time := ⟨1/2,by norm_num⟩
def midpoint (P : Polygon) (i : Edge P.n) : R3 :=
  polygonMap P (sample i midpointTime)

theorem midpoint_other_edge (P : Polygon) (hi : Function.Injective (polygonMap P))
    (i j : Edge P.n) (hj : j≠i) (t : Time) :
    segment (P.at j) (P.at (next j)) t≠midpoint P i := by
  intro he
  have hh : sample j t=sample i midpointTime := hi he
  have hm : midpointTime.val<1 := by norm_num [midpointTime]
  rcases lt_or_eq_of_le t.property.2 with ht|ht
  · exact hj (half_sample_injective ht hm hh).1
  · have h : t=oneTime := Subtype.ext ht
    subst t
    rw [sample_end] at hh
    have h' := (half_sample_injective (by norm_num [zeroTime]) hm hh).2
    have hv := congrArg Subtype.val h'
    norm_num [zeroTime,midpointTime] at hv

theorem midpoint_not_vertex (P : Polygon) (hi : Function.Injective (polygonMap P))
    (i j : Edge P.n) : point (P.at j)≠midpoint P i := by
  intro he
  have hh : sample j zeroTime=sample i midpointTime := hi (by change segment (P.at j) (P.at (next j)) zeroTime = midpoint P i; simpa only [PolygonRealization.segment_zero] using he)
  have h := (half_sample_injective (by norm_num [zeroTime])
    (by norm_num [midpointTime]) hh).2
  have hv := congrArg Subtype.val h
  norm_num [zeroTime,midpointTime] at hv

theorem delta_ne_of_vertex (a : V) (p : R3) (h : point a≠p) : delta a p≠0 := by
  intro he
  have hx := congrArg (fun q : Q => q.imI) he
  have hy := congrArg (fun q : Q => q.imJ) he
  have hz := congrArg (fun q : Q => q.imK) he
  change (a.x:ℝ)-p.1=0 at hx
  change (a.y:ℝ)-p.2.1=0 at hy
  change (a.z:ℝ)-p.2.2=0 at hz
  exact h (Prod.ext (by change (a.x:ℝ)=p.1; linarith)
    (Prod.ext (by change (a.y:ℝ)=p.2.1; linarith)
      (by change (a.z:ℝ)=p.2.2; linarith)))

def rawRadial (a : V) (p : R3) : Q := QuaternionCharacter.normalize (delta a p)

theorem rawRadial_unit (a : V) (p : R3) (h : delta a p≠0) :
    PureUnit (rawRadial a p) := by
  refine ⟨?_,normalize_norm _ h⟩
  change (‖delta a p‖⁻¹:ℝ) • (0:ℝ)=0
  simp

/-- Antipodal endpoint directions force the viewpoint onto that
particular closed edge, even if it is on another edge of the polygon. -/
theorem antipodal_segment (a b : V) (p : R3)
    (ha : delta a p≠0) (hb : delta b p≠0)
    (he : rawRadial b p= -(rawRadial a p)) :
    ∃ t : Time, segment a b t=p := by
  let A := ‖delta a p‖
  let B := ‖delta b p‖
  have hA : 0<A := norm_pos_iff.mpr ha
  have hB : 0<B := norm_pos_iff.mpr hb
  have h1 : A • rawRadial a p=delta a p := normalize_scale _ ha
  have h2 : B • rawRadial b p=delta b p := normalize_scale _ hb
  have hsum : B • delta a p+A • delta b p=0 := by
    rw [← h1,← h2,he]
    simp only [smul_neg,smul_smul]
    rw [mul_comm B A,add_neg_cancel]
  have hx := congrArg (fun q : Q => q.imI) hsum
  have hy := congrArg (fun q : Q => q.imJ) hsum
  have hz := congrArg (fun q : Q => q.imK) hsum
  change B*((a.x:ℝ)-p.1)+A*((b.x:ℝ)-p.1)=0 at hx
  change B*((a.y:ℝ)-p.2.1)+A*((b.y:ℝ)-p.2.1)=0 at hy
  change B*((a.z:ℝ)-p.2.2)+A*((b.z:ℝ)-p.2.2)=0 at hz
  have hd : 0<A+B := add_pos hA hB
  let t : Time := ⟨A/(A+B),div_nonneg hA.le hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hcoord (x y z : ℝ) (h : B*(x-z)+A*(y-z)=0) : lerp x y t.val=z := by
    change (1-A/(A+B))*x+A/(A+B)*y=z
    field_simp [hd.ne'] <;> linarith
  exact ⟨t,Prod.ext (hcoord _ _ _ hx) (Prod.ext (hcoord _ _ _ hy) (hcoord _ _ _ hz))⟩

def meridianPoint (c : R3) (e f : Q) (r : ℝ) (w : Circle) : R3 :=
  let v := transverse e f w
  (c.1+r*v.imI,c.2.1+r*v.imJ,c.2.2+r*v.imK)

theorem meridianPoint_zero (c : R3) (e f : Q) (w : Circle) :
    meridianPoint c e f 0 w=c := by simp [meridianPoint]

theorem meridianPoint_joint (c : R3) (e f : Q) :
    Continuous (fun x : ℝ × Circle => meridianPoint c e f x.1 x.2) := by
  have h := (transverse_continuous e f).comp (continuous_snd : Continuous (Prod.snd : ℝ × Circle → Circle))
  exact (continuous_const.add (continuous_fst.mul (Quaternion.continuous_imI.comp h))).prodMk
    ((continuous_const.add (continuous_fst.mul (Quaternion.continuous_imJ.comp h))).prodMk
      (continuous_const.add (continuous_fst.mul (Quaternion.continuous_imK.comp h))))

theorem delta_meridian (a : V) (c : R3) {e f : Q} (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) (r : ℝ) (w : Circle) :
    delta a (meridianPoint c e f r w)=delta a c-r • transverse e f w := by
  have hp := (transverse_unit he hf ha w).1
  apply Quaternion.ext <;>
    simp [delta,meridianPoint,QuaternionCharacter.pure,hp] <;> ring

def hypotenuse (L : ℝ) (r : ℝ) : ℝ := Real.sqrt (L^2+r^2)
theorem hypotenuse_pos {L : ℝ} (hL : 0<L) (r : ℝ) : 0<hypotenuse L r :=
  Real.sqrt_pos.2 (by nlinarith)

def coeffA (L r : ℝ) : ℝ := L/hypotenuse L r
def coeffB (L r : ℝ) : ℝ := r/hypotenuse L r

theorem coeff_unit {L : ℝ} (hL : 0<L) (r : ℝ) :
    coeffA L r^2+coeffB L r^2=1 := by
  have hn := (hypotenuse_pos hL r).ne'
  have hs : hypotenuse L r^2=L^2+r^2 := Real.sq_sqrt (by positivity)
  unfold coeffA coeffB
  field_simp [hn]
  nlinarith

theorem coeff_zero {L : ℝ} (hL : 0<L) : coeffA L 0=1 ∧ coeffB L 0=0 := by
  have h : hypotenuse L 0=L := by
    unfold hypotenuse
    rw [zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.sqrt_sq_eq_abs,abs_of_pos hL]
  simp [coeffA,coeffB,h,hL.ne']

theorem coeffA_cont {L : ℝ} (hL : 0<L) : Continuous (coeffA L) :=
  continuous_const.div (by unfold hypotenuse; fun_prop) (fun r => (hypotenuse_pos hL r).ne')
theorem coeffB_cont {L : ℝ} (hL : 0<L) : Continuous (coeffB L) :=
  continuous_id.div (by unfold hypotenuse; fun_prop) (fun r => (hypotenuse_pos hL r).ne')

theorem endpoint_direction (a : V) (c : R3) {e f : Q} (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) {L : ℝ} (hL : 0<L) (r : ℝ) (w : Circle)
    (h : delta a c=(-L) • e) :
    rawRadial a (meridianPoint c e f r w)=
      minusDir e (transverse e f w) (coeffA L r) (coeffB L r) := by
  have hd := hypotenuse_pos hL r
  have heq : delta a (meridianPoint c e f r w)=
      hypotenuse L r • minusDir e (transverse e f w) (coeffA L r) (coeffB L r) := by
    rw [delta_meridian a c he hf ha,h]
    unfold minusDir coeffA coeffB
    rw [smul_add,smul_smul,smul_smul]
    have h1 : hypotenuse L r*(L/hypotenuse L r)=L := by field_simp [hd.ne']
    have h2 : hypotenuse L r*(r/hypotenuse L r)=r := by field_simp [hd.ne']
    rw [mul_neg,mul_neg,h1,h2,sub_eq_add_neg,neg_smul,neg_smul]
  unfold rawRadial
  rw [heq]
  exact normalize_pos_smul (edge_directions he (transverse_unit he hf ha w)
    (transverse_anti he ha w) _ _ (coeff_unit hL r)).1.2 hd

theorem endpoint_direction' (a : V) (c : R3) {e f : Q} (he : PureUnit e) (hf : PureUnit f)
    (ha : f*e= -(e*f)) {L : ℝ} (hL : 0<L) (r : ℝ) (w : Circle)
    (h : delta a c=L • e) :
    rawRadial a (meridianPoint c e f r w)=
      plusDir e (transverse e f w) (coeffA L r) (coeffB L r) := by
  have hd := hypotenuse_pos hL r
  have heq : delta a (meridianPoint c e f r w)=
      hypotenuse L r • plusDir e (transverse e f w) (coeffA L r) (coeffB L r) := by
    rw [delta_meridian a c he hf ha,h]
    unfold plusDir coeffA coeffB
    rw [smul_add,smul_smul,smul_smul,mul_neg]
    have h1 : hypotenuse L r*(L/hypotenuse L r)=L := by field_simp
    have h2 : hypotenuse L r*(r/hypotenuse L r)=r := by field_simp
    rw [h1,h2,sub_eq_add_neg,neg_smul]
  unfold rawRadial
  rw [heq]
  exact normalize_pos_smul (edge_directions he (transverse_unit he hf ha w)
    (transverse_anti he ha w) _ _ (coeff_unit hL r)).2.2 hd

def shiftedIndex (P : Polygon) (i : Edge P.n) (k : ℕ) : Edge P.n :=
  edgeNat P (i.val+k)

theorem shifted_zero (P : Polygon) (i : Edge P.n) : shiftedIndex P i 0=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem shifted_succ (P : Polygon) (i : Edge P.n) (k : ℕ) :
    shiftedIndex P i (k+1)=next (shiftedIndex P i k) := by
  unfold shiftedIndex
  rw [← Nat.add_assoc,edgeNat_next]

theorem shifted_period (P : Polygon) (i : Edge P.n) :
    shiftedIndex P i (P.n+1)=i := by
  apply Fin.ext
  change (i.val+(P.n+1))%(P.n+1)=i.val
  rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt]

theorem shifted_ne (P : Polygon) (i : Edge P.n) (k : ℕ)
    (hk : 0<k) (hk' : k<P.n+1) : shiftedIndex P i k≠i := by
  intro h
  have hv := congrArg Fin.val h
  change (i.val+k)%(P.n+1)=i.val at hv
  have hi := i.isLt
  by_cases hh : i.val+k<P.n+1
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have hge : P.n + 1 ≤ i.val + k := by omega
    have hlt : i.val + k - (P.n + 1) < P.n + 1 := by omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt] at hv
    omega

theorem directions_period (P : Polygon) (p : Complement P) (k : ℕ) :
    directions P p (k+(P.n+1))=directions P p k := by
  unfold directions
  congr 1
  apply Fin.ext
  change (k+(P.n+1))%(P.n+1)=k%(P.n+1)
  rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod]

theorem rebase_coord (P : Polygon) (p : Complement P) (k : ℕ) :
    coord (product (fun j => directions P p (k+j)) (P.n+1)) (directions P p k)=
      (polygonCharacter P p:ℂ) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add]
    rfl
  | succ k ih =>
    let u : ℕ → Q := fun j => directions P p (k+j)
    have h0 : u (P.n+1)=u 0 := by simpa [u] using directions_period P p k
    have h1 : u (P.n+1+1)=u 1 := by
      change directions P p (k+(P.n+1+1))=directions P p (k+1)
      rw [show k+(P.n+1+1)=k+1+(P.n+1) by omega,directions_period]
    have hh := cyclic_coord u P.n (fun j => radial_unit P p _) h0 h1
    have he : shift u=(fun j => directions P p (k+1+j)) := by
      funext j
      change directions P p (k+(j+1))=directions P p (k+1+j)
      rw [show k+(j+1)=k+1+j by omega]
    rw [he] at hh
    exact hh.symm.trans ih

theorem product_prefix (u v : ℕ → Q) (n : ℕ)
    (h : ∀ k≤n,u k=v k) : product u n=product v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product,product,h n (by omega),h (n+1) le_rfl,ih (fun k hk => h k (by omega))]

structure Data (P : Polygon) (i : Edge P.n) where
  e : Q
  f : Q
  e_unit : PureUnit e
  f_unit : PureUnit f
  anti : f*e= -(e*f)
  L : ℝ
  L_pos : 0<L
  start : delta (P.at i) (midpoint P i)=(-L) • e
  finish : delta (P.at (next i)) (midpoint P i)=L • e
  ρ : ℝ
  ρ_pos : 0<ρ
  avoids : ∀ (t : Interval) (w : Circle), t≠lo →
    meridianPoint (midpoint P i) e f (ρ*t.val) w ∉ range (polygonMap P)

variable {P : Polygon} {i : Edge P.n} (D : Data P i)

def view (p : Interval × Circle) : R3 :=
  meridianPoint (midpoint P i) D.e D.f (D.ρ*p.1.val) p.2

theorem view_continuous : Continuous (view D) :=
  (meridianPoint_joint _ _ _).comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

theorem view_zero (w : Circle) : view D (lo,w)=midpoint P i := by
  simp [view,lo,meridianPoint_zero]

theorem view_vertex_ne (hP : Function.Injective (polygonMap P))
    (p : Interval × Circle) (j : Edge P.n) : delta (P.at j) (view D p)≠0 := by
  by_cases ht : p.1=lo
  · rcases p with ⟨t,w⟩
    change t=lo at ht
    subst t
    rw [view_zero]
    exact delta_ne_of_vertex _ _ (midpoint_not_vertex P hP i j)
  · exact vertex_delta_ne P ⟨view D p,D.avoids p.1 p.2 ht⟩ j

def direction (p : Interval × Circle) (k : ℕ) : Q :=
  rawRadial (P.at (shiftedIndex P i (min k (P.n+1)))) (view D p)

theorem direction_continuous (hP : Function.Injective (polygonMap P)) (k : ℕ) :
    Continuous (fun p => direction D p k) :=
  normalize_continuous _ ((delta_continuous _).comp (view_continuous D))
    (fun p => view_vertex_ne D hP p _)

theorem direction_unit (hP : Function.Injective (polygonMap P)) (p : Interval × Circle) (k : ℕ) :
    PureUnit (direction D p k) := rawRadial_unit _ _ (view_vertex_ne D hP p _)

theorem direction_zero (p : Interval × Circle) :
    direction D p 0=minusDir D.e (transverse D.e D.f p.2)
      (coeffA D.L (D.ρ*p.1.val)) (coeffB D.L (D.ρ*p.1.val)) := by
  unfold direction
  rw [Nat.min_eq_left (by omega : 0≤P.n+1),shifted_zero]
  exact endpoint_direction _ _ D.e_unit D.f_unit D.anti D.L_pos _ _ D.start

theorem direction_one (p : Interval × Circle) :
    direction D p 1=plusDir D.e (transverse D.e D.f p.2)
      (coeffA D.L (D.ρ*p.1.val)) (coeffB D.L (D.ρ*p.1.val)) := by
  unfold direction
  rw [Nat.min_eq_left (by omega : 1≤P.n+1),show (1:ℕ)=0+1 by rfl,shifted_succ,shifted_zero]
  exact endpoint_direction' _ _ D.e_unit D.f_unit D.anti D.L_pos _ _ D.finish

theorem direction_closed (p : Interval × Circle) :
    direction D p (P.n+1)=direction D p 0 := by
  unfold direction
  rw [min_self,shifted_period,Nat.min_eq_left (by omega : 0≤P.n+1),shifted_zero]

theorem direction_regular (hP : Function.Injective (polygonMap P))
    (p : Interval × Circle) (k : ℕ) :
    direction D p (k+1+1)≠ -(direction D p (k+1)) := by
  by_cases hk : k+1<P.n+1
  · unfold direction
    rw [Nat.min_eq_left (by omega : k+1+1≤P.n+1),
      Nat.min_eq_left hk.le,shifted_succ]
    intro he
    let j := shiftedIndex P i (k+1)
    obtain ⟨t,ht⟩ := antipodal_segment (P.at j) (P.at (next j)) (view D p)
      (view_vertex_ne D hP p j) (view_vertex_ne D hP p (next j)) he
    by_cases hz : p.1=lo
    · rcases p with ⟨s,w⟩
      change s=lo at hz
      subst s
      rw [view_zero] at ht
      exact midpoint_other_edge P hP i j (shifted_ne P i _ (by omega) hk) t ht
    · exact D.avoids p.1 p.2 hz ⟨sample j t,ht⟩
  · have he : direction D p (k+1+1)=direction D p (k+1) := by
      unfold direction
      rw [Nat.min_eq_right (by omega : P.n+1≤k+1+1),Nat.min_eq_right (by omega : P.n+1≤k+1)]
    rw [he]
    intro hh
    have hn := (direction_unit D hP p (k+1)).2
    have hz : direction D p (k+1)=0 := by
      have hs : direction D p (k+1)+direction D p (k+1)=0 := by
        calc
          _ = direction D p (k+1)+ -(direction D p (k+1)) := congrArg (fun q => direction D p (k+1)+q) hh
          _ = 0 := add_neg_cancel _
      have h := congrArg (fun q : Q => (1/2:ℝ) • q) hs
      change (1/2:ℝ) • (direction D p (k+1)+direction D p (k+1)) = (1/2:ℝ) • (0:Q) at h
      rw [← two_smul ℝ,smul_smul,smul_zero] at h
      norm_num at h
      exact h
    rw [hz,norm_zero] at hn
    norm_num at hn

def family (hP : Function.Injective (polygonMap P)) : Family D.e D.f P.n where
  A := fun t => coeffA D.L (D.ρ*t.val)
  B := fun t => coeffB D.L (D.ρ*t.val)
  A_cont := (coeffA_cont D.L_pos).comp (continuous_const.mul continuous_subtype_val)
  B_cont := (coeffB_cont D.L_pos).comp (continuous_const.mul continuous_subtype_val)
  unit := fun t => coeff_unit D.L_pos _
  A_zero := by simpa [lo] using (coeff_zero D.L_pos).1
  B_zero := by simpa [lo] using (coeff_zero D.L_pos).2
  B_pos := by
    intro t ht
    have hp : 0<t.val := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    exact div_pos (mul_pos D.ρ_pos hp) (hypotenuse_pos D.L_pos _)
  u := direction D
  u_cont := direction_continuous D hP
  u_pure := direction_unit D hP
  first := direction_zero D
  second := direction_one D
  closed := direction_closed D
  tail_regular := direction_regular D hP
  zero_indep := by intro w k; unfold direction; rw [view_zero,view_zero]

theorem hi_ne_lo : hi≠lo := by
  intro he
  have h := congrArg Subtype.val he
  norm_num [hi,lo] at h

def meridianCharacter (w : Circle) : Circle :=
  polygonCharacter P ⟨view D (hi,w),D.avoids hi w hi_ne_lo⟩

theorem meridianCharacter_continuous : Continuous (meridianCharacter D) :=
  (polygonCharacter_continuous P).comp
    (((view_continuous D).comp (continuous_const.prodMk continuous_id)).subtype_mk _)

theorem meridianCharacter_degree (hP : Function.Injective (polygonMap P)) :
    ∃ a : AngleLift (fun t => meridianCharacter D (Circle.exp (2*Real.pi*t))),
      increment a=1 := by
  apply meridian_degree (family D hP) D.e_unit D.f_unit D.anti
  intro w
  let p : Complement P := ⟨view D (hi,w),D.avoids hi w hi_ne_lo⟩
  have hh (k : ℕ) (hk : k≤P.n+1) :
      direction D (hi,w) k=directions P p (i.val+k) := by
    unfold direction
    rw [Nat.min_eq_left hk]
    rfl
  change (polygonCharacter P p:ℂ)=coord (product (direction D (hi,w)) (P.n+1)) (direction D (hi,w) 0)
  have hprod := product_prefix _ (fun j => directions P p (i.val+j)) _ hh
  have hzero := hh 0 (by omega)
  simp only [hprod,hzero,Nat.add_zero]
  exact (rebase_coord P p i.val).symm

#print axioms midpoint_other_edge
#print axioms midpoint_not_vertex
#print axioms antipodal_segment
#print axioms delta_meridian
#print axioms endpoint_direction
#print axioms endpoint_direction'
#print axioms shifted_ne
#print axioms rebase_coord
#print axioms direction_regular
#print axioms family
#print axioms meridianCharacter_continuous
#print axioms meridianCharacter_degree
end KnotGeometry.PolygonMeridian
