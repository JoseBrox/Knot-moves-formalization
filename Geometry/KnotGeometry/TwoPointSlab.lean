import KnotGeometry.SlabMoves
import Mathlib.Topology.Order.IntermediateValue

/-! Simultaneous ordered two-point transport on every vertical fibre,
with the entire exterior of the unit slab fixed. Both marked points
are transported by one homeomorphism, with exact affine interpolation
between them. -/
noncomputable section
namespace KnotGeometry.TwoPointSlab
open SlabMoves

variable (a b : Plane → ℝ) (c d : ℝ)
variable (ha : Continuous a) (hb : Continuous b)
variable (hab : ∀ p, 0<a p ∧ a p<b p ∧ b p<1)
variable (hc : 0<c) (hcd : c<d) (hd : d<1)

def upperMark (p : Plane) : ℝ := (b p-a p)/(1-a p)

include hab in
theorem upperMark_bounds (p : Plane) : 0<upperMark a b p ∧ upperMark a b p<1 := by
  obtain ⟨h0,h1,h2⟩ := hab p
  have h : 0<1-a p := by linarith
  exact ⟨div_pos (sub_pos.mpr h1) h,(div_lt_one h).mpr (by linarith)⟩

include ha hb hab in
theorem upperMark_continuous : Continuous (upperMark a b) :=
  (hb.sub ha).div (continuous_const.sub ha) (fun p => by linarith [(hab p).2.1,(hab p).2.2])

def upperChart (c : ℝ) (h : c<1) : Space ≃ₜ Space where
  toFun p := (p.1,(p.2-c)/(1-c))
  invFun p := (p.1,c+(1-c)*p.2)
  left_inv := by
    rintro ⟨p,z⟩
    change (p,c+(1-c)*((z-c)/(1-c)))=(p,z)
    refine Prod.ext rfl ?_
    field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
  right_inv := by
    rintro ⟨p,z⟩
    change (p,(c+(1-c)*z-c)/(1-c))=(p,z)
    refine Prod.ext rfl ?_
    field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def first : Space ≃ₜ Space := vertical a (fun _ => c) ha continuous_const
  (fun p => ⟨(hab p).1,by linarith [(hab p).2.1,(hab p).2.2]⟩)
  (fun _ => ⟨hc,by linarith⟩)

def second : Space ≃ₜ Space := (upperChart c (by linarith)).trans
  ((vertical (upperMark a b) (fun _ => (d-c)/(1-c)) (upperMark_continuous a b ha hb hab)
    continuous_const (upperMark_bounds a b hab)
    (fun _ => ⟨div_pos (sub_pos.mpr hcd) (by linarith), (div_lt_one (by linarith : 0<1-c)).mpr (by linarith)⟩)).trans
    (upperChart c (by linarith)).symm)

def homeo : Space ≃ₜ Space := (first a b c d ha hab hc hcd hd).trans (second a b c d ha hb hab hcd hd)

def value (p : Plane) (z : ℝ) : ℝ :=
  c+(1-c)*warp (upperMark a b p) ((d-c)/(1-c)) ((warp (a p) c z-c)/(1-c))

theorem homeo_value (p : Plane) (z : ℝ) : homeo a b c d ha hb hab hc hcd hd (p,z)=(p,value a b c d p z) := rfl

include hab hc hcd hd in
theorem value_affine (p : Plane) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    value a b c d p (a p+(b p-a p)*t)=c+(d-c)*t := by
  obtain ⟨h0,h1,h2⟩ := hab p
  have ha1 : a p<1 := by linarith
  have hda : 0<1-a p := by linarith
  have hdc : 0<1-c := by linarith
  have hz : a p≤a p+(b p-a p)*t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h1.le) ht)
  have hz' : a p+(b p-a p)*t≤1 := by
    have h := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr h1.le)
    nlinarith
  have hq : (warp (a p) c (a p+(b p-a p)*t)-c)/(1-c)=upperMark a b p*t := by
    rw [warp_upper h0 ha1 hz hz']
    unfold upperMark
    field_simp [hda.ne',hdc.ne'] <;> ring
  unfold value
  rw [hq,warp_lower (upperMark_bounds a b hab p).1 (upperMark_bounds a b hab p).2
    (mul_nonneg (upperMark_bounds a b hab p).1.le ht)
    (by simpa using mul_le_mul_of_nonneg_left ht' (upperMark_bounds a b hab p).1.le)]
  field_simp [hdc.ne',(upperMark_bounds a b hab p).1.ne'] <;> ring

include hab hc hcd hd in
theorem value_lower (p : Plane) : value a b c d p (a p)=c := by
  simpa using value_affine a b c d hab hc hcd hd p 0 (by norm_num) (by norm_num)

include hab hc hcd hd in
theorem value_upper (p : Plane) : value a b c d p (b p)=d := by
  have h := value_affine a b c d hab hc hcd hd p 1 (by norm_num) (by norm_num)
  simp only [mul_one] at h
  rw [show a p+(b p-a p)=b p by ring,show c+(d-c)=d by ring] at h
  exact h

include hab hc hcd hd in
theorem value_off (p : Plane) (z : ℝ) (hz : z≤0 ∨ 1≤z) : value a b c d p z=z := by
  obtain ⟨h0,h1,h2⟩ := hab p
  have ha1 : a p<1 := by linarith
  have hdc : 0<1-c := by linarith
  have hu := upperMark_bounds a b hab p
  unfold value
  rcases hz with h|h
  · rw [warp_below h0 h,warp_below hu.1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le)]
    field_simp [hdc.ne'] <;> ring
  · rw [warp_above ha1 h,warp_above hu.2 ((le_div_iff₀ hdc).mpr (by linarith))]
    field_simp [hdc.ne'] <;> ring

include hcd hd in
theorem value_identity (p : Plane) (z : ℝ) (hae : a p=c) (hbe : b p=d) : value a b c d p z=z := by
  unfold value upperMark
  rw [hae,hbe]
  simp [warp]
  have hdc : 1-c≠0 := by linarith
  field_simp [hdc] <;> ring

include ha hb hab hc hcd hd in
theorem value_strict (p : Plane) : StrictMono (value a b c d p) := by
  let H := homeo a b c d ha hb hab hc hcd hd
  have hcont : Continuous (value a b c d p) := H.continuous.snd.comp (continuous_const.prodMk continuous_id)
  have hinj : Function.Injective (value a b c d p) := by
    intro x y he
    exact congrArg Prod.snd (H.injective (Prod.ext (rfl : p=p) he : H (p,x)=H (p,y)))
  rcases hcont.strictMono_of_inj hinj with h|h
  · exact h
  · have hh := h (show (0:ℝ)<1 by norm_num)
    rw [value_off a b c d hab hc hcd hd p 0 (Or.inl le_rfl),value_off a b c d hab hc hcd hd p 1 (Or.inr le_rfl)] at hh
    norm_num at hh

#print axioms upperMark_bounds
#print axioms homeo_value
#print axioms value_affine
#print axioms value_lower
#print axioms value_upper
#print axioms value_off
#print axioms value_identity
#print axioms value_strict
end KnotGeometry.TwoPointSlab
