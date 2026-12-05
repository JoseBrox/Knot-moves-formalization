import KnotGeometry.FramingWinding
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
The actual stereographic compactification coordinates in C², and an
explicit solid-torus chart on the complement of a round unknot tube.
The meridional angle is the normalized second complex coordinate.
These constructions do not depend on a desired surgery equivalence.
-/
noncomputable section
namespace KnotGeometry.StereographicExterior
open Set

abbrev Space := ℂ × ℝ
abbrev Punctured := {p : Sphere3 // p.val ≠ ((0,1) : ℂ × ℂ)}

def q (p : Space) : ℝ := p.1.re^2+p.1.im^2+p.2^2
def denominator (p : Space) : ℝ := q p+1

theorem q_norm (p : Space) : q p = ‖p.1‖^2+p.2^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold q
  ring

theorem denominator_pos (p : Space) : 0 < denominator p := by
  unfold denominator q
  positivity

theorem sumSq_coordinates (p : ℂ × ℂ) :
    sumSq p = p.1.re^2+p.1.im^2+p.2.re^2+p.2.im^2 := by
  rw [sumSq,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  ring

theorem sphere_equation (p : Sphere3) :
    p.val.1.re^2+p.val.1.im^2+p.val.2.re^2+p.val.2.im^2 = 1 := by
  rw [← sumSq_coordinates]
  exact p.property

def raw (p : Space) : ℂ × ℂ :=
  ((2/denominator p) • p.1, ⟨(q p-1)/denominator p,2*p.2/denominator p⟩)

theorem raw_sphere (p : Space) : sumSq (raw p) = 1 := by
  rw [sumSq_coordinates]
  simp only [raw,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp [(denominator_pos p).ne']
  unfold denominator q
  ring

theorem raw_sub_re (p : Space) : 1-(raw p).2.re = 2/denominator p := by
  change 1-(q p-1)/denominator p = _
  field_simp [(denominator_pos p).ne']
  unfold denominator
  ring

def stereoPoint (p : Space) : Punctured :=
  ⟨⟨raw p,raw_sphere p⟩,by
    intro he
    change raw p = ((0,1) : ℂ × ℂ) at he
    have hh := raw_sub_re p
    rw [he] at hh
    have hp : 0 < 2/denominator p := div_pos (by norm_num) (denominator_pos p)
    norm_num at hh
    linarith⟩

theorem sub_re_pos (p : Punctured) : 0 < 1-p.val.val.2.re := by
  have he := sphere_equation p.val
  have h₁ : 0 ≤ p.val.val.1.re^2 := sq_nonneg _
  have h₂ : 0 ≤ p.val.val.1.im^2 := sq_nonneg _
  have h₃ : 0 ≤ p.val.val.2.im^2 := sq_nonneg _
  have hle : p.val.val.2.re ≤ 1 := by
    by_contra hn
    push_neg at hn
    have hh := mul_pos (sub_pos.mpr hn)
      (show 0 < p.val.val.2.re+1 by linarith)
    nlinarith
  by_contra hn
  have h : p.val.val.2.re=1 := by linarith
  rw [h] at he
  have ha : p.val.val.1.re=0 := by nlinarith
  have hb : p.val.val.1.im=0 := by nlinarith
  have hc : p.val.val.2.im=0 := by nlinarith
  exact p.property (Prod.ext (Complex.ext ha hb) (Complex.ext h hc))

def back (p : Punctured) : Space :=
  ((1-p.val.val.2.re)⁻¹ • p.val.val.1,
    p.val.val.2.im/(1-p.val.val.2.re))

theorem back_stereo (p : Space) : back (stereoPoint p) = p := by
  change ((1-(raw p).2.re)⁻¹ • (raw p).1,
    (raw p).2.im/(1-(raw p).2.re))=p
  rw [raw_sub_re]
  apply Prod.ext
  · change (2/denominator p)⁻¹ • ((2/denominator p) • p.1)=p.1
    rw [smul_smul,inv_mul_cancel₀ (div_ne_zero (by norm_num) (denominator_pos p).ne'),one_smul]
  · change (2*p.2/denominator p)/(2/denominator p)=p.2
    field_simp [(denominator_pos p).ne']

theorem q_back (p : Punctured) :
    q (back p) = (1+p.val.val.2.re)/(1-p.val.val.2.re) := by
  have he := sphere_equation p.val
  simp only [q,back,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  field_simp [(sub_re_pos p).ne']
  nlinarith

theorem denominator_back (p : Punctured) :
    denominator (back p)=2/(1-p.val.val.2.re) := by
  rw [denominator,q_back]
  field_simp [(sub_re_pos p).ne']
  <;> ring

theorem stereo_back (p : Punctured) : stereoPoint (back p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change raw (back p)=p.val.val
  have hd := (sub_re_pos p).ne'
  have hc : 2/denominator (back p)=1-p.val.val.2.re := by
    rw [denominator_back]
    field_simp [hd]
  apply Prod.ext
  · change (2/denominator (back p)) •
      ((1-p.val.val.2.re)⁻¹ • p.val.val.1)=p.val.val.1
    rw [hc,smul_smul,mul_inv_cancel₀ hd,one_smul]
  · apply Complex.ext
    · change (q (back p)-1)/denominator (back p)=p.val.val.2.re
      rw [q_back,denominator_back]
      field_simp [hd] <;> ring
    · change 2*(p.val.val.2.im/(1-p.val.val.2.re))/denominator (back p)=p.val.val.2.im
      rw [denominator_back]
      field_simp [hd]

theorem denominator_continuous : Continuous denominator := by
  unfold denominator q
  fun_prop

theorem q_continuous : Continuous q := by unfold q; fun_prop

theorem raw_continuous : Continuous raw := by
  have hd := denominator_continuous
  have ha : Continuous (fun p : Space => (2/denominator p:ℝ) • p.1) :=
    (continuous_const.div hd (fun p => (denominator_pos p).ne')).smul continuous_fst
  have hb : Continuous (fun p : Space => (q p-1)/denominator p) :=
    (q_continuous.sub continuous_const).div hd (fun p => (denominator_pos p).ne')
  have hc : Continuous (fun p : Space => 2*p.2/denominator p) :=
    (continuous_const.mul continuous_snd).div hd (fun p => (denominator_pos p).ne')
  have he : (fun p : Space => (⟨(q p-1)/denominator p,2*p.2/denominator p⟩:ℂ)) =
      fun p => (((q p-1)/denominator p:ℝ):ℂ) +
        ((2*p.2/denominator p:ℝ):ℂ)*Complex.I := by
    funext p
    apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hsecond : Continuous (fun p : Space => (⟨(q p-1)/denominator p,2*p.2/denominator p⟩:ℂ)) := by
    rw [he]
    exact (Complex.continuous_ofReal.comp hb).add
      ((Complex.continuous_ofReal.comp hc).mul continuous_const)
  exact ha.prodMk hsecond

theorem stereo_continuous : Continuous stereoPoint :=
  (raw_continuous.subtype_mk _).subtype_mk _

theorem back_continuous : Continuous back := by
  have hc : Continuous (fun p : Punctured => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hd : Continuous (fun p : Punctured => 1-p.val.val.2.re) :=
    continuous_const.sub (Complex.continuous_re.comp hc.snd)
  exact ((hd.inv₀ (fun p => (sub_re_pos p).ne')).smul hc.fst).prodMk
    ((Complex.continuous_im.comp hc.snd).div hd (fun p => (sub_re_pos p).ne'))

/-- The actual homeomorphism with the complement of the point at infinity. -/
def stereo : Space ≃ₜ Punctured where
  toFun := stereoPoint
  invFun := back
  left_inv := back_stereo
  right_inv := stereo_back
  continuous_toFun := stereo_continuous
  continuous_invFun := back_continuous

def sphereEmbed (p : Space) : Sphere3 := (stereo p).val

theorem sphereEmbed_continuous : Continuous sphereEmbed :=
  continuous_subtype_val.comp stereo.continuous

theorem sphereEmbed_injective : Function.Injective sphereEmbed :=
  Subtype.val_injective.comp stereo.injective

/-- The round unit circle in the plane s=0 is exactly the coordinate
    red unknot, with no other points in its inverse image. -/
theorem coordinate_core (p : Space) :
    (sphereEmbed p).val.2 = 0 ↔ ‖p.1‖=1 ∧ p.2=0 := by
  constructor
  · intro h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    change (q p-1)/denominator p=0 at h₁
    change 2*p.2/denominator p=0 at h₂
    field_simp [(denominator_pos p).ne'] at h₁ h₂
    have hs : p.2=0 := by linarith
    have hq := q_norm p
    rw [hs] at hq
    have hr : ‖p.1‖=1 := by nlinarith [norm_nonneg p.1]
    exact ⟨hr,hs⟩
  · rintro ⟨hr,hs⟩
    have hq : q p=1 := by rw [q_norm,hr,hs]; norm_num
    apply Complex.ext
    · change (q p-1)/denominator p=0
      simp [hq]
    · change 2*p.2/denominator p=0
      simp [hs]

theorem coordinate_core_image :
    sphereEmbed '' {p : Space | ‖p.1‖=1 ∧ p.2=0} =
      {p : Sphere3 | p.val.2=0} := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (coordinate_core x).mpr hx
  · intro hp
    have hn : p.val ≠ ((0,1) : ℂ × ℂ) := by
      intro he
      have hh := congrArg Prod.snd he
      change p.val.2 = 1 at hh
      rw [hp] at hh
      exact zero_ne_one hh
    let x := stereo.symm ⟨p,hn⟩
    have hx : sphereEmbed x = p := congrArg Subtype.val (stereo.apply_symm_apply ⟨p,hn⟩)
    exact ⟨x,(coordinate_core x).mp (by rwa [hx]),hx⟩

/-! Genuine compact solid-torus exteriors in the sphere. -/
abbrev Cap (r : ℝ) := {p : Sphere3 // ‖p.val.1‖ ≤ r}

theorem sphere_first_lt (p : Sphere3) (h : p.val.2 ≠ 0) : ‖p.val.1‖ < 1 := by
  have h₁ := norm_nonneg p.val.1
  have h₂ := norm_pos_iff.mpr h
  have he := p.property
  unfold sumSq at he
  by_contra hn
  push_neg at hn
  have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ ‖p.val.1‖+1 by positivity)
  nlinarith

theorem cap_second_ne {r : ℝ} (hr : r<1) (p : Cap r) : p.val.val.2 ≠ 0 := by
  intro h
  have he := p.val.property
  unfold sumSq at he
  rw [h,norm_zero] at he
  have hh : ‖p.val.val.1‖ < 1 := p.property.trans_lt hr
  have hn := norm_nonneg p.val.val.1
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+‖p.val.val.1‖ by positivity)]

def normalRadius (r : ℝ) (z : ℂ) : ℝ := Real.sqrt (1-‖r • z‖^2)

theorem scaled_bound (r : ℝ) (hr : 0≤r) (z : Disk) : ‖r • z.val‖ ≤ r := by
  rw [norm_smul,Real.norm_of_nonneg hr]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (diskNorm z) hr

theorem normalRadius_pos {r : ℝ} (hr : 0<r) (hr' : r<1) (z : Disk) :
    0 < normalRadius r z.val := by
  apply Real.sqrt_pos.2
  have h := (scaled_bound r hr.le z).trans_lt hr'
  have hn := norm_nonneg (r • z.val)
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+‖r • z.val‖ by positivity)]

theorem normalRadius_sq {r : ℝ} (hr : 0<r) (hr' : r<1) (z : Disk) :
    normalRadius r z.val^2 = 1-‖r • z.val‖^2 := by
  apply Real.sq_sqrt
  have h := (scaled_bound r hr.le z).trans_lt hr'
  have hn := norm_nonneg (r • z.val)
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+‖r • z.val‖ by positivity)]

def capFrom (r : ℝ) (hr : 0<r) (hr' : r<1) (t : Torus) : Cap r :=
  ⟨⟨(r • t.1.val,normalRadius r t.1.val • t.2.val),by
    have h : ‖normalRadius r t.1.val • t.2.val‖ = normalRadius r t.1.val := by
      rw [norm_smul,Real.norm_of_nonneg (normalRadius_pos hr hr' t.1).le,circleNorm,mul_one]
    change ‖r • t.1.val‖^2+‖normalRadius r t.1.val • t.2.val‖^2=1
    rw [h,normalRadius_sq hr hr']
    ring⟩,scaled_bound r hr.le t.1⟩

def capTo (r : ℝ) (hr : 0<r) (hr' : r<1) (p : Cap r) : Torus :=
  (diskOf (r⁻¹ • p.val.val.1) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
    exact (div_le_one hr).2 p.property),
    SolidTorusExtension.unitFactor p.val.val.2 (cap_second_ne hr' p))

theorem capFrom_to (r : ℝ) (hr : 0<r) (hr' : r<1) (p : Cap r) :
    capFrom r hr hr' (capTo r hr hr' p)=p := by
  have ha : r • (r⁻¹ • p.val.val.1)=p.val.val.1 := by
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hb : normalRadius r (r⁻¹ • p.val.val.1)=‖p.val.val.2‖ := by
    unfold normalRadius
    rw [ha]
    have he := p.val.property
    unfold sumSq at he
    rw [show 1-‖p.val.val.1‖^2=‖p.val.val.2‖^2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact ha
  · change normalRadius r (r⁻¹ • p.val.val.1) •
      (p.val.val.2/(‖p.val.val.2‖:ℂ))=p.val.val.2
    rw [hb,Complex.real_smul]
    have hn : (‖p.val.val.2‖:ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (cap_second_ne hr' p)
    field_simp [hn]

theorem capTo_from (r : ℝ) (hr : 0<r) (hr' : r<1) (t : Torus) :
    capTo r hr hr' (capFrom r hr hr' t)=t := by
  apply Prod.ext
  · apply Subtype.ext
    change r⁻¹ • (r • t.1.val)=t.1.val
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · apply Subtype.ext
    change (normalRadius r t.1.val • t.2.val)/
      (‖normalRadius r t.1.val • t.2.val‖:ℂ)=t.2.val
    rw [norm_smul,Real.norm_of_nonneg (normalRadius_pos hr hr' t.1).le,
      circleNorm,mul_one,Complex.real_smul]
    have hn : (normalRadius r t.1.val : ℂ) ≠ 0 := by
      exact_mod_cast (normalRadius_pos hr hr' t.1).ne'
    field_simp [hn]

theorem capFrom_continuous (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Continuous (capFrom r hr hr') := by
  have ha : Continuous (fun t : Torus => r • t.1.val) :=
    continuous_const.smul (continuous_subtype_val.comp continuous_fst)
  have hb : Continuous (fun t : Torus => normalRadius r t.1.val) :=
    Real.continuous_sqrt.comp (continuous_const.sub (ha.norm.pow 2))
  exact ((ha.prodMk (hb.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _

theorem capTo_continuous (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Continuous (capTo r hr hr') := by
  have hp : Continuous (fun p : Cap r => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_const.smul hp.fst).subtype_mk _).prodMk
    (SolidTorusExtension.continuous_unitFactor _ hp.snd (cap_second_ne hr'))

/-- The actual exterior of the round coordinate-unknot tube is a
    solid torus, with independently specified radial coordinate. -/
def exteriorHomeo (r : ℝ) (hr : 0<r) (hr' : r<1) : Cap r ≃ₜ Torus where
  toFun := capTo r hr hr'
  invFun := capFrom r hr hr'
  left_inv := capFrom_to r hr hr'
  right_inv := capTo_from r hr hr'
  continuous_toFun := capTo_continuous r hr hr'
  continuous_invFun := capFrom_continuous r hr hr'

theorem exterior_angle (r : ℝ) (hr : 0<r) (hr' : r<1) (p : Cap r) :
    ((exteriorHomeo r hr hr' p).2 : ℂ) = p.val.val.2/(‖p.val.val.2‖:ℂ) := rfl

/-- Every compact link avoiding the coordinate unknot has positive room
    for a red tubular neighborhood; choose a common exterior cap. -/
theorem compact_in_cap (K : Set Sphere3) (hK : IsCompact K)
    (h : ∀ p ∈ K, p.val.2 ≠ 0) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ p ∈ K, ‖p.val.1‖ ≤ r := by
  by_cases hn : K.Nonempty
  · have hc : Continuous (fun p : Sphere3 => ‖p.val.1‖) :=
      (continuous_fst.comp continuous_subtype_val).norm
    obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hn hc.continuousOn
    have hh := sphere_first_lt p (h p hp)
    let r := (1+‖p.val.1‖)/2
    refine ⟨r,by unfold r; positivity,by unfold r; linarith,?_⟩
    intro x hx
    have hx' : ‖x.val.1‖ ≤ ‖p.val.1‖ := hm hx
    unfold r
    linarith
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    intro p hp
    exact (hn ⟨p,hp⟩).elim

#print axioms stereo
#print axioms sphereEmbed_continuous
#print axioms sphereEmbed_injective
#print axioms coordinate_core
#print axioms coordinate_core_image
#print axioms sphere_first_lt
#print axioms capFrom_to
#print axioms capTo_from
#print axioms exteriorHomeo
#print axioms exterior_angle
#print axioms compact_in_cap
end KnotGeometry.StereographicExterior
