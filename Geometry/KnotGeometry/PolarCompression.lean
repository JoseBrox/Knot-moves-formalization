import KnotGeometry.ProtectedCompressionAmbient
import KnotGeometry.PlateauPointTransport

/-! The two-scale compression has an exact polar profile, not just
an upper bound on the new disk radius. A plateau recentering map
ensures that it is circular in every normal section near the old
blue core. -/
noncomputable section
namespace KnotGeometry.PolarCompression
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open MeridianDiskCompression MeridianCompressionCylinder MeridianCompressionAmbient
open ProtectedMeridianCompression ProtectedCompressionAmbient PlateauPointTransport
open scoped Topology
set_option maxHeartbeats 1500000

def turnDisk (w : Circle) (z : Disk) : Disk := diskOf (w.val*z.val) (by rw [norm_mul,circleNorm,one_mul]; exact diskNorm z)

theorem turn_norm (w : Circle) (z : Disk) : ‖(turnDisk w z).val‖=‖z.val‖ := by
  change ‖w.val*z.val‖=_
  rw [norm_mul,circleNorm,one_mul]

def turn (w : Circle) (p : K) : K := (turnDisk w p.1,p.2)

theorem cyl_turn (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (w : Circle) (p : K) :
    cylHomeo a b ha ha' hb hb' (turn w p)=turn w (cylHomeo a b ha ha' hb hb' p) := by
  apply Prod.ext
  · apply Subtype.ext
    change factor (amount a p.2) b ‖(turnDisk w p.1).val‖ • (w.val*p.1.val)=w.val*(factor (amount a p.2) b ‖p.1.val‖ • p.1.val)
    rw [turn_norm,Complex.real_smul,Complex.real_smul]
    ring
  · rfl

variable (a b c : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (hc : 0<c) (hc' : c<b)

theorem motion_turn (w : Circle) (p : K) :
    motion a b c ha ha' hb hb' hc hc' (turn w p)=turn w (motion a b c ha ha' hb hb' hc hc' p) := by
  apply (cylHomeo a c ha ha' hc (hc'.trans hb')).injective
  rw [cyl_turn]
  change cylHomeo a c ha ha' hc (hc'.trans hb') ((cylHomeo a c ha ha' hc (hc'.trans hb')).symm (cylHomeo a b ha ha' hb hb' (turn w p)))=
    turn w (cylHomeo a c ha ha' hc (hc'.trans hb') ((cylHomeo a c ha ha' hc (hc'.trans hb')).symm (cylHomeo a b ha ha' hb hb' p)))
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,cyl_turn]

/-- For a positive real point in a disk fibre, the output lies on the
same positive ray. This also excludes the zero-radius degeneracy. -/
theorem motion_positive_ray (p : K) (r : ℝ) (hr : 0<r) (hp : p.1.val=(r:ℂ)) :
    ∃ R : ℝ,0<R ∧ (motion a b c ha ha' hb hb' hc hc' p).1.val=(R:ℂ) := by
  let q := motion a b c ha ha' hb hb' hc hc' p
  have h : cylHomeo a c ha ha' hc (hc'.trans hb') q=cylHomeo a b ha ha' hb hb' p := by
    change cylHomeo a c ha ha' hc (hc'.trans hb') ((cylHomeo a c ha ha' hc (hc'.trans hb')).symm (cylHomeo a b ha ha' hb hb' p))=_
    rw [Homeomorph.apply_symm_apply]
  have he := congrArg (fun x : K => x.1.val) h
  let f := factor (amount a q.2) c ‖q.1.val‖
  let g := factor (amount a p.2) b ‖p.1.val‖
  have hf : 0<f := factor_pos _ _ _ (amount_bounds a ha ha' q.2).1 (amount_bounds a ha ha' q.2).2 hc (hc'.trans hb')
  have hg : 0<g := factor_pos _ _ _ (amount_bounds a ha ha' p.2).1 (amount_bounds a ha ha' p.2).2 hb hb'
  change f • q.1.val=g • p.1.val at he
  rw [hp] at he
  refine ⟨f⁻¹*g*r,by positivity,?_⟩
  change q.1.val=((f⁻¹*g*r:ℝ):ℂ)
  have hh := congrArg (fun z : ℂ => f⁻¹ • z) he
  change f⁻¹ • (f • q.1.val)=f⁻¹ • (g • (r:ℂ)) at hh
  rw [smul_smul,inv_mul_cancel₀ hf.ne',one_smul,smul_smul] at hh
  rw [hh]
  push_cast
  rw [Complex.real_smul]
  push_cast
  ring

variable (e : ℝ) (he : 0<e)

def sample (r h : ℝ) : K :=
  (diskOf ((max 0 (min 1 (r/(1+e))):ℝ):ℂ) (by
    rw [Complex.norm_real,Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)),
   ⟨max 0 (min 1 ((h/e+1)/2)),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)

theorem sample_continuous : Continuous (fun p : ℝ × ℝ => sample e p.1 p.2) := by
  unfold sample
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact Complex.continuous_ofReal.comp (by fun_prop)
  · apply Continuous.subtype_mk
    fun_prop

include he in
theorem sample_value (r h : ℝ) (hr : 0≤r) (hr' : r≤1+e) (hh : -e≤h) (hh' : h≤e) :
    (sample e r h).1.val=((r/(1+e):ℝ):ℂ) ∧ (sample e r h).2.val=(h/e+1)/2 := by
  have hp : 0<1+e := by linarith
  have h₁ : 0≤r/(1+e) := div_nonneg hr hp.le
  have h₂ : r/(1+e)≤1 := (div_le_one hp).mpr hr'
  have h₃ : 0≤(h/e+1)/2 := by have := (le_div_iff₀ he).2 (show -1*e≤h by linarith); linarith
  have h₄ : (h/e+1)/2≤1 := by linarith [(div_le_one he).2 hh']
  simp [sample,diskOf,min_eq_right h₂,max_eq_right h₁,min_eq_right h₄,max_eq_right h₃]

variable (hc0 : c<baseRadius e)

def profile (r h : ℝ) : ℝ :=
  (1+e)*‖(motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0 (sample e r h)).1.val‖

theorem profile_continuous : Continuous (fun p : ℝ × ℝ => profile a c ha ha' hc e he hc0 p.1 p.2) := by
  unfold profile
  exact continuous_const.mul ((continuous_subtype_val.comp continuous_fst).norm.comp
    ((motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0).continuous.comp (sample_continuous e)))

theorem profile_center_bound : profile a c ha ha' hc e he hc0 1 0≤a+(1+e)*c := by
  have hpos : 0<1+e := by linarith
  obtain ⟨h1,h2⟩ := sample_value e he 1 0 (by norm_num) (by linarith) (by linarith) he.le
  let q := sample e 1 0
  have ht : q.2=mid := by apply Subtype.ext; change (sample e 1 0).2.val=1/2; rw [h2]; ring
  have hz : ‖q.1.val‖≤baseRadius e := by change ‖(sample e 1 0).1.val‖≤_; rw [h1,Complex.norm_real,Real.norm_of_nonneg (by positivity)]; rfl
  have hb := motion_middle_bound a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0 q.1 hz
  rw [← ht,show (q.1,q.2)=q from Prod.eta _] at hb
  have h := mul_le_mul_of_nonneg_left hb hpos.le
  change profile a c ha ha' hc e he hc0 1 0≤(1+e)*(a*baseRadius e+c) at h
  have heq : (1+e)*(a*baseRadius e+c)=a+(1+e)*c := by unfold baseRadius; field_simp [hpos.ne'] <;> ring
  rwa [heq] at h

/-- Every input polar ray near the old boundary has the same output
polar profile around the translated centre, independently of w. -/
theorem H_polar (F : ℂ ≃ₜ ℂ) (p : ℂ) (α β : ℝ)
    (hout : ∀ z,β≤‖z‖ → F.symm z=z)
    (hin : ∀ z,‖z‖≤α → F.symm z=z+p)
    (r h : ℝ) (hr : 0<r) (hr' : r≤1+e) (hrβ : β≤r) (hh : -e≤h) (hh' : h≤e)
    (hsmall : profile a c ha ha' hc e he hc0 r h≤α) (w : Circle) :
    ProtectedCompressionAmbient.H F e he a c ha ha' hc hc0 (sphereEmbed (r • w.val,h))=
      sphereEmbed (profile a c ha ha' hc e he hc0 r h • w.val+p,h) := by
  let q := sample e r h
  let M := motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0
  have hpos : 0<1+e := by linarith
  obtain ⟨hq,ht⟩ := sample_value e he r h hr.le hr' hh hh'
  have hp : placed F e (turn w q)=sphereEmbed (r • w.val,h) := by
    unfold placed
    congr 1
    apply Prod.ext
    · change F.symm ((1+e) • (w.val*(sample e r h).1.val))=r • w.val
      rw [hq]
      have heq : (1+e) • (w.val*((r/(1+e):ℝ):ℂ))=r • w.val := by
        rw [mul_comm w.val,← Complex.real_smul,smul_smul]
        have hh : (1+e)*(r/(1+e))=r := by field_simp [hpos.ne']
        rw [hh]
      rw [heq,hout _ (by rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]; exact hrβ)]
    · change e*(2*(sample e r h).2.val-1)=h
      rw [ht]
      field_simp [he.ne'] <;> ring
  have hray : ∃ R : ℝ,0<R ∧ (M q).1.val=(R:ℂ) :=
    motion_positive_ray a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0 q (r/(1+e)) (div_pos hr hpos) hq
  obtain ⟨R,hR,hRv⟩ := hray
  have hprof : profile a c ha ha' hc e he hc0 r h=(1+e)*R := by
    change (1+e)*‖(M q).1.val‖=_
    rw [hRv,Complex.norm_real,Real.norm_of_nonneg hR.le]
  rw [← hp,H_on,motion_turn]
  change placed F e (turn w (M q))=_
  unfold placed
  congr 1
  apply Prod.ext
  · change F.symm ((1+e) • (w.val*(M q).1.val))=profile a c ha ha' hc e he hc0 r h • w.val+p
    rw [hRv,hprof]
    have heq : (1+e) • (w.val*(R:ℂ))=((1+e)*R) • w.val := by rw [Complex.real_smul,Complex.real_smul]; push_cast; ring
    rw [heq,hin _ (by rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hpos.le hR.le),circleNorm,mul_one]; rwa [hprof] at hsmall)]
  · change e*(2*(M q).2.val-1)=h
    rw [show (M q).2=q.2 from motion_height a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0 q]
    change e*(2*(sample e r h).2.val-1)=h
    rw [ht]
    field_simp [he.ne'] <;> ring

theorem profile_pos (r h : ℝ) (hr : 0<r) (hr' : r≤1+e) (hh : -e≤h) (hh' : h≤e) :
    0<profile a c ha ha' hc e he hc0 r h := by
  have hpos : 0<1+e := by linarith
  obtain ⟨hq,_⟩ := sample_value e he r h hr.le hr' hh hh'
  obtain ⟨R,hR,hRv⟩ := motion_positive_ray a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc0 (sample e r h) (r/(1+e)) (div_pos hr hpos) hq
  unfold profile
  rw [hRv,Complex.norm_real,Real.norm_of_nonneg hR.le]
  positivity

#print axioms profile_pos
#print axioms motion_turn
#print axioms motion_positive_ray
#print axioms profile_continuous
#print axioms profile_center_bound
#print axioms H_polar
end KnotGeometry.PolarCompression
