import KnotGeometry.MeridianCompressionCylinder

noncomputable section
namespace KnotGeometry.MeridianCompressionAmbient
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open MeridianDiskCompression DiskPointTransport MeridianCompressionCylinder
open scoped Topology
set_option maxHeartbeats 180000
def placed (F : ℂ ≃ₜ ℂ) (e : ℝ) (p : K) : Sphere3 :=
  sphereEmbed (F.symm ((1+e) • p.1.val),e*(2*p.2.val-1))

theorem placed_joint (F : ℂ ≃ₜ ℂ) : Continuous (fun p : ℝ × K => placed F p.1 p.2) := by
  unfold placed
  apply sphereEmbed_continuous.comp
  exact (F.symm.continuous.comp (by fun_prop)).prodMk (by fun_prop)

theorem placed_injective (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) : Function.Injective (placed F e) := by
  intro p q h
  have heq := sphereEmbed_injective h
  apply Prod.ext
  · apply Subtype.ext
    exact smul_right_injective ℂ (show 1+e ≠ 0 by linarith) (F.symm.injective (congrArg Prod.fst heq))
  · apply Subtype.ext
    have hh := congrArg Prod.snd heq
    change e*(2*p.2.val-1)=e*(2*q.2.val-1) at hh
    nlinarith

def coordinates (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) : Space ≃ₜ Space where
  toFun p := (F.symm ((1+e) • p.1),e*(2*p.2-1))
  invFun p := ((1+e)⁻¹ • F p.1,(p.2/e+1)/2)
  left_inv := by
    intro p
    apply Prod.ext
    · change (1+e)⁻¹ • F (F.symm ((1+e) • p.1))=p.1
      rw [F.apply_symm_apply,← smul_assoc]
      change ((1+e)⁻¹*(1+e)) • p.1=p.1
      rw [inv_mul_cancel₀ (by linarith : 1+e≠0),one_smul]
    · change (e*(2*p.2-1)/e+1)/2=p.2
      field_simp [he.ne'] <;> ring
  right_inv := by
    intro p
    apply Prod.ext
    · change F.symm ((1+e) • ((1+e)⁻¹ • F p.1))=p.1
      rw [← smul_assoc]
      change F.symm (((1+e)*(1+e)⁻¹) • F p.1)=p.1
      rw [mul_inv_cancel₀ (by linarith : 1+e≠0),one_smul,F.symm_apply_apply]
    · change e*(2*((p.2/e+1)/2)-1)=p.2
      field_simp [he.ne'] <;> ring
  continuous_toFun := (F.symm.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  continuous_invFun := (continuous_const.smul (F.continuous.comp continuous_fst)).prodMk (by fun_prop)

theorem sphereEmbed_open : IsOpenMap sphereEmbed := by
  have ho : IsOpen {p : Sphere3 | p.val ≠ ((0,1) : ℂ × ℂ)} :=
    (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl
  exact ho.isOpenMap_subtype_val.comp stereo.isOpenMap

theorem placed_continuous (F : ℂ ≃ₜ ℂ) (e : ℝ) : Continuous (placed F e) := by
  unfold placed
  apply sphereEmbed_continuous.comp
  exact (F.symm.continuous.comp (continuous_const.smul (continuous_subtype_val.comp continuous_fst))).prodMk (by fun_prop)

theorem placed_image_open (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) :
    IsOpen (placed F e '' MeridianCompressionCylinder.inside) := by
  have heq : placed F e '' MeridianCompressionCylinder.inside = sphereEmbed '' (coordinates F e he '' {p : Space | ‖p.1‖<1 ∧ 0<p.2 ∧ p.2<1}) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨(p.1.val,p.2.val),hp,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨(diskOf p.1 hp.1.le,⟨p.2,hp.2.1.le,hp.2.2.le⟩),hp,rfl⟩
  rw [heq]
  exact sphereEmbed_open _ ((coordinates F e he).isOpenMap _ ((isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))))

def chart (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) : RelativeChartMotion.Chart (X := Sphere3) (K := K) :=
  ⟨placed F e,placed_continuous F e,placed_injective F e he,MeridianCompressionCylinder.inside,placed_image_open F e he⟩

theorem unit_preserved (F : ℂ ≃ₜ ℂ) (hF : Supported unitOpen F) (z : Disk) : ‖F.symm z.val‖≤1 := by
  by_contra! h
  have hfix := hF (F.symm z.val) (by simp [unitOpen,Metric.mem_ball,dist_zero_right,not_lt.mpr h.le])
  rw [F.apply_symm_apply] at hfix
  rw [← hfix] at h
  exact not_lt_of_ge (diskNorm z) h

theorem chart_fits (F : ℂ ≃ₜ ℂ) (hF : Supported unitOpen F) {U : Set Sphere3} (hU : IsOpen U)
    (hD : ∀ z : Disk,sphereEmbed (z.val,0)∈U) : ∃ e : ℝ,0<e ∧ ∀ p : K,placed F e p∈U := by
  let B : Set (ℝ × K) := {p | placed F p.1 p.2∉U}
  have hB : IsClosed B := hU.isClosed_compl.preimage (placed_joint F)
  obtain ⟨d,hd,h⟩ := MiterTube.small_parameter B hB (fun p hn => by
    apply hn
    change placed F 0 p∈U
    unfold placed
    simp only [add_zero,one_smul,zero_mul]
    exact hD (diskOf _ (unit_preserved F hF p.1)))
  refine ⟨d/2,by positivity,?_⟩
  intro p
  by_contra hn
  exact h (d/2) (by rw [abs_of_pos (by positivity : 0<d/2)]; linarith) p hn

def compress (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (a : ℝ) (ha : 0<a) (ha' : a≤1) : Sphere3 ≃ₜ Sphere3 :=
  RelativeChartMotion.ambient (chart F e he)
    (cylHomeo a (1/(1+e)) ha ha' (by positivity) (by rw [div_lt_one (by linarith : 0<1+e)]; linarith))
    (cyl_boundary a (1/(1+e)) ha ha' _ _)

theorem compress_fixed (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (a : ℝ) (ha : 0<a) (ha' : a≤1)
    {U : Set Sphere3} (hfit : ∀ p : K,placed F e p∈U) (x : Sphere3) (hx : x∉U) :
    compress F e he a ha ha' x=x := by
  apply RelativeChartMotion.ambient_fixed
  rintro ⟨p,hp,rfl⟩
  exact hx (hfit p)

theorem compress_on (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (a : ℝ) (ha : 0<a) (ha' : a≤1) (p : K) :
    compress F e he a ha ha' (placed F e p) = placed F e (cylHomeo a (1/(1+e)) ha ha' (by positivity) (by rw [div_lt_one (by linarith : 0<1+e)]; linarith) p) :=
  RelativeChartMotion.ambient_on _ _ _ p

theorem compress_axis (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (a : ℝ) (ha : 0<a) (ha' : a≤1) (s : ℝ) :
    compress F e he a ha ha' (sphereEmbed (F.symm 0,s))=sphereEmbed (F.symm 0,s) := by
  by_cases h : sphereEmbed (F.symm 0,s)∈RelativeChartMotion.interiorImage (chart F e he)
  · obtain ⟨p,hp,hx⟩ := h
    change placed F e p=sphereEmbed (F.symm 0,s) at hx
    have hz := F.symm.injective (congrArg Prod.fst (sphereEmbed_injective hx))
    change (1+e) • p.1.val=0 at hz
    have hpz : p.1=zeroDisk := Subtype.ext (by
      change p.1.val=0
      exact (smul_eq_zero.mp hz).resolve_left (by linarith))
    rw [← hx,compress_on,show p=(zeroDisk,p.2) from Prod.ext hpz rfl,cyl_axis]
  · exact RelativeChartMotion.ambient_fixed _ _ _ _ h

theorem compress_disk (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (a : ℝ) (ha : 0<a) (ha' : a≤1) (z : Disk) :
    compress F e he a ha ha' (sphereEmbed (F.symm z.val,0))=sphereEmbed (F.symm (a • z.val),0) := by
  have hpos : 0<1+e := by linarith
  have hn : ‖(1+e)⁻¹ • z.val‖≤1/(1+e) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) (diskNorm z)
  let q : Disk := diskOf ((1+e)⁻¹ • z.val) (hn.trans (by rw [div_le_one hpos]; linarith))
  have hq : placed F e (q,mid)=sphereEmbed (F.symm z.val,0) := by
    unfold placed
    congr 1
    apply Prod.ext
    · change F.symm ((1+e) • ((1+e)⁻¹ • z.val))=F.symm z.val
      rw [← smul_assoc]
      change F.symm (((1+e)*(1+e)⁻¹) • z.val)=F.symm z.val
      rw [mul_inv_cancel₀ hpos.ne',one_smul]
    · change e*(2*(1/2)-1)=0
      ring
  rw [← hq,compress_on]
  unfold placed
  congr 1
  apply Prod.ext
  · rw [cyl_middle _ _ _ _ _ _ _ (show ‖q.val‖≤1/(1+e) from hn)]
    change F.symm ((1+e) • (a • ((1+e)⁻¹ • z.val)))=F.symm (a • z.val)
    have hh : (1+e) • ((1+e)⁻¹ • z.val)=z.val := by
      rw [← smul_assoc]
      change (((1+e)*(1+e)⁻¹) • z.val)=z.val
      rw [mul_inv_cancel₀ hpos.ne',one_smul]
    rw [smul_comm (1+e) a,hh]
  · change e*(2*(1/2)-1)=0
    ring


#print axioms chart
#print axioms chart_fits
#print axioms compress
#print axioms compress_fixed
#print axioms compress_axis
#print axioms compress_disk
end KnotGeometry.MeridianCompressionAmbient
