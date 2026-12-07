import KnotGeometry.ProtectedMeridianCompression

/-! Ambient extension of the two-scale compression. Its moving set is
contained in a specified compact annular cylinder which excludes a
neighborhood of the central axis. -/
noncomputable section
namespace KnotGeometry.ProtectedCompressionAmbient
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open MeridianCompressionCylinder MeridianCompressionAmbient ProtectedMeridianCompression
open scoped Topology
set_option maxHeartbeats 1000000

variable (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e)

def baseRadius : ℝ := 1/(1+e)
include he in
theorem base_pos : 0<baseRadius e := by unfold baseRadius; positivity
include he in
theorem base_lt : baseRadius e<1 := by unfold baseRadius; rw [div_lt_one (by linarith : 0<1+e)]; linarith

variable (a c : ℝ) (ha : 0<a) (ha' : a≤1) (hc : 0<c) (hc' : c<baseRadius e)

def annulus : Set Sphere3 := placed F e '' {p : K | c≤‖p.1.val‖}

theorem annulus_closed : IsClosed (annulus F e c) :=
  ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).norm)).isCompact.image (placed_continuous F e)).isClosed

def H : Sphere3 ≃ₜ Sphere3 :=
  RelativeChartMotion.ambient (chart F e he)
    (motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc')
    (motion_boundary a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc')

theorem H_on (p : K) : H F e he a c ha ha' hc hc' (placed F e p)=
    placed F e (motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc' p) :=
  RelativeChartMotion.ambient_on _ _ _ p

theorem H_fixed (x : Sphere3) (hx : x∉annulus F e c) : H F e he a c ha ha' hc hc' x=x := by
  by_cases h : x∈RelativeChartMotion.interiorImage (chart F e he)
  · obtain ⟨p,hp,rfl⟩ := h
    have hl : ‖p.1.val‖≤c := le_of_lt (lt_of_not_ge (fun hh => hx ⟨p,hh,rfl⟩))
    change H F e he a c ha ha' hc hc' (placed F e p)=placed F e p
    rw [H_on,motion_inner _ _ _ _ _ _ _ _ _ _ hl]
  · exact RelativeChartMotion.ambient_fixed _ _ _ _ h

include he hc in
theorem axis_off (s : ℝ) : sphereEmbed (F.symm 0,s)∉annulus F e c := by
  rintro ⟨p,hp,h⟩
  have hz := F.symm.injective (congrArg Prod.fst (sphereEmbed_injective h))
  change (1+e) • p.1.val=0 at hz
  have hpz : p.1.val=0 := (smul_eq_zero.mp hz).resolve_left (by linarith)
  change c≤‖p.1.val‖ at hp
  rw [hpz,norm_zero] at hp
  linarith

/-- The entire compressed disk remains in the middle plane, and its
recentered radial coordinate is at most a+(1+e)c. -/
theorem H_disk_bound (z : Disk) :
    ∃ z' : ℂ, ‖z'‖≤a+(1+e)*c ∧
      H F e he a c ha ha' hc hc' (sphereEmbed (F.symm z.val,0))=sphereEmbed (F.symm z',0) := by
  have hpos : 0<1+e := by linarith
  have hn : ‖(1+e)⁻¹ • z.val‖≤baseRadius e := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),baseRadius,one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) (diskNorm z)
  let q : Disk := diskOf ((1+e)⁻¹ • z.val) (hn.trans (base_lt e he).le)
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
  let p := motion a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc' (q,mid)
  refine ⟨(1+e) • p.1.val,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hpos.le]
    have hb := motion_middle_bound a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc' q hn
    have hh := mul_le_mul_of_nonneg_left hb hpos.le
    change (1+e)*‖p.1.val‖≤(1+e)*(a*baseRadius e+c) at hh
    have heq : (1+e)*(a*baseRadius e+c)=a+(1+e)*c := by
      unfold baseRadius
      field_simp [hpos.ne'] <;> ring
    rwa [heq] at hh
  · rw [← hq,H_on]
    change placed F e p=sphereEmbed (F.symm ((1+e) • p.1.val),0)
    have ht : p.2=mid := motion_height a (baseRadius e) c ha ha' (base_pos e he) (base_lt e he) hc hc' _
    unfold placed
    rw [ht]
    congr 1
    apply Prod.ext
    · rfl
    · change e*(2*(1/2)-1)=0
      ring

#print axioms annulus_closed
#print axioms H
#print axioms H_fixed
#print axioms axis_off
#print axioms H_disk_bound
end KnotGeometry.ProtectedCompressionAmbient
