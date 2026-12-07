import KnotGeometry.BluePeripheralSource

/-! Stereographic coordinates of the entire zero-framed blue tube:
the same polar longitude w appears in every normal section, with a
radius and a height depending only on the normal disk coordinate. -/
noncomputable section
namespace KnotGeometry.BluePolarTube
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open SphericalRedTube CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 1500000

def rad (k : ℝ) (z : Disk) : ℝ := normalRadius k z.val/(1-k*z.val.re)
def ht (k : ℝ) (z : Disk) : ℝ := k*z.val.im/(1-k*z.val.re)

theorem denom_pos (k : ℝ) (hk : 0≤k) (hk' : k<1) (z : Disk) : 0<1-k*z.val.re := by
  have hz := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans (diskNorm z))).2
  have hh := mul_le_mul_of_nonneg_left hz hk
  linarith

theorem rad_pos (k : ℝ) (hk : 0<k) (hk' : k<1) (z : Disk) : 0<rad k z :=
  div_pos (normalRadius_pos hk hk' z) (denom_pos k hk.le hk' z)

theorem rad_zero (z : Disk) : rad 0 z=1 := by
  simp [rad,normalRadius]

theorem ht_zero (z : Disk) : ht 0 z=0 := by simp [ht]

theorem polar_value (R : Radii) (s : ℝ) (hs : 0<s) (hs' : s<1) (z : Disk) (w : Circle) :
    tubeMap R (coreMap s hs hs' (z,w))=sphereEmbed (rad (R.s*s) z • w.val,ht (R.s*s) z) := by
  have hk : 0<R.s*s := mul_pos R.s_pos hs
  have hk' : R.s*s<1 := (mul_lt_mul_of_pos_left hs' R.s_pos).trans_le (by simpa using R.s_lt.le)
  have he : (tubeMap R (coreMap s hs hs' (z,w))).val =
      (normalRadius (R.s*s) z.val • w.val,(R.s*s) • z.val) := by
    rw [tube_coordinates]
    change (normalRadius R.s (s • z.val) • w.val,R.s • (s • z.val))=_
    rw [normalRadius,smul_smul]
    rfl
  let p : Punctured := ⟨tubeMap R (coreMap s hs hs' (z,w)),by
    intro h
    have hh := congrArg (fun q : ℂ × ℂ => q.2.re) h
    change (tubeMap R (coreMap s hs hs' (z,w))).val.2.re=1 at hh
    rw [he,Complex.smul_re] at hh
    change (R.s*s)*z.val.re=1 at hh
    linarith [denom_pos (R.s*s) hk.le hk' z]⟩
  have hb : back p=(rad (R.s*s) z • w.val,ht (R.s*s) z) := by
    unfold back
    change ((1-(tubeMap R (coreMap s hs hs' (z,w))).val.2.re)⁻¹ • (tubeMap R (coreMap s hs hs' (z,w))).val.1,
      (tubeMap R (coreMap s hs hs' (z,w))).val.2.im/(1-(tubeMap R (coreMap s hs hs' (z,w))).val.2.re))=_
    rw [he,Complex.smul_re,Complex.smul_im]
    apply Prod.ext
    · change (1-(R.s*s)*z.val.re)⁻¹ • (normalRadius (R.s*s) z.val • w.val)=_
      rw [smul_smul,rad,div_eq_mul_inv,mul_comm]
    · rfl
  rw [← hb]
  exact (congrArg Subtype.val (stereo_back p)).symm

/-- The polar profile extends continuously at zero radius; this is
used for one common radial restriction of the entire tube. -/
theorem profile_continuousAt (z : Disk) :
    ContinuousAt (fun p : ℝ × Disk => (rad p.1 p.2,ht p.1 p.2)) (0,z) := by
  apply ContinuousAt.prodMk
  · unfold rad normalRadius
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  · unfold ht
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num

/-- A common restriction works for all normal disk points, not just
at finitely many samples. The clamped denominator equals the actual
one for all sufficiently small parameters. -/
theorem profile_uniform (U : Set (ℝ × ℝ)) (hU : IsOpen U) (h0 : (1,0)∈U) :
    ∃ ε : ℝ, 0<ε ∧ ∀ k : ℝ, 0≤k → k<ε → ∀ z : Disk,(rad k z,ht k z)∈U := by
  let f : ℝ × Disk → ℝ × ℝ := fun p =>
    (normalRadius p.1 p.2.val/max (1/2) (1-p.1*p.2.val.re),p.1*p.2.val.im/max (1/2) (1-p.1*p.2.val.re))
  have hf : Continuous f := by
    unfold f
    have hc : Continuous (fun p : ℝ × Disk => max (1/2) (1-p.1*p.2.val.re)) := by fun_prop
    have hn (p : ℝ × Disk) : max (1/2) (1-p.1*p.2.val.re) ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _))
    apply Continuous.prodMk
    · apply Continuous.div (by unfold normalRadius; fun_prop) hc hn
    · exact (by fun_prop : Continuous (fun p : ℝ × Disk => p.1*p.2.val.im)).div hc hn
  let B : Set (ℝ × Disk) := {p | f p∉U}
  have hB : IsClosed B := hU.isClosed_compl.preimage hf
  obtain ⟨δ,hδ,hh⟩ := MiterTube.small_parameter B hB (fun z hz => by
    apply hz
    change f (0,z)∈U
    have he : f (0,z)=(1,0) := by
      unfold f normalRadius
      norm_num
    rwa [he])
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_⟩
  intro k hk hk' z
  have h1 : k<δ := hk'.trans_le (min_le_left _ _)
  have h2 : k<1/2 := hk'.trans_le (min_le_right _ _)
  have hz : z.val.re≤1 := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans (diskNorm z))).2
  have hd : (1/2:ℝ)≤1-k*z.val.re := by linarith [mul_le_mul_of_nonneg_left hz hk]
  have he : f (k,z)=(rad k z,ht k z) := by
    dsimp [f,rad,ht]
    rw [max_eq_right hd]
  rw [← he]
  exact not_not.mp (hh k (by rwa [abs_of_nonneg hk]) z)

#print axioms profile_uniform
#print axioms denom_pos
#print axioms rad_pos
#print axioms polar_value
#print axioms profile_continuousAt
end KnotGeometry.BluePolarTube
