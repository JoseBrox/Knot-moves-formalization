import KnotGeometry.SlabMoves
import KnotGeometry.DetourArc
import KnotGeometry.RelativeChartMotion

/-! A supported ambient detour across a rectangular disk in three-space.
Use rays from (2,1/2) in the disk plane. The near intersection with the
rectangle is its right edge; the far intersection is its other three
edges. The radial warp is supported away from the ray center, so the
ambient chart is a global homeomorphism. The motion fixes both endpoints
and the entire outside of an explicit larger box. To apply this to the
actual blue slide, the source-specific three-dimensional detour chart
and the retained tube transport must still be constructed. -/
noncomputable section
namespace KnotGeometry.AmbientDetour
open Set PolygonCycle
open scoped Topology
open SlabMoves (Plane Space)
open scoped NNReal
set_option maxHeartbeats 6000000

/-- Coordinates (slope, transverse height, normalized ray distance).
The positive denominator is capped near the ray center. -/
def denom (d : ℝ) : ℝ := max (1/2) d
theorem denom_pos (d : ℝ) : 0<denom d :=
  (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
theorem denom_continuous : Continuous denom := by unfold denom; fun_prop

def chart : Space ≃ₜ Space where
  toFun p := (((p.1.2-1/2)/denom (2-p.1.1),p.2),(2-p.1.1-1/2)/(5/2))
  invFun q :=
    ((2-(1/2+(5/2)*q.2),1/2+q.1.1*denom (1/2+(5/2)*q.2)),q.1.2)
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    have h : 1/2+(5/2)*((2-x-1/2)/(5/2))=2-x := by ring
    simp only [h]
    apply Prod.ext
    · apply Prod.ext
      · ring
      · field_simp [(denom_pos (2-x)).ne'] <;> ring
    · rfl
  right_inv := by
    rintro ⟨⟨s,z⟩,d⟩
    have h : 2-(2-(1/2+(5/2)*d))=1/2+(5/2)*d := by ring
    simp only [h]
    apply Prod.ext
    · apply Prod.ext
      · have hd : denom (1/2+(5/2)*d)≠0 := (denom_pos _).ne'
        change (1/2+s*denom (1/2+(5/2)*d)-1/2)/denom (1/2+(5/2)*d)=s
        rw [show (1/2+s*denom (1/2+(5/2)*d)-1/2)=s*denom (1/2+(5/2)*d) by ring]
        exact mul_div_cancel_right₀ _ hd
      · rfl
    · ring
  continuous_toFun := by
    have h : Continuous (fun p : Space => denom (2-p.1.1)) :=
      denom_continuous.comp (continuous_const.sub continuous_fst.fst)
    exact (((continuous_fst.snd.sub continuous_const).div h
      (fun p => (denom_pos _).ne')).prodMk continuous_snd).prodMk
        (((continuous_const.sub continuous_fst.fst).sub continuous_const).div_const _)
  continuous_invFun := by
    have h : Continuous (fun p : Space => (1/2:ℝ)+(5/2)*p.2) := by fun_prop
    exact ((continuous_const.sub h).prodMk
      (continuous_const.add (continuous_fst.fst.mul (denom_continuous.comp h)))).prodMk
        continuous_fst.snd

/-- The far distance along each ray in the angular interval. -/
def divisor (s : ℝ) : ℝ := max (1/2) (min 1 (2*|s|))
def far (s : ℝ) : ℝ := (divisor s)⁻¹

theorem divisor_bounds (s : ℝ) : 1/2≤divisor s ∧ divisor s≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem divisor_pos (s : ℝ) : 0<divisor s :=
  (by norm_num : (0:ℝ)<1/2).trans_le (divisor_bounds s).1
theorem far_continuous : Continuous far := by
  unfold far
  apply Continuous.inv₀
  · unfold divisor; fun_prop
  · intro s; exact (divisor_pos s).ne'

theorem far_bounds (s : ℝ) : 1≤far s ∧ far s≤2 := by
  have hp := divisor_pos s
  have hb := divisor_bounds s
  unfold far
  rw [← one_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [hb.2]),
    (div_le_iff₀ hp).mpr (by linarith [hb.1])⟩

theorem far_outer (s : ℝ) (hs : 1/2≤|s|) : far s=1 := by
  unfold far divisor
  rw [min_eq_left (by linarith : 1≤2*|s|),max_eq_right (by norm_num),inv_one]

theorem far_middle (s : ℝ) (hs : |s|≤1/4) : far s=2 := by
  unfold far divisor
  rw [min_eq_right (by linarith : 2*|s|≤1),max_eq_left (by linarith : 2*|s|≤1/2)]
  norm_num

theorem far_side (s : ℝ) (hs : 1/4≤|s|) (hs' : |s|≤1/2) :
    far s=1/(2*|s|) := by
  unfold far divisor
  rw [min_eq_right (by linarith : 2*|s|≤1),max_eq_right (by linarith : 1/2≤2*|s|)]
  rw [one_div]

def cutoff (z : ℝ) : ℝ := max 0 (1-|z|)
theorem cutoff_bounds (z : ℝ) : 0≤cutoff z ∧ cutoff z≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith [abs_nonneg z])⟩
theorem cutoff_continuous : Continuous cutoff := by unfold cutoff; fun_prop
theorem cutoff_zero (z : ℝ) (hz : 1≤|z|) : cutoff z=0 :=
  max_eq_left (by linarith)
theorem cutoff_center : cutoff 0=1 := by norm_num [cutoff]

def wanted (t : Time) (p : Plane) : ℝ :=
  1+t.val*cutoff p.2*(far p.1-1)

theorem wanted_bounds (t : Time) (p : Plane) : 1≤wanted t p ∧ wanted t p≤2 := by
  obtain ⟨h0,h1⟩ := cutoff_bounds p.2
  obtain ⟨h2,h3⟩ := far_bounds p.1
  have ha : 0≤t.val*cutoff p.2 := mul_nonneg t.property.1 h0
  have hb : t.val*cutoff p.2≤1 := (mul_le_mul_of_nonneg_right t.property.2 h0).trans
    (by simpa using h1)
  unfold wanted
  constructor
  · linarith [mul_nonneg ha (sub_nonneg.mpr h2)]
  · have hh := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h2)
    linarith

theorem wanted_joint : Continuous (fun p : Time × Plane => wanted p.1 p.2) := by
  unfold wanted
  exact continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul
    (cutoff_continuous.comp continuous_snd.snd)).mul
      ((far_continuous.comp continuous_snd.fst).sub continuous_const))

def target (t : Time) (p : Plane) : ℝ := (wanted t p-1/2)/(5/2)
def source : ℝ := 1/5

theorem target_bounds (t : Time) (p : Plane) :
    0<target t p ∧ target t p<1 := by
  obtain ⟨h0,h1⟩ := wanted_bounds t p
  unfold target
  constructor <;> linarith

theorem target_joint : Continuous (fun p : Time × Plane => target p.1 p.2) :=
  (wanted_joint.sub continuous_const).div_const _

def localMotion (t : Time) : Space ≃ₜ Space :=
  SlabMoves.vertical (fun _ => source) (target t) continuous_const
    (target_joint.comp (continuous_const.prodMk continuous_id))
    (fun _ => by norm_num [source]) (target_bounds t)

def motion (t : Time) : Space ≃ₜ Space :=
  chart.trans ((localMotion t).trans chart.symm)

theorem local_value (t : Time) (p : Space) :
    localMotion t p=(p.1,SlabMoves.warp source (target t p.1) p.2) := rfl

theorem local_joint : Continuous (fun p : Time × Space => localMotion p.1 p.2) := by
  have ht : Continuous (fun p : Time × Space => target p.1 p.2.1) :=
    target_joint.comp (continuous_fst.prodMk continuous_snd.fst)
  have hz : Continuous (fun p : Time × Space => p.2.2) := continuous_snd.snd
  have hw : Continuous (fun p : Time × Space => SlabMoves.warp source (target p.1 p.2.1) p.2.2) := by
    unfold SlabMoves.warp SlabMoves.tent
    exact hz.add ((ht.sub continuous_const).mul (continuous_const.max
      ((hz.div_const source).min ((continuous_const.sub hz).div_const (1-source)))))
  exact continuous_snd.fst.prodMk hw

theorem motion_joint : Continuous (fun p : Time × Space => motion p.1 p.2) :=
  chart.symm.continuous.comp (local_joint.comp
    (continuous_fst.prodMk (chart.continuous.comp continuous_snd)))

theorem target_start (p : Plane) : target zeroTime p=source := by
  norm_num [target,wanted,source,zeroTime]
theorem target_fixed (t : Time) (p : Plane) (h : 1/2≤|p.1| ∨ 1≤|p.2|) :
    target t p=source := by
  rcases h with h|h
  · simp [target,wanted,far_outer _ h,source] <;> norm_num
  · simp [target,wanted,cutoff_zero _ h,source] <;> norm_num

theorem local_start (p : Space) : localMotion zeroTime p=p := by
  rw [local_value,target_start]
  simp [SlabMoves.warp]

theorem motion_start (p : Space) : motion zeroTime p=p := by
  change chart.symm (localMotion zeroTime (chart p))=p
  rw [local_start,Homeomorph.symm_apply_apply]

theorem local_fixed (t : Time) (p : Space)
    (h : p.2≤0 ∨ 1≤p.2 ∨ 1/2≤|p.1.1| ∨ 1≤|p.1.2|) :
    localMotion t p=p := by
  rw [local_value]
  rcases h with h|h|h
  · rw [SlabMoves.warp_below (by norm_num [source]) h]
  · rw [SlabMoves.warp_above (by norm_num [source]) h]
  · rw [target_fixed t p.1 h]
    simp [SlabMoves.warp]

/-- Every point outside the larger explicit box stays fixed, including
the whole boundary of that box. -/
theorem motion_fixed (t : Time) (p : Space)
    (h : p.1.1≤ -1 ∨ 3/2≤p.1.1 ∨ p.1.2≤ -1 ∨ 2≤p.1.2 ∨ 1≤|p.2|) :
    motion t p=p := by
  change chart.symm (localMotion t (chart p))=p
  suffices hh : localMotion t (chart p)=chart p by rw [hh,Homeomorph.symm_apply_apply]
  apply local_fixed
  change (2-p.1.1-1/2)/(5/2)≤0 ∨ 1≤(2-p.1.1-1/2)/(5/2) ∨
    1/2≤|(p.1.2-1/2)/denom (2-p.1.1)| ∨ 1≤|p.2|
  by_cases hx : p.1.1≤ -1 ∨ 3/2≤p.1.1
  · rcases hx with hx|hx
    · right; left; linarith
    · left; linarith
  · push_neg at hx
    have hd : denom (2-p.1.1)=2-p.1.1 := max_eq_right (by linarith [hx.2])
    rw [hd]
    rcases h with h|h|h|h|h
    · exact (not_le_of_gt hx.1 h).elim
    · exact (not_le_of_gt hx.2 h).elim
    · right; right; left
      rw [abs_div,abs_of_pos (by linarith [hx.2] : 0<2-p.1.1)]
      apply (le_div_iff₀ (by linarith [hx.2] : 0<2-p.1.1)).mpr
      rw [abs_of_nonpos (by linarith)]
      linarith [hx.1]
    · right; right; left
      rw [abs_div,abs_of_pos (by linarith [hx.2] : 0<2-p.1.1)]
      apply (le_div_iff₀ (by linarith [hx.2] : 0<2-p.1.1)).mpr
      rw [abs_of_nonneg (by linarith)]
      linarith [hx.1]
    · exact Or.inr (Or.inr (Or.inr h))

def rightEdge (v : Time) : Space := ((1,v.val),0)

theorem chart_right (v : Time) : chart (rightEdge v)=((v.val-1/2,0),source) := by
  change (((v.val-1/2)/denom (2-1),0),(2-1-1/2)/(5/2))=_
  norm_num [denom,source]

theorem right_value (t v : Time) :
    motion t (rightEdge v)=
      ((2-wanted t (v.val-1/2,0),1/2+(v.val-1/2)*wanted t (v.val-1/2,0)),0) := by
  change chart.symm (localMotion t (chart (rightEdge v)))=_
  rw [chart_right,local_value,SlabMoves.warp_at (by norm_num [source]) (by norm_num [source])]
  have h : 1/2+(5/2)*target t (v.val-1/2,0)=wanted t (v.val-1/2,0) := by
    unfold target
    ring
  change ((2-(1/2+(5/2)*target t (v.val-1/2,0)),
    1/2+(v.val-1/2)*denom (1/2+(5/2)*target t (v.val-1/2,0))),0)=_
  rw [h,show denom (wanted t (v.val-1/2,0))=wanted t (v.val-1/2,0)
    from max_eq_right ((by norm_num : (1/2:ℝ)≤1).trans (wanted_bounds t _).1)]

theorem wanted_end (s : ℝ) : wanted oneTime (s,0)=far s := by
  simp [wanted,oneTime,cutoff_center]

theorem right_end (v : Time) :
    motion oneTime (rightEdge v)=((2-far (v.val-1/2),1/2+(v.val-1/2)*far (v.val-1/2)),0) := by
  rw [right_value,wanted_end]

theorem endpoint_fixed (t : Time) :
    motion t (rightEdge zeroTime)=rightEdge zeroTime ∧
    motion t (rightEdge oneTime)=rightEdge oneTime := by
  constructor <;> rw [right_value]
  · have hf : far (zeroTime.val-1/2)=1 := far_outer _ (by change 1/2≤|(0:ℝ)-1/2|; norm_num [abs_of_nonpos])
    unfold wanted
    rw [hf]
    norm_num [rightEdge,zeroTime]
  · have hf : far (oneTime.val-1/2)=1 := far_outer _ (by change 1/2≤|(1:ℝ)-1/2|; norm_num [abs_of_nonneg])
    unfold wanted
    rw [hf]
    norm_num [rightEdge,oneTime]

def otherEdges : Set Space :=
  {p | 0≤p.1.1 ∧ p.1.1≤1 ∧ 0≤p.1.2 ∧ p.1.2≤1 ∧ p.2=0 ∧
    (p.1.1=0 ∨ p.1.2=0 ∨ p.1.2=1)}

theorem far_endpoint (s : ℝ) (hs : |s|≤1/2) :
    ((2-far s,1/2+s*far s),0)∈otherEdges := by
  obtain ⟨h0,h1⟩ := far_bounds s
  have hb : |s*far s|≤1/2 := by
    rw [abs_mul,abs_of_nonneg (show 0≤far s by linarith)]
    by_cases h : |s|≤1/4
    · rw [far_middle _ h]; linarith
    · have h' : 1/4≤|s| := le_of_lt (lt_of_not_ge h)
      have hd : 2*|s|≠0 := by linarith
      rw [far_side _ h' hs]
      have he : |s| * (1/(2*|s|))=1/2 := by
        have hn : |s| ≠ 0 := by linarith
        field_simp [hn] <;> ring
      rw [he]
  have hb' := abs_le.mp hb
  refine ⟨by linarith,by linarith,by linarith [hb'.1],by linarith [hb'.2],rfl,?_⟩
  by_cases h : |s|≤1/4
  · left; rw [far_middle _ h]; ring
  · have h' : 1/4≤|s| := le_of_lt (lt_of_not_ge h)
    rcases le_or_gt 0 s with hp|hp
    · right; right
      rw [far_side _ h' hs,abs_of_nonneg hp]
      have hn : s≠0 := by rw [abs_of_nonneg hp] at h'; linarith
      field_simp [hn] <;> ring
    · right; left
      rw [far_side _ h' hs,abs_of_neg hp]
      field_simp [hp.ne] <;> ring

theorem endpoint_image_subset : range (fun v : Time => motion oneTime (rightEdge v))⊆otherEdges := by
  rintro _ ⟨v,rfl⟩
  change motion oneTime (rightEdge v)∈otherEdges
  rw [right_end]
  exact far_endpoint _ (abs_le.mpr ⟨by linarith [v.property.1],by linarith [v.property.2]⟩)

theorem endpoint_image_surjective (p : Space) (hp : p∈otherEdges) :
    ∃ v : Time,motion oneTime (rightEdge v)=p := by
  rcases p with ⟨⟨x,y⟩,z⟩
  change 0≤x ∧ x≤1 ∧ 0≤y ∧ y≤1 ∧ z=0 ∧ (x=0 ∨ y=0 ∨ y=1) at hp
  obtain ⟨hx,hx',hy,hy',rfl,hside⟩ := hp
  let d : ℝ := 2-x
  have hd : 0<d := by dsimp [d]; linarith
  have hd₁ : 1≤d := by dsimp [d]; linarith
  have hd₂ : d≤2 := by dsimp [d]; linarith
  let s : ℝ := (y-1/2)/d
  have hs : |s|≤1/2 := by
    unfold s
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    apply abs_le.mpr
    constructor <;> linarith
  have hf : far s=d := by
    rcases hside with hx0|hy0|hy1
    · have hde : d=2 := by dsimp [d]; linarith
      have hh : |s|≤1/4 := by
        unfold s
        rw [hde,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [far_middle _ hh,hde]
    · have hsa : |s|=1/(2*d) := by
        unfold s
        rw [hy0,abs_div,abs_of_pos hd]
        norm_num <;> rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] <;> ring
      have hh : 1/4≤|s| := by
        rw [hsa]
        apply (le_div_iff₀ (by positivity : 0<2*d)).mpr
        linarith
      rw [far_side _ hh hs,hsa]
      field_simp [hd.ne'] <;> ring
    · have hsa : |s|=1/(2*d) := by
        unfold s
        rw [hy1,abs_div,abs_of_pos hd]
        norm_num <;> rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] <;> ring
      have hh : 1/4≤|s| := by
        rw [hsa]
        apply (le_div_iff₀ (by positivity : 0<2*d)).mpr
        linarith
      rw [far_side _ hh hs,hsa]
      field_simp [hd.ne'] <;> ring
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  let v : Time := ⟨s+1/2,by constructor <;> linarith⟩
  refine ⟨v,?_⟩
  rw [right_end,show v.val-1/2=s by dsimp [v]; ring,hf]
  apply Prod.ext
  · apply Prod.ext
    · dsimp [d]; ring
    · change 1/2+((y-1/2)/d)*d=y
      rw [div_mul_cancel₀ _ hd.ne']; ring
  · rfl

theorem endpoint_image : range (fun v : Time => motion oneTime (rightEdge v))=otherEdges := by
  exact Subset.antisymm endpoint_image_subset (fun p hp => endpoint_image_surjective p hp)

#print axioms chart
#print axioms far_bounds
#print axioms wanted_joint
#print axioms local_joint
#print axioms motion_joint
#print axioms motion_start
#print axioms motion_fixed
#print axioms right_value
#print axioms endpoint_fixed
#print axioms far_endpoint
#print axioms endpoint_image
end KnotGeometry.AmbientDetour
