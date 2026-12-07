import KnotGeometry.FibreGermExtension

/-! Choose a common smaller box from continuity at the origin and
local monotonicity. The exact coordinate germ is extended to a
homeomorphism of an arbitrary larger compact box, fixed on every
face. Coordinate-axis preservation is explicit. -/
noncomputable section
namespace KnotGeometry.BoxGermExtension
open Set FibreGermExtension
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Point := (ℝ × ℝ) × ℝ
abbrev Base (b : ℝ) := Interval b × Interval b
abbrev Box (b : ℝ) := Base b × Interval b

def coords {b : ℝ} (p : Box b) : Point := ((p.1.1.val,p.1.2.val),p.2.val)
def cube (a : ℝ) (p : Point) : Prop := |p.1.1|≤a ∧ |p.1.2|≤a ∧ |p.2|≤a

def inside {b : ℝ} (p : Box b) : Prop := |p.1.1.val|<b ∧ |p.1.2.val|<b ∧ |p.2.val|<b

def clipped {b : ℝ} (a : ℝ) (f : Point → ℝ) (p : Base b × ℝ) : ℝ :=
  f ((clip a p.1.1.val,clip a p.1.2.val),p.2)

def ramp (a b x : ℝ) : ℝ := max 0 (min 1 ((b-|x|)/(b-a)))

def weight {b : ℝ} (a : ℝ) (p : Base b) : ℝ := min (ramp a b p.1.val) (ramp a b p.2.val)

theorem ramp_bounds (a b x : ℝ) : 0≤ramp a b x ∧ ramp a b x≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem ramp_inner (a b x : ℝ) (hab : a<b) (hx : |x|≤a) : ramp a b x=1 := by
  have h : 1≤(b-|x|)/(b-a) := (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  simp [ramp,min_eq_left h]

theorem ramp_off (a b x : ℝ) (hab : a<b) (hx : b≤|x|) : ramp a b x=0 := by
  have h : (b-|x|)/(b-a)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hab.le)
  simp [ramp,max_eq_left ((min_le_right _ _).trans h)]

theorem weight_bounds (a b : ℝ) (p : Base b) : 0≤weight a p ∧ weight a p≤1 :=
  ⟨le_min (ramp_bounds a b p.1.val).1 (ramp_bounds a b p.2.val).1,
    (min_le_left _ _).trans (ramp_bounds a b p.1.val).2⟩

theorem weight_inner (a b : ℝ) (hab : a<b) (p : Base b) (h₁ : |p.1.val|≤a) (h₂ : |p.2.val|≤a) : weight a p=1 := by
  simp [weight,ramp_inner _ _ _ hab h₁,ramp_inner _ _ _ hab h₂]

theorem weight_off (a b : ℝ) (hab : a<b) (p : Base b) (h : b≤|p.1.val| ∨ b≤|p.2.val|) : weight a p=0 := by
  rcases h with h|h
  · simp [weight,ramp_off _ _ _ hab h,min_eq_left (ramp_bounds a b p.2.val).1]
  · simp [weight,ramp_off _ _ _ hab h,min_eq_right (ramp_bounds a b p.1.val).1]

theorem weight_continuous (a b : ℝ) : Continuous (weight a : Base b → ℝ) := by unfold weight ramp; fun_prop

theorem coords_continuous (b : ℝ) : Continuous (coords : Box b → Point) := by unfold coords; fun_prop

/-- The extension is exact on its smaller box, including all fibres,
and fixes axes whenever the specified germ does so. -/
structure Localized (b : ℝ) (f : Point → ℝ) where
  a : ℝ
  pos : 0<a
  small : a<b
  lt_one : a<1
  H : Box b ≃ₜ Box b
  exact_on : ∀ p,cube a (coords p) → coords (H p)=((coords p).1,f (coords p))
  fixed : ∀ p,¬inside p → H p=p
  fixed_fibre : ∀ p : Box b,
    (∀ x∈Icc (-a) a,f ((clip a p.1.1.val,clip a p.1.2.val),x)=x) → H p=p
  fixed_zero : ∀ p : Box b,p.2.val=0 → f ((clip a p.1.1.val,clip a p.1.2.val),0)=0 → H p=p

theorem localize (b : ℝ) (hb : 0<b) (f : Point → ℝ) (hf : Continuous f) (hf0 : f ((0,0),0)=0)
    (hm : ∀ p : ℝ × ℝ,|p.1|≤1 → |p.2|≤1 → StrictMonoOn (fun x => f (p,x)) (Icc (-1) 1)) :
    Nonempty (Localized b f) := by
  let U : Set Point := f ⁻¹' Ioo (-b) b
  have hU : IsOpen U := isOpen_Ioo.preimage hf
  have h0 : ((0,0),0)∈U := by change f ((0,0),0)∈Ioo (-b) b; rw [hf0]; exact ⟨by linarith,hb⟩
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hU ((0,0),0) h0
  let a := min (min (d/2) (b/2)) (1/2)
  have ha : 0<a := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hab : a<b := ((min_le_left _ _).trans (min_le_right _ _) : a≤b/2).trans_lt (by linarith)
  have ha1 : a<1 := (min_le_right _ _).trans_lt (by norm_num)
  have had : a<d := ((min_le_left _ _).trans (min_le_left _ _) : a≤d/2).trans_lt (by linarith)
  let F : Base b × ℝ → ℝ := clipped a f
  have hF : Continuous F := by
    change Continuous (clipped a f)
    unfold clipped clip
    apply hf.comp
    fun_prop
  have clipabs (x : ℝ) : |clip a x|≤a := abs_le.mpr (clip_bounds a ha x)
  have hmon (p : Base b) : StrictMonoOn (fun x => F (p,x)) (Icc (-a) a) := by
    apply StrictMonoOn.mono (hm (clip a p.1.val,clip a p.2.val) ((clipabs _).trans ha1.le) ((clipabs _).trans ha1.le))
    exact Icc_subset_Icc (by linarith) ha1.le
  have fit (p : Base b) (x : ℝ) (hx : |x|≤a) : F (p,x)∈Ioo (-b) b := by
    apply hball
    change dist ((clip a p.1.val,clip a p.2.val),x) ((0,0),0)<d
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    simp only [Real.dist_eq,sub_zero]
    exact ⟨⟨(clipabs _).trans_lt had,(clipabs _).trans_lt had⟩,hx.trans_lt had⟩
  have hlo (p : Base b) : -b<F (p,-a) := (fit p (-a) (by simp [abs_of_pos ha])).1
  have hhi (p : Base b) : F (p,a)<b := (fit p a (by simp [abs_of_pos ha])).2
  let H := FibreGermExtension.homeo a b F ha hab hF hmon hlo hhi (weight a) (weight_continuous a b) (weight_bounds a b)
  refine ⟨⟨a,ha,hab,ha1,H,?_,?_,?_,?_⟩⟩
  · rintro ⟨p,x⟩ ⟨hx,hy,hz⟩
    change |p.1.val|≤a at hx
    change |p.2.val|≤a at hy
    change |x.val|≤a at hz
    have he := homeo_middle a b F ha hab hF hmon hlo hhi (weight a) (weight_continuous a b) (weight_bounds a b) p x (abs_le.mp hz) (weight_inner a b hab p hx hy)
    change ((p.1.val,p.2.val),(H (p,x)).2.val)=((p.1.val,p.2.val),f ((p.1.val,p.2.val),x.val))
    rw [show (H (p,x)).2.val=F (p,x.val) from he]
    unfold F clipped
    rw [clip_eq _ _ (abs_le.mp hx),clip_eq _ _ (abs_le.mp hy)]
  · rintro ⟨p,x⟩ hn
    change ¬(|p.1.val|<b ∧ |p.2.val|<b ∧ |x.val|<b) at hn
    push_neg at hn
    apply homeo_fixed
    by_cases h : b≤|p.1.val| ∨ b≤|p.2.val|
    · exact Or.inl (weight_off a b hab p h)
    · push_neg at h
      have hh := hn h.1 h.2
      have hx : |x.val|=b := le_antisymm (abs_le.mpr x.property) hh
      rcases le_or_gt 0 x.val with hx'|hx'
      · rw [abs_of_nonneg hx'] at hx
        exact Or.inr (Or.inr hx)
      · rw [abs_of_neg hx'] at hx
        exact Or.inr (Or.inl (by linarith))
  · rintro ⟨p,x⟩ h
    exact homeo_identity_fibre a b F ha hab hF hmon hlo hhi (weight a) (weight_continuous a b) (weight_bounds a b) p x h
  · rintro ⟨p,x⟩ hx h
    exact homeo_fixed_zero a b F ha hab hF hmon hlo hhi (weight a) (weight_continuous a b) (weight_bounds a b) p x hx h

#print axioms weight_inner
#print axioms weight_off
#print axioms localize
end KnotGeometry.BoxGermExtension
