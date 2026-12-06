import KnotGeometry.SquareBoundaryChart

/-! A prescribed proper oriented arc occupies exactly the right side
of the square perimeter. The affine angular speed is allowed to be
arbitrary and positive, and the complementary three sides traverse
the rest of the same circle. -/
noncomputable section
namespace KnotGeometry.ArcStretch
open Set PolygonCycle SquareBoundaryChart
open scoped Topology

variable (b : ℝ)

def warp (s : ℝ) : ℝ := b*min s 1+(1-b)/3*max 0 (s-1)
theorem warp_continuous : Continuous (warp b) := by
  unfold warp
  fun_prop

theorem warp_left (s : ℝ) (hs : s≤1) : warp b s=b*s := by
  unfold warp
  rw [min_eq_left hs,max_eq_left (sub_nonpos.mpr hs)]
  ring

theorem warp_right (s : ℝ) (hs : 1≤s) : warp b s=b+(1-b)/3*(s-1) := by
  unfold warp
  rw [min_eq_right hs,max_eq_right (sub_nonneg.mpr hs)]
  ring

theorem warp_zero : warp b 0=0 := by rw [warp_left b 0 (by norm_num)]; ring
theorem warp_four : warp b 4=1 := by rw [warp_right b 4 (by norm_num)]; ring

variable (hb : 0<b) (hb' : b<1)

include hb hb' in
theorem warp_strict : StrictMono (warp b) := by
  intro x y hxy
  by_cases hx : x≤1
  · rw [warp_left b x hx]
    by_cases hy : y≤1
    · rw [warp_left b y hy]
      exact mul_lt_mul_of_pos_left hxy hb
    · have hy' : 1<y := lt_of_not_ge hy
      rw [warp_right b y hy'.le]
      have h₁ := mul_le_mul_of_nonneg_left hx hb.le
      have h₂ := mul_pos (show 0<(1-b)/3 by linarith) (sub_pos.mpr hy')
      linarith
  · have hx' : 1<x := lt_of_not_ge hx
    rw [warp_right b x hx'.le,warp_right b y (hx'.trans hxy).le]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy 1)
      (by linarith)) _

include hb hb' in
theorem warp_mem (s : ℝ) (hs : s∈Ico (0:ℝ) 4) : warp b s∈Ico (0:ℝ) 1 := by
  have hm := (warp_strict b hb hb').monotone hs.1
  have hl := warp_strict b hb hb' hs.2
  rw [warp_zero] at hm
  rw [warp_four] at hl
  exact ⟨hm,hl⟩

include hb hb' in
theorem warp_surjective_interval (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    ∃ s∈Ico (0:ℝ) 4,warp b s=t := by
  by_cases h : t≤b
  · let s := t/b
    have hs : 0≤s := div_nonneg ht.1 hb.le
    have hs' : s≤1 := (div_le_one hb).mpr h
    refine ⟨s,⟨hs,by linarith⟩,?_⟩
    rw [warp_left b s hs']
    dsimp [s]
    field_simp [hb.ne']
  · let s := 1+3*(t-b)/(1-b)
    have hpos : 0<1-b := by linarith
    have hdiff : 0<t-b := sub_pos.mpr (lt_of_not_ge h)
    have hs : 1≤s := by
      dsimp [s]
      have hn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hdiff.le) hpos.le
      linarith
    have hs' : s<4 := by
      dsimp [s]
      have hh := (div_lt_iff₀ hpos).mpr (show 3*(t-b)<3*(1-b) by linarith [ht.2])
      linarith
    refine ⟨s,⟨by linarith,hs'⟩,?_⟩
    rw [warp_right b s hs]
    dsimp [s]
    field_simp [hpos.ne'] <;> ring

def stretch : AddCircle (4:ℝ) → AddCircle (1:ℝ) :=
  AddCircle.liftIco (4:ℝ) 0 (fun s => (warp b s : AddCircle (1:ℝ)))

theorem stretch_continuous : Continuous (stretch b) := by
  unfold stretch
  apply AddCircle.liftIco_zero_continuous
  · rw [warp_zero,warp_four]
    exact (AddCircle.coe_period (p := (1:ℝ))).symm
  · exact ((AddCircle.continuous_mk' (1:ℝ)).comp (warp_continuous b)).continuousOn

theorem stretch_value (s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    stretch b (s:AddCircle (4:ℝ))=(warp b s:AddCircle (1:ℝ)) :=
  AddCircle.liftIco_zero_coe_apply hs

include hb hb' in
theorem stretch_injective : Function.Injective (stretch b) := by
  intro x y h
  obtain ⟨s,hs,hx⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t,ht,hy⟩ := AddCircle.eq_coe_Ico y
  rw [← hx,← hy,stretch_value b s hs,stretch_value b t ht] at h
  have hs' : warp b s ∈ Ico (0:ℝ) (0+1) := by simpa using warp_mem b hb hb' s hs
  have ht' : warp b t ∈ Ico (0:ℝ) (0+1) := by simpa using warp_mem b hb hb' t ht
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico hs' ht').mp h
  have hst := (warp_strict b hb hb').injective he
  rw [← hx,← hy,hst]

include hb hb' in
theorem stretch_surjective : Function.Surjective (stretch b) := by
  intro x
  obtain ⟨t,ht,hx⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨s,hs,hst⟩ := warp_surjective_interval b hb hb' t ht
  exact ⟨(s:AddCircle (4:ℝ)),by rw [stretch_value b s hs,hst,hx]⟩

def stretchHomeo : AddCircle (4:ℝ) ≃ₜ AddCircle (1:ℝ) := by
  have hc := isCompact_range timeHomeo.continuous
  rw [timeHomeo.surjective.range_eq] at hc
  letI : CompactSpace (AddCircle (4:ℝ)) := ⟨hc⟩
  exact (Equiv.ofBijective (stretch b) ⟨stretch_injective b hb hb',stretch_surjective b hb hb'⟩).toHomeomorphOfContinuousClosed
    (stretch_continuous b) (stretch_continuous b).isClosedMap

def turnShift (a : ℝ) : Circle ≃ₜ Circle where
  toFun w := (_root_.Circle.exp (2*Real.pi*a) : KnotGeometry.Circle)*w
  invFun w := ((_root_.Circle.exp (2*Real.pi*a) : KnotGeometry.Circle))⁻¹*w
  left_inv := by intro w; simp [← mul_assoc]
  right_inv := by intro w; simp [← mul_assoc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def chart (a : ℝ) : SquarePhaseDegree.Perimeter ≃ₜ Circle :=
  timeHomeo.trans ((stretchHomeo b hb hb').trans
    ((AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)).trans (turnShift a)))

theorem chart_right (a : ℝ) (v : Time) :
    chart b hb hb' a (SquarePhaseDegree.right v)=(_root_.Circle.exp (2*Real.pi*(a+b*v.val)) : KnotGeometry.Circle) := by
  change turnShift a (AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)
    (stretchHomeo b hb hb' (timeHomeo (SquarePhaseDegree.right v))))=_
  rw [right_time]
  change (_root_.Circle.exp (2*Real.pi*a) : KnotGeometry.Circle)*AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)
    (stretch b (v.val:AddCircle (4:ℝ)))=_
  rw [stretch_value b v.val ⟨v.property.1,by linarith [v.property.2]⟩,
    warp_left b _ v.property.2,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    ← Circle.exp_add]
  congr 1
  ring

#print axioms warp_strict
#print axioms warp_mem
#print axioms warp_surjective_interval
#print axioms stretch_continuous
#print axioms stretch_injective
#print axioms stretch_surjective
#print axioms stretchHomeo
#print axioms chart_right
end KnotGeometry.ArcStretch
