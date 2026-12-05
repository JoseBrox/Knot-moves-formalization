import KnotGeometry.SourcePassages
import KnotGeometry.SlabMoves

/-!
Straighten the actual marked strands of the two graph-flattened
collars using explicitly invertible, height-preserving transverse
coordinate warps. All warps fix the zero section and the entire
exterior of the lateral rectangle. This establishes product-strand
coordinates, not yet the matching to the exterior surgery models.
-/

noncomputable section
namespace KnotGeometry.CollarStraightening
open PolygonRealization GraphDisks PanelDisks Figure2Realizations
open SourcePassages SlabMoves

/-- A continuous tent, centered at k with radius r. -/
def hat (k r y : ℝ) : ℝ := max 0 (1-|y-k|/r)

theorem hat_at (k r : ℝ) : hat k r k = 1 := by simp [hat]

theorem hat_off {k r y : ℝ} (hr : 0 < r)
    (h : y ≤ k-r ∨ k+r ≤ y) : hat k r y = 0 := by
  have ha : r ≤ |y-k| := by
    rcases h with h | h
    · have h' : -(y-k) ≤ |y-k| := neg_le_abs _
      linarith
    · have h' : y-k ≤ |y-k| := le_abs_self _
      linarith
  unfold hat
  apply max_eq_left
  have hh : 1 ≤ |y-k|/r := (le_div_iff₀ hr).2 (by simpa using ha)
  linarith

/-- Clamp only beyond the certified height interval: this makes the
    ambient map well defined on all real heights. -/
def center (b d k r : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (b-|d|/10) (min (b+|d|/10) (b+d*p.2*hat k r p.1))

theorem center_continuous (b d k r : ℝ) : Continuous (center b d k r) := by
  unfold center hat
  fun_prop

theorem center_bounds (b d k r : ℝ) (hb : |d|/10 < b)
    (hb' : b+|d|/10 < 1) (p : ℝ × ℝ) :
    0 < center b d k r p ∧ center b d k r p < 1 := by
  unfold center
  have h : 0 ≤ |d|/10 := by positivity
  exact ⟨(by linarith : 0 < b-|d|/10).trans_le (le_max_left _ _),
    max_lt (by linarith) ((min_le_left _ _).trans_lt hb')⟩

theorem center_at (b d k r s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    center b d k r (k,s) = b+d*s := by
  have ha : |d*s| ≤ |d|/10 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs,ht⟩) (abs_nonneg d)
    linarith
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  have h₁ : b+d*s ≤ b+|d|/10 := by linarith
  have h₂ : b-|d|/10 ≤ b+d*s := by linarith
  simp [center,hat_at,min_eq_right h₁,max_eq_right h₂]

theorem center_fixed (b d k r y s : ℝ) (hz : s = 0 ∨ hat k r y = 0) :
    center b d k r (y,s) = b := by
  have h : d*s*hat k r y = 0 := by rcases hz with h | h <;> simp [h]
  have h₀ : 0 ≤ |d|/10 := by positivity
  have h₁ : b ≤ b+|d|/10 := by linarith
  have h₂ : b-|d|/10 ≤ b := by linarith
  simp [center,h,min_eq_right h₁,max_eq_right h₂]

/-- View x as the vertical coordinate of the unit-slab warp. -/
def xChart (l u : ℝ) (h : l < u) : R3 ≃ₜ SlabMoves.Space where
  toFun p := ((p.2.1,p.2.2),(p.1-l)/(u-l))
  invFun p := (l+(u-l)*p.2,p.1.1,p.1.2)
  left_inv := by
    rintro ⟨x,y,s⟩
    change (l+(u-l)*((x-l)/(u-l)),y,s) = (x,y,s)
    congr 1
    field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
  right_inv := by
    rintro ⟨⟨y,s⟩,z⟩
    change ((y,s),(l+(u-l)*z-l)/(u-l)) = ((y,s),z)
    congr 1
    field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def xStraight (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1) : R3 ≃ₜ R3 :=
  (xChart l u h).trans
    ((vertical (center b d k r) (fun _ => b) (center_continuous _ _ _ _)
      continuous_const (center_bounds _ _ _ _ hb hb')
      (by
        intro p
        have ha : 0 ≤ |d|/10 := by positivity
        change 0 < b ∧ b < 1
        constructor <;> linarith)).trans
        (xChart l u h).symm)

theorem xStraight_value (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1) (x y s : ℝ) :
    xStraight l u k r b d h hb hb' (x,y,s) =
      (l+(u-l)*warp (center b d k r (y,s)) b ((x-l)/(u-l)),y,s) := rfl

theorem xStraight_at (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1)
    {x y s q : ℝ} (hy : y = k) (hx : (x-l)/(u-l) = b+d*s)
    (hq : q = l+(u-l)*b) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    xStraight l u k r b d h hb hb' (x,y,s) = (q,y,s) := by
  subst y
  subst q
  have ha := center_bounds b d k r hb hb' (k,s)
  rw [center_at b d k r s hs ht] at ha
  rw [xStraight_value,center_at b d k r s hs ht,hx,warp_at ha.1 ha.2]

theorem xStraight_fixed (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1) (hr : 0 < r)
    {x y s : ℝ} (hoff : x ≤ l ∨ u ≤ x ∨ y ≤ k-r ∨ k+r ≤ y ∨ s = 0) :
    xStraight l u k r b d h hb hb' (x,y,s) = (x,y,s) := by
  rw [xStraight_value]
  have ha := center_bounds b d k r hb hb' (y,s)
  have hu : 0 < u-l := sub_pos.mpr h
  have hw : warp (center b d k r (y,s)) b ((x-l)/(u-l)) = (x-l)/(u-l) := by
    rcases hoff with hx | hx | hy | hy | hz
    · exact warp_below ha.1 (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
    · apply warp_above ha.2
      apply (le_div_iff₀ hu).2
      linarith
    · rw [center_fixed b d k r y s (Or.inr (hat_off hr (Or.inl hy)))]
      simp [warp]
    · rw [center_fixed b d k r y s (Or.inr (hat_off hr (Or.inr hy)))]
      simp [warp]
    · rw [center_fixed b d k r y s (Or.inl hz)]
      simp [warp]
  rw [hw]
  congr 1
  field_simp [ne_of_gt hu] <;> ring

def swapXY : R3 ≃ₜ R3 where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv := by rintro ⟨x,y,s⟩; rfl
  right_inv := by rintro ⟨x,y,s⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def yStraight (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1) : R3 ≃ₜ R3 :=
  swapXY.trans ((xStraight l u k r b d h hb hb').trans swapXY)

theorem yStraight_at (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1)
    {x y s q : ℝ} (hx : x = k) (hy : (y-l)/(u-l) = b+d*s)
    (hq : q = l+(u-l)*b) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    yStraight l u k r b d h hb hb' (x,y,s) = (x,q,s) := by
  change swapXY (xStraight l u k r b d h hb hb' (y,x,s)) = _
  rw [xStraight_at _ _ _ _ _ _ _ _ _ hx hy hq hs ht]
  rfl

theorem yStraight_fixed (l u k r b d : ℝ) (h : l < u)
    (hb : |d|/10 < b) (hb' : b+|d|/10 < 1) (hr : 0 < r)
    {x y s : ℝ} (hoff : y ≤ l ∨ u ≤ y ∨ x ≤ k-r ∨ k+r ≤ x ∨ s = 0) :
    yStraight l u k r b d h hb hb' (x,y,s) = (x,y,s) := by
  change swapXY (xStraight l u k r b d h hb hb' (y,x,s)) = _
  rw [xStraight_fixed _ _ _ _ _ _ _ _ _ hr hoff]
  rfl

/-- Lateral rectangles are [20,40]×[80,210] (A) and
    [30,80]×[100,120] (C). The supports of the five warps fit
    strictly inside the respective rectangles except at fixed edges. -/
def ax : R3 ≃ₜ R3 := xStraight 20 40 200 10 (1/2) (1/4) (by norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]; norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]; norm_num)
def ay : R3 ≃ₜ R3 := yStraight 90 100 30 10 (13/23) (24/23) (by norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (24/23 : ℝ))]; norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (24/23 : ℝ))]; norm_num)
def cx₁ : R3 ≃ₜ R3 := xStraight 50 60 110 10 (1/2) (-1/2) (by norm_num) (by rw [abs_of_nonpos (by norm_num : (-1/2 : ℝ) ≤ 0)]; norm_num) (by rw [abs_of_nonpos (by norm_num : (-1/2 : ℝ) ≤ 0)]; norm_num)
def cx₂ : R3 ≃ₜ R3 := xStraight 70 80 110 10 (1/3) (1/3) (by norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/3 : ℝ))]; norm_num) (by rw [abs_of_nonneg (by norm_num : 0 ≤ (1/3 : ℝ))]; norm_num)
def cy : R3 ≃ₜ R3 := yStraight 100 120 40 5 (2/5) (-1/5) (by norm_num) (by rw [abs_of_nonpos (by norm_num : (-1/5 : ℝ) ≤ 0)]; norm_num) (by rw [abs_of_nonpos (by norm_num : (-1/5 : ℝ) ≤ 0)]; norm_num)

def straightA : R3 ≃ₜ R3 := ax.trans ay
def straightC : R3 ≃ₜ R3 := cx₁.trans (cx₂.trans cy)

theorem A_zero (x y : ℝ) : straightA (x,y,0) = (x,y,0) := by
  have hx : ax (x,y,0) = (x,y,0) := by
    unfold ax
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hy : ay (x,y,0) = (x,y,0) := by
    unfold ay
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [straightA,Homeomorph.trans_apply,hx,hy]

theorem C_zero (x y : ℝ) : straightC (x,y,0) = (x,y,0) := by
  have hx₁ : cx₁ (x,y,0) = (x,y,0) := by
    unfold cx₁
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hx₂ : cx₂ (x,y,0) = (x,y,0) := by
    unfold cx₂
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hy : cy (x,y,0) = (x,y,0) := by
    unfold cy
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [straightC,Homeomorph.trans_apply,hx₁,hx₂,hy]

theorem A_lateral {x y s : ℝ} (h : x ≤ 20 ∨ 40 ≤ x ∨ y ≤ 80 ∨ 210 ≤ y) :
    straightA (x,y,s) = (x,y,s) := by
  have hx : ax (x,y,s) = (x,y,s) := by
    unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  have hy : ay (x,y,s) = (x,y,s) := by
    unfold ay
    apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  simp only [straightA,Homeomorph.trans_apply,hx,hy]

theorem C_lateral {x y s : ℝ} (h : x ≤ 30 ∨ 80 ≤ x ∨ y ≤ 100 ∨ 120 ≤ y) :
    straightC (x,y,s) = (x,y,s) := by
  have hx₁ : cx₁ (x,y,s) = (x,y,s) := by
    unfold cx₁
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    rcases h with h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  have hx₂ : cx₂ (x,y,s) = (x,y,s) := by
    unfold cx₂
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    rcases h with h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  have hy : cy (x,y,s) = (x,y,s) := by
    unfold cy
    apply yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  simp only [straightC,Homeomorph.trans_apply,hx₁,hx₂,hy]

theorem A0_straight (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    straightA (flatten gridA (atR (start panelA edgeA0) (finish panelA edgeA0) (paramA0 s))) =
      (30,200,s) := by
  rw [flatA0 s hs ht]
  have hx : ax (30+5*s,200,s) = (30,200,s) := by
    unfold ax
    apply xStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ hs ht
    · ring
    · norm_num
  have hy : ay (30,200,s) = (30,200,s) := by
    unfold ay
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl (by norm_num)))
  simp only [straightA,Homeomorph.trans_apply,hx,hy]

theorem A1_straight (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    straightA (flatten gridA (atR (start panelA edgeA1) (finish panelA edgeA1) (paramA1 s))) =
      (30,2200/23,s) := by
  rw [flatA1 s hs ht]
  have hx : ax (30,2200/23+240*s/23,s) = (30,2200/23+240*s/23,s) := by
    unfold ax
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inl (by linarith))))
  have hy : ay (30,2200/23+240*s/23,s) = (30,2200/23,s) := by
    unfold ay
    apply yStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ hs ht
    · ring
    · norm_num
  simp only [straightA,Homeomorph.trans_apply,hx,hy]

theorem C0_straight (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    straightC (flatten gridC (atR (start panelC edgeC0) (finish panelC edgeC0) (paramC0 s))) =
      (40,108,s) := by
  rw [flatC0 s hs ht]
  have hx₁ : cx₁ (40,108-4*s,s) = (40,108-4*s,s) := by
    unfold cx₁
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inl (by norm_num))
  have hx₂ : cx₂ (40,108-4*s,s) = (40,108-4*s,s) := by
    unfold cx₂
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inl (by norm_num))
  have hy : cy (40,108-4*s,s) = (40,108,s) := by
    unfold cy
    apply yStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ hs ht
    · ring
    · norm_num
  simp only [straightC,Homeomorph.trans_apply,hx₁,hx₂,hy]

theorem C1_straight (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    straightC (flatten gridC (atR (start panelC edgeC1) (finish panelC edgeC1) (paramC1 s))) =
      (55,110,s) := by
  rw [flatC1 s hs ht]
  have hx₁ : cx₁ (55-5*s,110,s) = (55,110,s) := by
    unfold cx₁
    apply xStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ hs ht
    · ring
    · norm_num
  have hx₂ : cx₂ (55,110,s) = (55,110,s) := by
    unfold cx₂
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inl (by norm_num))
  have hy : cy (55,110,s) = (55,110,s) := by
    unfold cy
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
  simp only [straightC,Homeomorph.trans_apply,hx₁,hx₂,hy]

theorem C2_straight (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    straightC (flatten gridC (atR (start panelC edgeC2) (finish panelC edgeC2) (paramC2 s))) =
      (220/3,110,s) := by
  rw [flatC2 s hs ht]
  have hx₁ : cx₁ (220/3+10*s/3,110,s) = (220/3+10*s/3,110,s) := by
    unfold cx₁
    exact xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inl (by linarith)))
  have hx₂ : cx₂ (220/3+10*s/3,110,s) = (220/3,110,s) := by
    unfold cx₂
    apply xStraight_at _ _ _ _ _ _ _ _ _ rfl _ _ hs ht
    · ring
    · norm_num
  have hy : cy (220/3,110,s) = (220/3,110,s) := by
    unfold cy
    exact yStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num) (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
  simp only [straightC,Homeomorph.trans_apply,hx₁,hx₂,hy]

theorem A_height (p : R3) : (straightA p).2.2 = p.2.2 := by rfl
theorem C_height (p : R3) : (straightC p).2.2 = p.2.2 := by rfl

#print axioms xStraight
#print axioms xStraight_at
#print axioms xStraight_fixed
#print axioms straightA
#print axioms straightC
#print axioms A_zero
#print axioms C_zero
#print axioms A_lateral
#print axioms C_lateral
#print axioms A0_straight
#print axioms A1_straight
#print axioms C0_straight
#print axioms C1_straight
#print axioms C2_straight
#print axioms A_height
#print axioms C_height
end KnotGeometry.CollarStraightening
