import KnotGeometry.DetourRectangle

/-! Explicit motion of the attaching edge across the detour rectangle.
The endpoint is the other three sides, traversed in order. At every
intermediate time the moving arc is injective, its endpoints are fixed,
and at positive time its interior misses the original attaching edge.
The resulting relative arc isotopy is independent of any ambient
neighbourhood assumption. -/
noncomputable section
namespace KnotGeometry.DetourArc
open Set PolygonCycle DetourDisk
open scoped Topology

def xAt (t : Time) : ℝ := max (1-3*t.val) (max 0 (3*t.val-2))
def yAt (t : Time) : ℝ := max 0 (min 1 (3*t.val-1))

theorem x_bounds (t : Time) : 0≤xAt t ∧ xAt t≤1 := by
  unfold xAt
  exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
    max_le (by linarith [t.property.1]) (max_le (by norm_num) (by linarith [t.property.2]))⟩

theorem y_bounds (t : Time) : 0≤yAt t ∧ yAt t≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem x_continuous : Continuous xAt := by unfold xAt; fun_prop
theorem y_continuous : Continuous yAt := by unfold yAt; fun_prop

theorem x_left (t : Time) (ht : t.val≤1/3) : xAt t=1-3*t.val := by
  unfold xAt
  rw [max_eq_left (by linarith : 3*t.val-2≤0),
    max_eq_left (by linarith)]

theorem x_right (t : Time) (ht : 2/3≤t.val) : xAt t=3*t.val-2 := by
  unfold xAt
  rw [max_eq_right (by linarith : 0≤3*t.val-2),
    max_eq_right (by linarith)]

theorem x_middle (t : Time) (h₀ : 1/3≤t.val) (h₁ : t.val≤2/3) : xAt t=0 := by
  unfold xAt
  rw [max_eq_left (by linarith : 3*t.val-2≤0),max_eq_right (by linarith)]

theorem y_left (t : Time) (ht : t.val≤1/3) : yAt t=0 := by
  unfold yAt
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem y_right (t : Time) (ht : 2/3≤t.val) : yAt t=1 := by
  unfold yAt
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem y_middle (t : Time) (h₀ : 1/3≤t.val) (h₁ : t.val≤2/3) : yAt t=3*t.val-1 := by
  unfold yAt
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

theorem y_mono (t u : Time) (h : t.val≤u.val) : yAt t≤yAt u := by
  unfold yAt
  exact max_le_max_left _ (min_le_min_left _ (by linarith))

theorem y_pos (t : Time) (h : 1/3<t.val) : 0<yAt t := by
  unfold yAt
  exact (lt_min (by norm_num) (by linarith)).trans_le (le_max_right _ _)

theorem y_lt_one (t : Time) (h : t.val<2/3) : yAt t<1 := by
  unfold yAt
  exact max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))

theorem y_strict_between (t u : Time) (h : t.val<u.val)
    (ht : t.val<2/3) (hu : 1/3<u.val) : yAt t<yAt u := by
  by_cases ht' : t.val≤1/3
  · rw [y_left t ht']
    exact y_pos u hu
  by_cases hu' : 2/3≤u.val
  · rw [y_right u hu']
    exact y_lt_one t ht
  rw [y_middle t (le_of_not_ge ht') ht.le,
    y_middle u hu.le (le_of_not_ge hu')]
  linarith

def alternate (t : Time) : Rectangle :=
  (⟨xAt t,x_bounds t⟩,⟨yAt t,y_bounds t⟩)

theorem alternate_continuous : Continuous alternate :=
  (x_continuous.subtype_mk _).prodMk (y_continuous.subtype_mk _)

theorem alternate_zero : alternate zeroTime=(oneTime,zeroTime) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [alternate,xAt,yAt,zeroTime,oneTime]

theorem alternate_one : alternate oneTime=(oneTime,oneTime) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [alternate,xAt,yAt,zeroTime,oneTime]

theorem alternate_interior (t : Time) (ht : 0<t.val ∧ t.val<1) :
    (alternate t).1.val<1 := by
  change xAt t<1
  unfold xAt
  exact max_lt (by linarith [ht.1]) (max_lt (by norm_num) (by linarith [ht.2]))

theorem alternate_ne_of_lt (t u : Time) (h : t.val<u.val) :
    alternate t≠alternate u := by
  intro he
  have hx : xAt t=xAt u := congrArg (fun p : Rectangle => p.1.val) he
  have hy : yAt t=yAt u := congrArg (fun p : Rectangle => p.2.val) he
  by_cases hu : u.val≤1/3
  · rw [x_left t (h.le.trans hu),x_left u hu] at hx
    linarith
  by_cases ht : 2/3≤t.val
  · rw [x_right t ht,x_right u (ht.trans h.le)] at hx
    linarith
  exact (ne_of_lt (y_strict_between t u h (lt_of_not_ge ht) (lt_of_not_ge hu))) hy

theorem alternate_injective : Function.Injective alternate := by
  intro t u h
  rcases lt_trichotomy t.val u.val with hlt|he|hgt
  · exact (alternate_ne_of_lt t u hlt h).elim
  · exact Subtype.ext he
  · exact (alternate_ne_of_lt u t hgt h.symm).elim

def moveX (s t : Time) : ℝ := (1-s.val)+s.val*xAt t
def moveY (s t : Time) : ℝ := (1-s.val)*t.val+s.val*yAt t

theorem mix_bounds (s : Time) (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) :
    0≤(1-s.val)*a+s.val*b ∧ (1-s.val)*a+s.val*b≤1 := by
  have h := sub_nonneg.mpr s.property.2
  have hs := s.property.1
  refine ⟨add_nonneg (mul_nonneg h ha.1) (mul_nonneg hs hb.1),?_⟩
  have h₀ := mul_le_mul_of_nonneg_left ha.2 h
  have h₁ := mul_le_mul_of_nonneg_left hb.2 hs
  linarith

def motion (s t : Time) : Rectangle :=
  (⟨moveX s t,by
    have h := mix_bounds s 1 (xAt t) (by norm_num) (x_bounds t)
    simpa [moveX] using h⟩,
   ⟨moveY s t,mix_bounds s t.val (yAt t) t.property (y_bounds t)⟩)

theorem motion_joint : Continuous (fun p : Time × Time => motion p.1 p.2) := by
  have hs : Continuous (fun p : Time × Time => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : Time × Time => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hx := x_continuous.comp (continuous_snd : Continuous (Prod.snd : Time × Time → Time))
  have hy := y_continuous.comp (continuous_snd : Continuous (Prod.snd : Time × Time → Time))
  exact (((continuous_const.sub hs).add (hs.mul hx)).subtype_mk _).prodMk
    ((((continuous_const.sub hs).mul ht).add (hs.mul hy)).subtype_mk _)

theorem motion_start (t : Time) : motion zeroTime t=(oneTime,t) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [motion,moveX,moveY,zeroTime,oneTime]

theorem motion_end (t : Time) : motion oneTime t=alternate t := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [motion,moveX,moveY,alternate,oneTime]

theorem motion_zero (s : Time) : motion s zeroTime=(oneTime,zeroTime) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    norm_num [motion,moveX,moveY,xAt,yAt,zeroTime,oneTime] <;> ring

theorem motion_one (s : Time) : motion s oneTime=(oneTime,oneTime) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    norm_num [motion,moveX,moveY,xAt,yAt,zeroTime,oneTime] <;> ring

theorem motionY_strict (s : Time) (hs : s.val<1) (t u : Time) (h : t.val<u.val) :
    moveY s t<moveY s u := by
  unfold moveY
  have h₀ := mul_pos (sub_pos.mpr hs) (sub_pos.mpr h)
  have h₁ := mul_nonneg s.property.1 (sub_nonneg.mpr (y_mono t u h.le))
  nlinarith

theorem motion_injective (s : Time) : Function.Injective (motion s) := by
  rcases lt_or_eq_of_le s.property.2 with hs|hs
  · intro t u h
    have hy : moveY s t=moveY s u := congrArg (fun p : Rectangle => p.2.val) h
    rcases lt_trichotomy t.val u.val with hlt|he|hgt
    · exact (ne_of_lt (motionY_strict s hs t u hlt) hy).elim
    · exact Subtype.ext he
    · exact (ne_of_lt (motionY_strict s hs u t hgt) hy.symm).elim
  · have he : s=oneTime := Subtype.ext hs
    subst s
    intro t u h
    rw [motion_end,motion_end] at h
    exact alternate_injective h

theorem motion_interior (s t : Time) (hs : 0<s.val) (ht : 0<t.val ∧ t.val<1) :
    (motion s t).1.val<1 := by
  have hx := alternate_interior t ht
  change xAt t<1 at hx
  change (1-s.val)+s.val*xAt t<1
  nlinarith [mul_pos hs (sub_pos.mpr hx)]

#print axioms alternate_continuous
#print axioms alternate_zero
#print axioms alternate_one
#print axioms alternate_injective
#print axioms alternate_interior
#print axioms motion_joint
#print axioms motion_start
#print axioms motion_end
#print axioms motion_zero
#print axioms motion_one
#print axioms motion_injective
#print axioms motion_interior
end KnotGeometry.DetourArc
