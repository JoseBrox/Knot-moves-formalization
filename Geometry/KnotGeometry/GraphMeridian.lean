import KnotGeometry.SourcePassages
import KnotGeometry.Figure2Realizations
import KnotGeometry.FramingWinding

/-!
An actual circle-valued meridional character of the complement of a
graph rectangle boundary. The character is supported in a shrinking
bicollar, so it remains continuous at every nonremoved point. Its
phase on the three certified red passages is computed exactly.
It is not defined by the signed crossing sum.
-/
noncomputable section
namespace KnotGeometry.GraphMeridian
open Set PolygonRealization GraphDisks PanelDisks MarkedDiskCollars
open Figure2Realizations SourcePassages
open scoped BigOperators

abbrev unitExp (a : ℝ) : Circle := Circle.exp a

/-- A signed margin from the rectangle's boundary, capped at one.
    It is zero precisely on the projected boundary. -/
def margin (g : Rectangle) (p : R3) : ℝ :=
  min 1 (min (p.1-(g.xmin : ℝ)) (min ((g.xmax : ℝ)-p.1)
    (min (p.2.1-(g.ymin : ℝ)) ((g.ymax : ℝ)-p.2.1))))

theorem margin_continuous (g : Rectangle) : Continuous (margin g) := by
  unfold margin
  fun_prop

theorem margin_le_one (g : Rectangle) (p : R3) : margin g p ≤ 1 :=
  min_le_left _ _

theorem margin_nonneg (g : Rectangle) (p : R3) :
    0 ≤ margin g p ↔ g.insideR p := by
  simp [margin,le_min_iff,Rectangle.insideR,sub_nonneg]

theorem margin_pos (g : Rectangle) (p : R3) :
    0 < margin g p ↔ g.innerR p := by
  simp [margin,lt_min_iff,Rectangle.innerR,sub_pos]

theorem margin_zero_boundary (g : Rectangle) (p : R3) (h : margin g p = 0) :
    g.insideR p ∧
      (p.1=(g.xmin : ℝ) ∨ p.1=(g.xmax : ℝ) ∨
        p.2.1=(g.ymin : ℝ) ∨ p.2.1=(g.ymax : ℝ)) := by
  have hi := (margin_nonneg g p).mp h.ge
  refine ⟨hi,?_⟩
  by_contra hh
  push_neg at hh
  have hp : g.innerR p :=
    ⟨lt_of_le_of_ne hi.1 hh.1.symm,lt_of_le_of_ne hi.2.1 hh.2.1,
      lt_of_le_of_ne hi.2.2.1 hh.2.2.1.symm,lt_of_le_of_ne hi.2.2.2 hh.2.2.2⟩
  have hm := (margin_pos g p).mpr hp
  linarith

theorem margin_flat (g : Rectangle) (p : R3) :
    margin g (flatten g p) = margin g p := rfl

abbrev FlatComplement (g : Rectangle) :=
  {p : R3 // ¬ (margin g p = 0 ∧ p.2.2 = 0)}

abbrev GraphComplement (g : Rectangle) :=
  {p : R3 // ¬ perimeter g p}

def flatPoint (g : Rectangle) (p : GraphComplement g) : FlatComplement g :=
  ⟨flatten g p.val,by
    rintro ⟨hm,hz⟩
    have he := margin_zero_boundary g p.val hm
    exact p.property ⟨⟨he.1,hz⟩,he.2⟩⟩

def denom (g : Rectangle) (p : R3) : ℝ :=
  max |margin g p| |10*p.2.2|

theorem denom_pos (g : Rectangle) (p : FlatComplement g) :
    0 < denom g p.val := by
  by_contra h
  have hle : denom g p.val ≤ 0 := le_of_not_gt h
  have hm : |margin g p.val| ≤ 0 := (le_max_left _ _).trans hle
  have hs : |10*p.val.2.2| ≤ 0 := (le_max_right _ _).trans hle
  obtain ⟨hm1,hm2⟩ := abs_le.mp hm
  obtain ⟨hs1,hs2⟩ := abs_le.mp hs
  exact p.property ⟨by linarith,by linarith⟩

/-- The angular coordinate makes one negative turn as flattened
    height rises through the positive-margin collar. -/
def arg (g : Rectangle) (p : R3) : ℝ :=
  -Real.pi*(1+(10*p.2.2)/denom g p)

theorem arg_continuous (g : Rectangle) :
    Continuous (fun p : FlatComplement g => arg g p.val) := by
  have hm : Continuous (fun p : FlatComplement g => margin g p.val) :=
    (margin_continuous g).comp continuous_subtype_val
  have hs : Continuous (fun p : FlatComplement g => 10*p.val.2.2) :=
    continuous_const.mul (continuous_subtype_val.snd.snd)
  have hd : Continuous (fun p : FlatComplement g => denom g p.val) :=
    hm.abs.max hs.abs
  exact continuous_const.mul (continuous_const.add
    (hs.div hd (fun p => (denom_pos g p).ne')))

def flatPhase (g : Rectangle) (p : R3) : Circle :=
  if 0 ≤ margin g p then unitExp (arg g p) else 1

/-- Beyond the variable-height collar, the phase is exactly one, on
    either side. No limit at the deleted curve is required. -/
theorem arg_off (g : Rectangle) (p : R3)
    (hs : p.2.2 ≠ 0) (hm : |margin g p| ≤ |10*p.2.2|) :
    unitExp (arg g p) = 1 := by
  have hd : denom g p = |10*p.2.2| := max_eq_right hm
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have hh : 10*p.2.2 < 0 := by linarith
    have he : (10*p.2.2)/denom g p = -1 := by
      rw [hd,abs_of_neg hh]
      field_simp [ne_of_lt hh]
    rw [arg,he]
    simp [unitExp]
  · have hh : 0 < 10*p.2.2 := by linarith
    have he : (10*p.2.2)/denom g p = 1 := by
      rw [hd,abs_of_pos hh,div_self (ne_of_gt hh)]
    rw [arg,he,show -Real.pi*(1+1) = -(2*Real.pi) by ring]
    simp [unitExp,Circle.exp_neg,Circle.exp_two_pi]

theorem flatPhase_continuous (g : Rectangle) :
    Continuous (fun p : FlatComplement g => flatPhase g p.val) := by
  let S : Set (FlatComplement g) := {p | 0 ≤ margin g p.val}
  let T : Set (FlatComplement g) := {p | margin g p.val ≤ 0}
  have hm := (margin_continuous g).comp
    (continuous_subtype_val : Continuous (Subtype.val : FlatComplement g → R3))
  have hs : IsClosed S := isClosed_le continuous_const hm
  have ht : IsClosed T := isClosed_le hm continuous_const
  have hc : Continuous (fun p : FlatComplement g => unitExp (arg g p.val)) :=
    Circle.exp.continuous.comp (arg_continuous g)
  have hS : ContinuousOn (fun p : FlatComplement g => flatPhase g p.val) S := by
    apply hc.continuousOn.congr
    intro p hp
    change 0 ≤ margin g p.val at hp
    simp [flatPhase,hp]
  have hT : ContinuousOn (fun p : FlatComplement g => flatPhase g p.val) T := by
    apply (continuous_const : Continuous (fun _ : FlatComplement g => (1 : Circle))).continuousOn.congr
    intro p hp
    change margin g p.val ≤ 0 at hp
    by_cases h : 0 ≤ margin g p.val
    · have he := le_antisymm hp h
      have hz : p.val.2.2 ≠ 0 := fun h0 => p.property ⟨he,h0⟩
      change flatPhase g p.val = (1 : Circle)
      unfold flatPhase
      rw [if_pos h]
      exact arg_off g p.val hz (by rw [he,abs_zero]; exact abs_nonneg _)
    · simp [flatPhase,h]
  have hu : S ∪ T = univ := by
    ext p
    change (0 ≤ margin g p.val ∨ margin g p.val ≤ 0) ↔ True
    exact iff_true_intro (le_total _ _)
  have hh := hS.union_isClosed hs ht hT
  rw [hu] at hh
  exact continuous_iff_continuousAt.mpr fun x =>
    (hh x (Set.mem_univ x)).continuousAt Filter.univ_mem

def graphPhase (g : Rectangle) (p : GraphComplement g) : Circle :=
  flatPhase g (flatten g p.val)

theorem graphPhase_continuous (g : Rectangle) : Continuous (graphPhase g) := by
  have hf : Continuous (flatPoint g) :=
    ((flatten g).continuous.comp continuous_subtype_val).subtype_mk _
  exact (flatPhase_continuous g).comp hf

theorem flatPhase_outside (g : Rectangle) (p : R3)
    (h : ¬ (g.insideR p ∧ -(1/10 : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ 1/10)) :
    flatPhase g p = 1 := by
  by_cases hm : 0 ≤ margin g p
  · have hin := (margin_nonneg g p).mp hm
    have hs : p.2.2 < -(1/10 : ℝ) ∨ 1/10 < p.2.2 := by
      by_contra hn
      push_neg at hn
      exact h ⟨hin,hn.1,hn.2⟩
    have hs' : 1 < |10*p.2.2| := by
      rcases hs with hs | hs
      · have hb := neg_le_abs (10*p.2.2)
        linarith
      · have hb := le_abs_self (10*p.2.2)
        linarith
    have hz : p.2.2 ≠ 0 := by
      intro he
      simp [he] at hs'
      linarith
    rw [flatPhase,if_pos hm]
    apply arg_off g p hz
    rw [abs_of_nonneg hm]
    exact (margin_le_one g p).trans hs'.le
  · simp [flatPhase,hm]

theorem graphPhase_outside (g : Rectangle) (p : GraphComplement g)
    (h : ¬ InSlab g width p.val) : graphPhase g p = 1 := by
  apply flatPhase_outside
  change ¬ (g.insideR p.val ∧ -(1/10 : ℝ) ≤ g.diffR p.val ∧
    g.diffR p.val ≤ 1/10)
  simpa [InSlab,width] using h

theorem flatPhase_inside (g : Rectangle) (x y s : ℝ)
    (hm : margin g (x,y,s) = 1) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatPhase g (x,y,s) = unitExp (-Real.pi*(1+10*s)) := by
  have hnon : 0 ≤ margin g (x,y,s) := by rw [hm]; norm_num
  have hab : |10*s| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [flatPhase,if_pos hnon,arg,denom,hm]
  change unitExp (-Real.pi*(1+(10*s)/max |(1 : ℝ)| |10*s|)) = _
  rw [abs_one,max_eq_left hab,div_one]

/-! Application to the actual red component and black source polygon. -/
open PolygonCycle
def blackIndex : Component panelC := ⟨0,by decide⟩
abbrev BlackDomain := Domain (panelC.get blackIndex).n
abbrev BlackEdge := Edge (panelC.get blackIndex).n

def blackCut (q : BlackDomain) : GraphComplement gridC :=
  ⟨linkMap panelC ⟨blackIndex,q⟩,by
    intro h
    obtain ⟨p,hp,he⟩ := (panelC_disk_boundary _).mp h
    have hh := linkMap_injective panelC panelC_realized.good he
    have hval := congrArg (fun p : Parameter panelC => p.1.val) hh
    change p.1.val = 0 at hval
    omega⟩

def blackCharacter (q : BlackDomain) : Circle := graphPhase gridC (blackCut q)

theorem blackCharacter_continuous : Continuous blackCharacter :=
  (graphPhase_continuous gridC).comp
    (((continuous_linkMap panelC).comp continuous_sigmaMk).subtype_mk _)

/-- Saturated progress, in the global polygon parameter. -/
def advance (l h u : ℝ) : ℝ := DiskTwistRealization.clip ((u-l)/(h-l))

theorem advance_zero {l h u : ℝ} (hh : l < h) (hu : u ≤ l) : advance l h u = 0 :=
  DiskTwistRealization.clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_pos.mpr hh).le)

theorem advance_one {l h u : ℝ} (hh : l < h) (hu : h ≤ u) : advance l h u = 1 :=
  DiskTwistRealization.clip_one ((le_div_iff₀ (sub_pos.mpr hh)).2 (by linarith))

theorem advance_self {l h u : ℝ} (hh : l < h) (hl : l ≤ u) (hu : u ≤ h) :
    advance l h u = (u-l)/(h-l) :=
  DiskTwistRealization.clip_self (div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hh).le)
    ((div_le_one (sub_pos.mpr hh)).2 (by linarith))

def progress0 (u : ℝ) := advance (58+19/50) (58+21/50) u
def progress1 (u : ℝ) := advance (33+9/20) (33+11/20) u
def progress2 (u : ℝ) := advance (67+3/10) (67+11/30) u

def phase0 (u : ℝ) : Circle := unitExp (2*Real.pi*progress0 u)
def phase1 (u : ℝ) : Circle := unitExp (-(2*Real.pi*progress1 u))
def phase2 (u : ℝ) : Circle := unitExp (-(2*Real.pi*progress2 u))
def totalAngle (u : ℝ) : ℝ :=
  2*Real.pi*(progress0 u-progress1 u-progress2 u)

theorem total_phase (u : ℝ) :
    unitExp (totalAngle u) = phase0 u*phase1 u*phase2 u := by
  have he : totalAngle u = (2*Real.pi*progress0 u)+(-(2*Real.pi*progress1 u))+
      (-(2*Real.pi*progress2 u)) := by unfold totalAngle; ring
  rw [he,phase0,phase1,phase2]
  exact (Circle.exp_add _ _).trans (congrArg (fun x : Circle => x*unitExp _) (Circle.exp_add _ _))

/-- If this edge is not the distinguished edge, its whole parameter
    interval contributes the identity phase. -/
theorem progress_off (i j : ℕ) (t : Time) (l h : ℝ)
    (hl : 0 ≤ l) (hh : h ≤ 1) (hlt : l < h) (hne : i ≠ j) :
    advance ((j : ℝ)+l) ((j : ℝ)+h) ((i : ℝ)+t.val) = 0 ∨
    advance ((j : ℝ)+l) ((j : ℝ)+h) ((i : ℝ)+t.val) = 1 := by
  rcases lt_or_gt_of_ne hne with hij | hij
  · left
    apply advance_zero (by linarith)
    have h' : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith [t.property.2]
  · right
    apply advance_one (by linarith)
    have h' : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith [t.property.1]

theorem phase0_off (i : ℕ) (t : Time) (h : i ≠ 58) :
    phase0 ((i : ℝ)+t.val) = 1 := by
  rcases progress_off i 58 t (19/50) (21/50) (by norm_num) (by norm_num) (by norm_num) h with he | he
  · have hh : progress0 ((i : ℝ)+t.val) = 0 := by
      simpa only [progress0, Nat.cast_ofNat] using he
    simp [phase0,hh,unitExp]
  · have hh : progress0 ((i : ℝ)+t.val) = 1 := by
      simpa only [progress0, Nat.cast_ofNat] using he
    simp [phase0,hh,unitExp,Circle.exp_two_pi]

theorem phase1_off (i : ℕ) (t : Time) (h : i ≠ 33) :
    phase1 ((i : ℝ)+t.val) = 1 := by
  rcases progress_off i 33 t (9/20) (11/20) (by norm_num) (by norm_num) (by norm_num) h with he | he
  · have hh : progress1 ((i : ℝ)+t.val) = 0 := by
      simpa only [progress1, Nat.cast_ofNat] using he
    simp [phase1,hh,unitExp]
  · have hh : progress1 ((i : ℝ)+t.val) = 1 := by
      simpa only [progress1, Nat.cast_ofNat] using he
    simp [phase1,hh,unitExp,Circle.exp_neg,Circle.exp_two_pi]

theorem phase2_off (i : ℕ) (t : Time) (h : i ≠ 67) :
    phase2 ((i : ℝ)+t.val) = 1 := by
  rcases progress_off i 67 t (3/10) (11/30) (by norm_num) (by norm_num) (by norm_num) h with he | he
  · have hh : progress2 ((i : ℝ)+t.val) = 0 := by
      simpa only [progress2, Nat.cast_ofNat] using he
    simp [phase2,hh,unitExp]
  · have hh : progress2 ((i : ℝ)+t.val) = 1 := by
      simpa only [progress2, Nat.cast_ofNat] using he
    simp [phase2,hh,unitExp,Circle.exp_neg,Circle.exp_two_pi]

theorem phase0_passage (t : Time) :
    blackCharacter (sample (⟨58,by decide⟩ : BlackEdge) t) = phase0 (58+t.val) := by
  let q := sample (⟨58,by decide⟩ : BlackEdge) t
  change graphPhase gridC (blackCut q) = _
  by_cases h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC0 t))
  · obtain ⟨s,hs,ht,he⟩ := (trimC0 t).mp h
    have hf : flatten gridC (blackCut q).val = (40,108-4*s,s) := by
      change flatten gridC (atR (start panelC edgeC0) (finish panelC edgeC0) t.val) = _
      rw [he]
      exact flatC0 s hs ht
    have hm : margin gridC (40,108-4*s,s) = 1 := by
      apply le_antisymm (margin_le_one _ _)
      norm_num [margin,gridC,le_min_iff] <;> (repeat' constructor) <;> linarith
    rw [graphPhase,hf,flatPhase_inside _ _ _ _ hm hs ht,phase0,progress0,he]
    have ha : 58+(19/50 : ℝ) ≤ 58+paramC0 s := by unfold paramC0; linarith
    have hb : 58+paramC0 s ≤ 58+(21/50 : ℝ) := by unfold paramC0; linarith
    rw [advance_self (by norm_num) ha hb]
    have hangle : -Real.pi*(1+10*s) =
        2*Real.pi*((58+paramC0 s-(58+19/50))/(58+21/50-(58+19/50)))-2*Real.pi := by
      unfold paramC0
      ring
    rw [hangle]
    exact Circle.exp_sub_two_pi _
  · have h' : ¬ InSlab gridC width (blackCut q).val := h
    rw [graphPhase_outside _ _ h',phase0,progress0]
    have hband := panelC_collar edgeC0 (by decide) t
    have hn : ¬ ((19/50 : ℝ) ≤ t.val ∧ t.val ≤ 21/50) := by
      intro hb
      have he : expectedBandC edgeC0.1.val edgeC0.2.val = [(19/50,21/50)] := by decide +kernel
      rw [he] at hband
      simp only [List.mem_singleton,exists_eq_left] at hband
      exact h (hband.mpr (by norm_num; exact hb))
    push_neg at hn
    by_cases hlo : t.val < 19/50
    · rw [advance_zero (by norm_num) (by linarith)]
      simp [unitExp]
    · rw [advance_one (by norm_num) (by linarith [hn (le_of_not_gt hlo)])]
      simp [unitExp,Circle.exp_two_pi]

theorem phase1_passage (t : Time) :
    blackCharacter (sample (⟨33,by decide⟩ : BlackEdge) t) = phase1 (33+t.val) := by
  let q := sample (⟨33,by decide⟩ : BlackEdge) t
  change graphPhase gridC (blackCut q) = _
  by_cases h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC1 t))
  · obtain ⟨s,hs,ht,he⟩ := (trimC1 t).mp h
    have hf : flatten gridC (blackCut q).val = (55-5*s,110,s) := by
      change flatten gridC (atR (start panelC edgeC1) (finish panelC edgeC1) t.val) = _
      rw [he]
      exact flatC1 s hs ht
    have hm : margin gridC (55-5*s,110,s) = 1 := by
      apply le_antisymm (margin_le_one _ _)
      norm_num [margin,gridC,le_min_iff] <;> (repeat' constructor) <;> linarith
    rw [graphPhase,hf,flatPhase_inside _ _ _ _ hm hs ht,phase1,progress1,he]
    have ha : 33+(9/20 : ℝ) ≤ 33+paramC1 s := by unfold paramC1; linarith
    have hb : 33+paramC1 s ≤ 33+(11/20 : ℝ) := by unfold paramC1; linarith
    rw [advance_self (by norm_num) ha hb]
    congr 1
    unfold paramC1
    ring
  · have h' : ¬ InSlab gridC width (blackCut q).val := h
    rw [graphPhase_outside _ _ h',phase1,progress1]
    have hband := panelC_collar edgeC1 (by decide) t
    have hn : ¬ ((9/20 : ℝ) ≤ t.val ∧ t.val ≤ 11/20) := by
      intro hb
      have he : expectedBandC edgeC1.1.val edgeC1.2.val = [(9/20,11/20)] := by decide +kernel
      rw [he] at hband
      simp only [List.mem_singleton,exists_eq_left] at hband
      exact h (hband.mpr (by norm_num; exact hb))
    push_neg at hn
    by_cases hlo : t.val < 9/20
    · rw [advance_zero (by norm_num) (by linarith)]
      simp [unitExp]
    · rw [advance_one (by norm_num) (by linarith [hn (le_of_not_gt hlo)])]
      simp [unitExp,Circle.exp_neg,Circle.exp_two_pi]

theorem phase2_passage (t : Time) :
    blackCharacter (sample (⟨67,by decide⟩ : BlackEdge) t) = phase2 (67+t.val) := by
  let q := sample (⟨67,by decide⟩ : BlackEdge) t
  change graphPhase gridC (blackCut q) = _
  by_cases h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC2 t))
  · obtain ⟨s,hs,ht,he⟩ := (trimC2 t).mp h
    have hf : flatten gridC (blackCut q).val = (220/3+10*s/3,110,s) := by
      change flatten gridC (atR (start panelC edgeC2) (finish panelC edgeC2) t.val) = _
      rw [he]
      exact flatC2 s hs ht
    have hm : margin gridC (220/3+10*s/3,110,s) = 1 := by
      apply le_antisymm (margin_le_one _ _)
      norm_num [margin,gridC,le_min_iff] <;> (repeat' constructor) <;> linarith
    rw [graphPhase,hf,flatPhase_inside _ _ _ _ hm hs ht,phase2,progress2,he]
    have ha : 67+(3/10 : ℝ) ≤ 67+paramC2 s := by unfold paramC2; linarith
    have hb : 67+paramC2 s ≤ 67+(11/30 : ℝ) := by unfold paramC2; linarith
    rw [advance_self (by norm_num) ha hb]
    congr 1
    unfold paramC2
    ring
  · have h' : ¬ InSlab gridC width (blackCut q).val := h
    rw [graphPhase_outside _ _ h',phase2,progress2]
    have hband := panelC_collar edgeC2 (by decide) t
    have hn : ¬ ((3/10 : ℝ) ≤ t.val ∧ t.val ≤ 11/30) := by
      intro hb
      have he : expectedBandC edgeC2.1.val edgeC2.2.val = [(3/10,11/30)] := by decide +kernel
      rw [he] at hband
      simp only [List.mem_singleton,exists_eq_left] at hband
      exact h (hband.mpr (by norm_num; exact hb))
    push_neg at hn
    by_cases hlo : t.val < 3/10
    · rw [advance_zero (by norm_num) (by linarith)]
      simp [unitExp]
    · rw [advance_one (by norm_num) (by linarith [hn (le_of_not_gt hlo)])]
      simp [unitExp,Circle.exp_neg,Circle.exp_two_pi]

theorem black_other (i : BlackEdge) (t : Time)
    (h0 : i.val ≠ 58) (h1 : i.val ≠ 33) (h2 : i.val ≠ 67) :
    blackCharacter (sample i t) = 1 := by
  let e : E panelC := ⟨blackIndex,i⟩
  apply graphPhase_outside
  change ¬ InSlab gridC width (linkMap panelC (sampleLink panelC e t))
  rw [panelC_collar e (by change blackIndex.val ≠ 1; decide)]
  have he : expectedBandC e.1.val e.2.val = [] := by
    simp [expectedBandC,e,blackIndex,h0,h1,h2]
  rw [he]
  simp

/-- A single continuous real lift on the full traversal of the actual
    polygon parameter. All edges, not just the puncture samples, are
    covered by this identity. -/
theorem black_character_lift (i : BlackEdge) (t : Time) :
    blackCharacter (sample i t) = unitExp (totalAngle (timeCoord i t)) := by
  rw [total_phase]
  by_cases h0 : i.val = 58
  · have hi : i = ⟨58,by decide⟩ := Fin.ext h0
    subst i
    change _ = phase0 (58+t.val)*phase1 (58+t.val)*phase2 (58+t.val)
    have hh1 := phase1_off 58 t (by decide)
    have hh2 := phase2_off 58 t (by decide)
    norm_num at hh1 hh2
    rw [phase0_passage,hh1,hh2]
    simp
  by_cases h1 : i.val = 33
  · have hi : i = ⟨33,by decide⟩ := Fin.ext h1
    subst i
    change _ = phase0 (33+t.val)*phase1 (33+t.val)*phase2 (33+t.val)
    have hh0 := phase0_off 33 t (by decide)
    have hh2 := phase2_off 33 t (by decide)
    norm_num at hh0 hh2
    rw [phase1_passage,hh0,hh2]
    simp
  by_cases h2 : i.val = 67
  · have hi : i = ⟨67,by decide⟩ := Fin.ext h2
    subst i
    change _ = phase0 (67+t.val)*phase1 (67+t.val)*phase2 (67+t.val)
    have hh0 := phase0_off 67 t (by decide)
    have hh1 := phase1_off 67 t (by decide)
    norm_num at hh0 hh1
    rw [phase2_passage,hh0,hh1]
    simp
  rw [black_other i t h0 h1 h2]
  change _ = phase0 ((i.val : ℝ)+t.val)*phase1 ((i.val : ℝ)+t.val)*phase2 ((i.val : ℝ)+t.val)
  rw [phase0_off _ _ h0,phase1_off _ _ h1,phase2_off _ _ h2]
  simp

theorem totalAngle_continuous : Continuous totalAngle := by
  have h (l u : ℝ) : Continuous (advance l u) :=
    DiskTwistRealization.clip_continuous.comp (by fun_prop)
  unfold totalAngle progress0 progress1 progress2
  exact continuous_const.mul (((h _ _).sub (h _ _)).sub (h _ _))

theorem totalAngle_start : totalAngle 0 = 0 := by
  unfold totalAngle progress0 progress1 progress2
  rw [advance_zero (by norm_num) (by norm_num),advance_zero (by norm_num) (by norm_num),
    advance_zero (by norm_num) (by norm_num)]
  ring

theorem totalAngle_end : totalAngle (period (panelC.get blackIndex).n) = -(2*Real.pi) := by
  have he : period (panelC.get blackIndex).n = 82 := by norm_num [period,blackIndex,Polygon.n,panelC]
  rw [he]
  unfold totalAngle progress0 progress1 progress2
  rw [advance_one (by norm_num) (by norm_num),advance_one (by norm_num) (by norm_num),
    advance_one (by norm_num) (by norm_num)]
  ring

/-- The canonical loop runs around the actual quotient polygon once. -/
def blackLoop (t : ℝ) : BlackDomain :=
  (domainHomeo (panelC.get blackIndex).n).symm (Circle.exp (2*Real.pi*t))

theorem blackLoop_value (i : BlackEdge) (t : Time) :
    blackLoop (timeCoord i t / period (panelC.get blackIndex).n) = sample i t := by
  let n := (panelC.get blackIndex).n
  apply (domainHomeo n).injective
  change (domainHomeo n) ((domainHomeo n).symm (Circle.exp (2*Real.pi*(timeCoord i t/period n)))) =
    (domainHomeo n) (sample i t)
  rw [Homeomorph.apply_symm_apply]
  change Circle.exp (2*Real.pi*(timeCoord i t/period n)) =
    AddCircle.homeomorphCircle (period_pos n).ne' (↑(timeCoord i t) : AddCircle (period n))
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  congr 1
  ring

theorem blackLoop_param (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ (i : BlackEdge) (s : Time),
      blackLoop t = sample i s ∧ timeCoord i s = period (panelC.get blackIndex).n*t := by
  let n := (panelC.get blackIndex).n
  obtain ⟨i,s,hs,he⟩ := halfOpen (blackLoop t)
  refine ⟨i,s,he,?_⟩
  have h1 := congrArg (domainHomeo n) he
  change (domainHomeo n) ((domainHomeo n).symm (Circle.exp (2*Real.pi*t))) =
    AddCircle.homeomorphCircle (period_pos n).ne' (↑(timeCoord i s) : AddCircle (period n)) at h1
  rw [Homeomorph.apply_symm_apply] at h1
  have h2 : Circle.exp (2*Real.pi*t) =
    AddCircle.homeomorphCircle (period_pos n).ne' (↑(period n*t) : AddCircle (period n)) := by
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    congr 1
    field_simp [(period_pos n).ne'] <;> ring
  rw [h2] at h1
  have h3 := (AddCircle.homeomorphCircle (period_pos n).ne').injective h1
  have hm : period n*t ∈ Ico 0 (0+period n) := by
    refine ⟨mul_nonneg (period_pos n).le ht,?_⟩
    simpa using (mul_lt_mul_of_pos_left ht' (period_pos n))
  exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico hm (time_mem i s hs)).mp h3).symm

def blackAngleLift : FramingWinding.AngleLift (fun t => blackCharacter (blackLoop t)) where
  angle := fun t => totalAngle (period (panelC.get blackIndex).n*t)
  continuous_angle := (totalAngle_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  covers := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h | h
    · obtain ⟨i,s,he,hparam⟩ := blackLoop_param t ht.1 h
      rw [he,black_character_lift i s,hparam]
    · subst t
      have hl : blackLoop 1 = blackLoop 0 := by
        unfold blackLoop
        simp [Circle.exp_two_pi]
      rw [hl]
      have hzero := blackLoop_value (⟨0,by decide⟩ : BlackEdge) zeroTime
      have ht0 : timeCoord (⟨0,by decide⟩ : BlackEdge) zeroTime = 0 := by simp [timeCoord,zeroTime]
      rw [ht0,zero_div] at hzero
      rw [hzero,black_character_lift,ht0,totalAngle_start,mul_one,totalAngle_end]
      simp [unitExp,Circle.exp_neg,Circle.exp_two_pi]

/-- Global winding of the explicitly constructed meridional map on the
    actual source black component (m=0), with the negative increasing-
    graph-height convention. This is not a finite crossing-sum identity. -/
theorem red_character_degree :
    FramingWinding.increment blackAngleLift = -1 := by
  unfold FramingWinding.increment
  change (totalAngle (period (panelC.get blackIndex).n*1)-
    totalAngle (period (panelC.get blackIndex).n*0))/(2*Real.pi) = -1
  rw [mul_one,mul_zero,totalAngle_end,totalAngle_start]
  field_simp [Real.pi_ne_zero]

#print axioms margin_zero_boundary
#print axioms flatPoint
#print axioms flatPhase_continuous
#print axioms graphPhase_continuous
#print axioms graphPhase_outside
#print axioms flatPhase_inside
#print axioms blackCut
#print axioms blackCharacter_continuous
#print axioms phase0_passage
#print axioms phase1_passage
#print axioms phase2_passage
#print axioms black_other
#print axioms black_character_lift
#print axioms blackLoop_value
#print axioms blackLoop_param
#print axioms blackAngleLift
#print axioms red_character_degree
end KnotGeometry.GraphMeridian
