import KnotGeometry.SmoothMeridianProfile
import Figure2

/-! A genuine smooth three-strand braid for every finite generator word.
The longitudinal coordinate is the real parameter; the two transverse
coordinates are explicit smooth functions constant before and after each
generator. Crossings in projection are completely characterized for
all real parameters, with the correct over/under order. Arbitrary integer
powers of either pure full-twist block have matching endpoints.
Identification of these coordinates with each printed box is separate. -/
noncomputable section
namespace KnotGeometry.GeometricBraid
open KnotMoves.Tangles
open Set
open scoped ContDiff

abbrev Lane := Fin 3
abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane

def lane (i : Lane) : ℝ := i.val

def swapLane : Generator → Lane → Lane
  | .s1 | .s1Inv => ![1,0,2]
  | .s2 | .s2Inv => ![0,2,1]

theorem swap_twice (g : Generator) (i : Lane) :
    swapLane g (swapLane g i)=i := by
  cases g <;> fin_cases i <;> decide

theorem swap_injective (g : Generator) : Function.Injective (swapLane g) := by
  intro i j h
  have he := congrArg (swapLane g) h
  rwa [swap_twice,swap_twice] at he

theorem lane_injective : Function.Injective lane := by
  intro i j h
  apply Fin.ext
  change (i.val:ℝ)=(j.val:ℝ) at h
  exact_mod_cast h

def depthSign : Generator → Lane → ℝ
  | .s1 => ![1,-1,0]
  | .s2 => ![0,1,-1]
  | .s1Inv => ![-1,1,0]
  | .s2Inv => ![0,-1,1]

def yAt (g : Generator) (i : Lane) (u : ℝ) : ℝ :=
  (1-u)*lane i+u*lane (swapLane g i)

def zAt (g : Generator) (i : Lane) (u : ℝ) : ℝ :=
  depthSign g i*u*(1-u)

def yGen (g : Generator) (i : Lane) (t : ℝ) : ℝ :=
  yAt g i (Real.smoothTransition t)

def zGen (g : Generator) (i : Lane) (t : ℝ) : ℝ :=
  zAt g i (Real.smoothTransition t)

theorem glue_lt {x y : ℝ} (h : x<y) (hy : 0<y) :
    expNegInvGlue x<expNegInvGlue y := by
  by_cases hx : x≤0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.pos_of_pos hy
  · rw [expNegInvGlue,if_neg hx,expNegInvGlue,if_neg (not_le_of_gt hy)]
    apply Real.exp_lt_exp.mpr
    have hh := one_div_lt_one_div_of_lt (lt_of_not_ge hx) h
    simpa only [one_div] using neg_lt_neg hh

theorem half_iff (t : ℝ) : Real.smoothTransition t=1/2 ↔ t=1/2 := by
  constructor
  · intro h
    unfold Real.smoothTransition at h
    have he := (div_eq_iff (Real.smoothTransition.pos_denom t).ne').mp h
    have hh : expNegInvGlue t=expNegInvGlue (1-t) := by linarith
    rcases lt_trichotomy t (1/2:ℝ) with hl|heq|hu
    · exact False.elim ((ne_of_lt (glue_lt (show t<1-t by linarith)
        (show 0<1-t by linarith))) hh)
    · exact heq
    · exact False.elim ((ne_of_gt (glue_lt (show 1-t<t by linarith)
        (show 0<t by linarith))) hh)
  · rintro rfl
    unfold Real.smoothTransition
    rw [show (1:ℝ)-1/2=1/2 by ring]
    have h := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/2)
    field_simp [h.ne']
    <;> ring

/-- All projected double points in a generator, not just sampled
crossings. The inactive third lane never meets the moving pair. -/
theorem yAt_collision (g : Generator) (i j : Lane) (hne : i≠j)
    (u : ℝ) (hu : 0≤u ∧ u≤1) :
    yAt g i u=yAt g j u ↔ u=1/2 ∧ swapLane g i=j := by
  obtain ⟨hl,hh⟩ := hu
  by_cases hs : swapLane g i=j
  · simp only [hs,and_true]
    cases g <;> fin_cases i <;> fin_cases j <;>
      first
      | exact (hne rfl).elim
      | (exfalso; revert hs; decide)
      | (norm_num [yAt,lane,swapLane] <;> constructor <;> intro h <;> linarith)
  · simp only [hs,and_false,iff_false]
    cases g <;> fin_cases i <;> fin_cases j <;>
      first
      | exact (hne rfl).elim
      | (exfalso; revert hs; decide)
      | (intro h; norm_num [yAt,lane,swapLane] at h; linarith)

theorem gen_collision (g : Generator) (i j : Lane) (hne : i≠j) (t : ℝ) :
    yGen g i t=yGen g j t ↔ t=1/2 ∧ swapLane g i=j := by
  unfold yGen
  rw [yAt_collision g i j hne _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,half_iff]

theorem crossing_depth (g : Generator) (i j : Lane) (hne : i≠j)
    (h : swapLane g i=j) :
    zAt g i (1/2)≠zAt g j (1/2) := by
  cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [zAt,depthSign,swapLane] at hne h ⊢

theorem crossing_over (g : Generator) (i j : Lane) (hne : i≠j)
    (h : swapLane g i=j) :
    zGen g i (1/2)>zGen g j (1/2) ↔
      ((i.val=g.index) ↔ g.overLeft=true) := by
  unfold zGen
  rw [(half_iff _).mpr rfl]
  cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [zAt,depthSign,swapLane,Generator.index,Generator.overLeft] at hne h ⊢ <;> contradiction

theorem gen_separate (g : Generator) (t : ℝ) :
    Function.Injective (fun i => (yGen g i t,zGen g i t)) := by
  intro i j h
  by_contra hne
  have he : yGen g i t=yGen g j t := congrArg Prod.fst h
  obtain ⟨ht,hs⟩ := (gen_collision g i j hne t).mp he
  have hz : zGen g i t=zGen g j t := congrArg Prod.snd h
  rw [ht] at hz
  unfold zGen at hz
  rw [(half_iff _).mpr rfl] at hz
  exact crossing_depth g i j hne hs hz

theorem yGen_smooth (g : Generator) (i : Lane) : ContDiff ℝ ∞ (yGen g i) := by
  unfold yGen yAt
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const)

theorem zGen_smooth (g : Generator) (i : Lane) : ContDiff ℝ ∞ (zGen g i) := by
  unfold zGen zAt
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (contDiff_const.mul h).mul (contDiff_const.sub h)

/-- The recursive sum is globally smooth: the following word is
stationary before its starting face, and the first generator is
stationary after its terminal face. No piecewise-smooth assertion. -/
def trace : Braid → Lane → ℝ → Plane
  | [], i, _ => (lane i,0)
  | g::gs, i, t =>
    (yGen g i t+(trace gs (swapLane g i) (t-1)).1-lane (swapLane g i),
      zGen g i t+(trace gs (swapLane g i) (t-1)).2)

theorem trace_before (g : Braid) (i : Lane) (t : ℝ) (ht : t≤0) :
    trace g i t=(lane i,0) := by
  induction g generalizing i t with
  | nil => rfl
  | cons a g ih =>
    rw [trace,ih _ _ (by linarith)]
    simp [yGen,zGen,yAt,zAt,Real.smoothTransition.zero_of_nonpos ht]

theorem trace_first (g : Generator) (gs : Braid) (i : Lane) (t : ℝ) (ht : t≤1) :
    trace (g::gs) i t=(yGen g i t,zGen g i t) := by
  rw [trace,trace_before gs _ _ (by linarith)]
  simp

theorem trace_tail (g : Generator) (gs : Braid) (i : Lane) (t : ℝ) (ht : 1≤t) :
    trace (g::gs) i t=trace gs (swapLane g i) (t-1) := by
  rw [trace]
  simp [yGen,zGen,yAt,zAt,Real.smoothTransition.one_of_one_le ht]

def finishLane : Braid → Lane → Lane
  | [], i => i
  | g::gs, i => finishLane gs (swapLane g i)

theorem trace_after (g : Braid) (i : Lane) (t : ℝ) (ht : (g.length:ℝ)≤t) :
    trace g i t=(lane (finishLane g i),0) := by
  induction g generalizing i t with
  | nil => rfl
  | cons a g ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    rw [trace_tail a g i t (by linarith),ih _ _ (by linarith)]
    rfl

theorem trace_smooth (g : Braid) (i : Lane) : ContDiff ℝ ∞ (trace g i) := by
  induction g generalizing i with
  | nil => exact contDiff_const
  | cons a g ih =>
    have h := (ih (swapLane a i)).comp
      (show ContDiff ℝ ∞ (fun t : ℝ => t-1) from contDiff_id.sub contDiff_const)
    exact (((yGen_smooth a i).add h.fst).sub contDiff_const).prodMk
      ((zGen_smooth a i).add h.snd)

theorem trace_separate (g : Braid) (t : ℝ) :
    Function.Injective (fun i => trace g i t) := by
  induction g generalizing t with
  | nil =>
    intro i j h
    exact lane_injective (congrArg Prod.fst h)
  | cons a g ih =>
    intro i j h
    change trace (a::g) i t=trace (a::g) j t at h
    by_cases ht : t≤1
    · rw [trace_first a g i t ht,trace_first a g j t ht] at h
      exact gen_separate a t h
    · rw [trace_tail a g i t (by linarith),trace_tail a g j t (by linarith)] at h
      exact swap_injective a (ih (t-1) h)

def strand (g : Braid) (i : Lane) (t : ℝ) : Space := (t,trace g i t)

theorem strand_smooth (g : Braid) (i : Lane) : ContDiff ℝ ∞ (strand g i) :=
  contDiff_id.prodMk (trace_smooth g i)

theorem braid_injective (g : Braid) :
    Function.Injective (fun p : Lane × ℝ => strand g p.1 p.2) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  have ht : t=u := congrArg Prod.fst h
  subst u
  exact Prod.ext (trace_separate g t (congrArg Prod.snd h)) rfl

/-- Exact projected crossing predicate following actual strand identities
through the successive adjacent transpositions. -/
def crossing : Braid → Lane → Lane → ℝ → Prop
  | [], _, _, _ => False
  | g::gs,i,j,t => (t=1/2 ∧ swapLane g i=j) ∨
      crossing gs (swapLane g i) (swapLane g j) (t-1)

theorem crossing_positive (g : Braid) (i j : Lane) (t : ℝ)
    (h : crossing g i j t) : 0<t := by
  induction g generalizing i j t with
  | nil => exact h.elim
  | cons a g ih =>
    rcases h with ⟨rfl,_⟩|h
    · norm_num
    · have hp := ih _ _ _ h
      linarith

theorem trace_crossings (g : Braid) (i j : Lane) (hne : i≠j) (t : ℝ) :
    (trace g i t).1=(trace g j t).1 ↔ crossing g i j t := by
  induction g generalizing i j t with
  | nil =>
    constructor
    · intro h
      exact hne (lane_injective h)
    · intro h
      exact h.elim
  | cons a g ih =>
    by_cases ht : t≤1
    · rw [trace_first a g i t ht,trace_first a g j t ht,gen_collision a i j hne]
      change (t=1/2 ∧ swapLane a i=j) ↔
        (t=1/2 ∧ swapLane a i=j) ∨ crossing g (swapLane a i) (swapLane a j) (t-1)
      constructor
      · exact Or.inl
      · rintro (h|h)
        · exact h
        · have hp := crossing_positive g _ _ _ h
          linarith
    · have ht' : 1≤t := by linarith
      rw [trace_tail a g i t ht',trace_tail a g j t ht',
        ih _ _ (fun h => hne (swap_injective a h)) (t-1)]
      change crossing g (swapLane a i) (swapLane a j) (t-1) ↔
        (t=1/2 ∧ swapLane a i=j) ∨ crossing g (swapLane a i) (swapLane a j) (t-1)
      constructor
      · exact Or.inr
      · rintro (⟨he,_⟩|h)
        · linarith
        · exact h

theorem crossing_time (g : Braid) (i j : Lane) (t : ℝ)
    (h : crossing g i j t) : ∃ k : ℕ, k<g.length ∧ t=(k:ℝ)+1/2 := by
  induction g generalizing i j t with
  | nil => exact h.elim
  | cons a g ih =>
    rcases h with ⟨rfl,_⟩|h
    · exact ⟨0,by simp,by norm_num⟩
    · obtain ⟨k,hk,he⟩ := ih _ _ _ h
      refine ⟨k+1,by simpa using Nat.succ_lt_succ hk,?_⟩
      push_cast
      linarith

theorem finish_append (g h : Braid) (i : Lane) :
    finishLane (g++h) i=finishLane h (finishLane g i) := by
  induction g generalizing i with
  | nil => rfl
  | cons a g ih => exact ih _

theorem trace_append_left (g h : Braid) (i : Lane) (t : ℝ)
    (ht : t≤(g.length:ℝ)) :
    trace (g++h) i t=trace g i t := by
  induction g generalizing i t with
  | nil => exact trace_before h i t (by simpa using ht)
  | cons a g ih =>
    change trace (a::(g++h)) i t=trace (a::g) i t
    by_cases h₀ : t≤1
    · rw [trace_first a _ i t h₀,trace_first a g i t h₀]
    · have ht' : 1≤t := by linarith
      rw [trace_tail a _ i t ht',trace_tail a g i t ht']
      apply ih
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
      linarith

theorem trace_append_right (g h : Braid) (i : Lane) (t : ℝ)
    (ht : (g.length:ℝ)≤t) :
    trace (g++h) i t=trace h (finishLane g i) (t-g.length) := by
  induction g generalizing i t with
  | nil => simp [finishLane]
  | cons a g ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at ht
    simp only [List.cons_append,finishLane,List.length_cons,Nat.cast_add,Nat.cast_one]
    change trace (a::(g++h)) i t=trace h (finishLane g (swapLane a i)) (t-((g.length:ℝ)+1))
    rw [trace_tail a _ i t (by linarith),ih _ _ (by linarith)]
    congr 1
    ring

theorem fullPlus_finish (i : Lane) : finishLane KnotMoves.Figure2.fullPlus i=i := by
  fin_cases i <;> decide

theorem fullMinus_finish (i : Lane) : finishLane KnotMoves.Figure2.fullMinus i=i := by
  fin_cases i <;> decide

def blocks (g : Braid) : ℕ → Braid
  | 0 => []
  | n+1 => g++blocks g n

theorem blocks_finish (g : Braid) (h : ∀ i,finishLane g i=i) (n : ℕ) (i : Lane) :
    finishLane (blocks g n) i=i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,finish_append,h,ih]

def integerBraid (m : ℤ) : Braid :=
  if m<0 then blocks KnotMoves.Figure2.fullMinus m.natAbs
  else blocks KnotMoves.Figure2.fullPlus m.natAbs

theorem integer_finish (m : ℤ) (i : Lane) : finishLane (integerBraid m) i=i := by
  unfold integerBraid
  split
  · exact blocks_finish _ fullMinus_finish _ _
  · exact blocks_finish _ fullPlus_finish _ _

theorem integer_endpoints (m : ℤ) (i : Lane) :
    trace (integerBraid m) i 0=(lane i,0) ∧
    trace (integerBraid m) i (integerBraid m).length=(lane i,0) := by
  refine ⟨trace_before _ _ _ le_rfl,?_⟩
  rw [trace_after _ _ _ le_rfl,integer_finish]

theorem integer_embedding (m : ℤ) :
    (∀ i,ContDiff ℝ ∞ (strand (integerBraid m) i)) ∧
      Function.Injective (fun p : Lane × ℝ => strand (integerBraid m) p.1 p.2) :=
  ⟨strand_smooth _,braid_injective _⟩

#print axioms swap_injective
#print axioms half_iff
#print axioms gen_collision
#print axioms crossing_over
#print axioms gen_separate
#print axioms trace_first
#print axioms trace_tail
#print axioms trace_after
#print axioms trace_smooth
#print axioms braid_injective
#print axioms trace_crossings
#print axioms crossing_time
#print axioms finish_append
#print axioms trace_append_left
#print axioms trace_append_right
#print axioms fullPlus_finish
#print axioms fullMinus_finish
#print axioms integer_endpoints
#print axioms integer_embedding
end KnotGeometry.GeometricBraid
