import KnotGeometry.GeometricBraid

/-! Put the verified smooth integer braid into one fixed physical box.
The two end collars are independent of m, including m=0. The whole
family remains within a fixed transverse rectangle, and every projected
crossing occurs strictly between the collars. This is a geometric
context construction; matching the printed panel charts remains separate. -/
noncomputable section
namespace KnotGeometry.GeometricBraidBox
open GeometricBraid KnotMoves.Tangles
open Set
open scoped ContDiff

theorem lane_bounds (i : Lane) : 0≤lane i ∧ lane i≤2 := by
  fin_cases i <;> norm_num [lane]

theorem depth_bound (g : Generator) (i : Lane) : |depthSign g i|≤1 := by
  cases g <;> fin_cases i <;> norm_num [depthSign]

theorem generator_bounds (g : Generator) (i : Lane) (t : ℝ) :
    0≤yGen g i t ∧ yGen g i t≤2 ∧ |zGen g i t|≤1/4 := by
  let u := Real.smoothTransition t
  have hu : 0≤u := Real.smoothTransition.nonneg _
  have hu' : u≤1 := Real.smoothTransition.le_one _
  obtain ⟨a,b⟩ := lane_bounds i
  obtain ⟨c,d⟩ := lane_bounds (swapLane g i)
  change 0≤(1-u)*lane i+u*lane (swapLane g i) ∧
    (1-u)*lane i+u*lane (swapLane g i)≤2 ∧
    |depthSign g i*u*(1-u)|≤1/4
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu') a) (mul_nonneg hu c),?_,?_⟩
  · have h₀ := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu')
    have h₁ := mul_le_mul_of_nonneg_left d hu
    linarith
  · rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (sub_nonneg.mpr hu')]
    have h := mul_le_mul_of_nonneg_right (depth_bound g i) hu
    have h' := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu')
    nlinarith [sq_nonneg (u-1/2)]

theorem trace_bounds (g : Braid) (i : Lane) (t : ℝ) :
    0≤(trace g i t).1 ∧ (trace g i t).1≤2 ∧ |(trace g i t).2|≤1/4 := by
  induction g generalizing i t with
  | nil =>
    exact ⟨(lane_bounds i).1,(lane_bounds i).2,by norm_num [trace]⟩
  | cons a g ih =>
    by_cases h : t≤1
    · rw [trace_first a g i t h]
      exact generator_bounds a i t
    · rw [trace_tail a g i t (by linarith)]
      exact ih _ _

theorem blocks_length (g : Braid) (n : ℕ) : (blocks g n).length=g.length*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem integer_length (m : ℤ) : (integerBraid m).length=6*m.natAbs := by
  unfold integerBraid
  split <;> rw [blocks_length] <;> rfl

def count (m : ℤ) : ℝ := (integerBraid m).length

theorem count_nonneg (m : ℤ) : 0≤count m := by unfold count; positivity

/-- Longitudinal coordinate in the unscaled braid. The active word
occupies a subinterval strictly between the two common collars. -/
def boxParam (m : ℤ) (x : ℝ) : ℝ := 2*(count m+2)*(x-1/4)-1

theorem param_left (m : ℤ) (x : ℝ) (hx : x≤1/4) : boxParam m x≤0 := by
  unfold boxParam
  have h := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*(count m+2) by
    linarith [count_nonneg m]) (sub_nonpos.mpr hx)
  linarith

theorem param_right (m : ℤ) (x : ℝ) (hx : 3/4≤x) :
    count m≤boxParam m x := by
  unfold boxParam
  have h := mul_le_mul_of_nonneg_left (show 1/2≤x-1/4 by linarith)
    (show 0≤2*(count m+2) by linarith [count_nonneg m])
  linarith

def boxTrace (m : ℤ) (i : Lane) (x : ℝ) : Plane :=
  trace (integerBraid m) i (boxParam m x)

def boxStrand (m : ℤ) (i : Lane) (x : ℝ) : Space :=
  (x,boxTrace m i x)

theorem box_smooth (m : ℤ) (i : Lane) : ContDiff ℝ ∞ (boxStrand m i) := by
  apply contDiff_id.prodMk
  exact (trace_smooth _ _).comp (by unfold boxParam; fun_prop)

theorem box_injective (m : ℤ) :
    Function.Injective (fun p : Lane × ℝ => boxStrand m p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hx : x=y := congrArg Prod.fst h
  subst y
  have he : trace (integerBraid m) i (boxParam m x)=
      trace (integerBraid m) j (boxParam m x) := congrArg Prod.snd h
  exact Prod.ext (trace_separate _ _ he) rfl

theorem box_left (m : ℤ) (i : Lane) (x : ℝ) (hx : x≤1/4) :
    boxStrand m i x=(x,lane i,0) := by
  change (x,trace (integerBraid m) i (boxParam m x))=_
  rw [trace_before _ _ _ (param_left m x hx)]

theorem box_right (m : ℤ) (i : Lane) (x : ℝ) (hx : 3/4≤x) :
    boxStrand m i x=(x,lane i,0) := by
  change (x,trace (integerBraid m) i (boxParam m x))=_
  have h : ((integerBraid m).length:ℝ)≤boxParam m x := param_right m x hx
  rw [trace_after _ _ _ h,integer_finish]

theorem box_bounds (m : ℤ) (i : Lane) (x : ℝ) :
    0≤(boxTrace m i x).1 ∧ (boxTrace m i x).1≤2 ∧ |(boxTrace m i x).2|≤1/4 :=
  trace_bounds _ _ _

theorem box_crossings (m : ℤ) (i j : Lane) (hne : i≠j) (x : ℝ) :
    (boxTrace m i x).1=(boxTrace m j x).1 ↔
      crossing (integerBraid m) i j (boxParam m x) :=
  trace_crossings _ _ _ hne _

def eventTime (m : ℤ) (k : ℕ) : ℝ :=
  1/4+((k:ℝ)+3/2)/(2*(count m+2))

theorem event_param (m : ℤ) (k : ℕ) :
    boxParam m (eventTime m k)=(k:ℝ)+1/2 := by
  have h : 0<2*(count m+2) := by linarith [count_nonneg m]
  unfold boxParam eventTime
  have he : 1/4+((k:ℝ)+3/2)/(2*(count m+2))-1/4=
      ((k:ℝ)+3/2)/(2*(count m+2)) := by ring
  rw [he,mul_comm (2*(count m+2)),div_mul_cancel₀ _ h.ne']
  ring

theorem event_inside (m : ℤ) (k : ℕ) (hk : k<(integerBraid m).length) :
    1/4<eventTime m k ∧ eventTime m k<3/4 := by
  have h : 0<2*(count m+2) := by linarith [count_nonneg m]
  have hk' : (k:ℝ)<count m := by unfold count; exact_mod_cast hk
  unfold eventTime
  have hp : 0<((k:ℝ)+3/2)/(2*(count m+2)) := div_pos (by positivity) h
  have hq : ((k:ℝ)+3/2)/(2*(count m+2))<1/2 :=
    (div_lt_iff₀ h).mpr (by linarith)
  constructor <;> linarith

theorem box_crossing_time (m : ℤ) (i j : Lane) (hne : i≠j) (x : ℝ)
    (h : (boxTrace m i x).1=(boxTrace m j x).1) :
    ∃ k : ℕ,k<(integerBraid m).length ∧ x=eventTime m k ∧ 1/4<x ∧ x<3/4 := by
  obtain ⟨k,hk,he⟩ := crossing_time _ _ _ _ ((box_crossings m i j hne x).mp h)
  have he' := event_param m k
  have hpos : 2*(count m+2)≠0 := by have h := count_nonneg m; linarith
  have hx : x=eventTime m k := by
    have hh : boxParam m x=boxParam m (eventTime m k) := he.trans he'.symm
    unfold boxParam at hh
    have hh' : 2*(count m+2)*(x-eventTime m k)=0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hpos)
  rw [hx]
  exact ⟨k,hk,rfl,event_inside m k hk⟩

#print axioms generator_bounds
#print axioms trace_bounds
#print axioms integer_length
#print axioms box_smooth
#print axioms box_injective
#print axioms box_left
#print axioms box_right
#print axioms box_bounds
#print axioms box_crossings
#print axioms event_param
#print axioms event_inside
#print axioms box_crossing_time
end KnotGeometry.GeometricBraidBox
