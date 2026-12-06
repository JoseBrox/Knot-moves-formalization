import KnotGeometry.PerimeterHomotopy
import KnotGeometry.RectangleShrink

/-! Exact winding of a centered square, using real phase lifts.
No topological degree formula for planar curves is assumed. The
right side is lifted in the positive-real half plane; the other
three sides are its rotated/reversed copies. A continuous correction
on the entire boundary contributes zero circulation. -/
noncomputable section
namespace KnotGeometry.SquarePhaseDegree
open Set BoundaryDegree GlobalFraming PuncturedGridDegree PerimeterHomotopy
open SolidTorusExtension FramingCoordinates
open ComplexConjugate

abbrev XY := ℝ × ℝ
def squareSet : Set XY := Metric.sphere 0 1
abbrev Perimeter := ↥squareSet

theorem square_mem (p : XY) : p∈squareSet ↔ max |p.1| |p.2|=1 := by
  rw [squareSet,Metric.mem_sphere,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp

instance : CompactSpace Perimeter :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0:XY) 1)

theorem bound (p : Perimeter) : |p.val.1|≤1 ∧ |p.val.2|≤1 :=
  max_le_iff.mp ((square_mem p.val).mp p.property).le

def linear (t : Interval) : ℝ := 2*t.val-1
theorem linear_continuous : Continuous linear := by unfold linear; fun_prop
theorem linear_lo : linear lo=(-1:ℝ) := by norm_num [linear,lo]
theorem linear_hi : linear hi=1 := by norm_num [linear,hi]
theorem linear_bound (t : Interval) : |linear t|≤1 := by
  apply abs_le.mpr
  unfold linear
  constructor <;> linarith [t.property.1,t.property.2]

def bottom (t : Interval) : Perimeter :=
  ⟨(linear t,-1),(square_mem _).mpr (by simp [max_eq_right (linear_bound t)])⟩
def right (t : Interval) : Perimeter :=
  ⟨(1,linear t),(square_mem _).mpr (by simp [max_eq_left (linear_bound t)])⟩
def top (t : Interval) : Perimeter :=
  ⟨(linear t,1),(square_mem _).mpr (by simp [max_eq_right (linear_bound t)])⟩
def left (t : Interval) : Perimeter :=
  ⟨(-1,linear t),(square_mem _).mpr (by simp [max_eq_left (linear_bound t)])⟩

theorem bottom_continuous : Continuous bottom :=
  (linear_continuous.prodMk continuous_const).subtype_mk _
theorem right_continuous : Continuous right :=
  (continuous_const.prodMk linear_continuous).subtype_mk _
theorem top_continuous : Continuous top :=
  (linear_continuous.prodMk continuous_const).subtype_mk _
theorem left_continuous : Continuous left :=
  (continuous_const.prodMk linear_continuous).subtype_mk _

theorem br : bottom hi=right lo := by
  apply Subtype.ext
  simp [bottom,right,linear_hi,linear_lo]
theorem rt : right hi=top hi := by
  apply Subtype.ext
  simp [right,top,linear_hi]
theorem tl : top lo=left hi := by
  apply Subtype.ext
  simp [top,left,linear_hi,linear_lo]
theorem lb : left lo=bottom lo := by
  apply Subtype.ext
  simp [left,bottom,linear_lo]

def boundaryLoop (F : Perimeter → Circle) (hF : Continuous F) : Loop4 where
  bottom := F ∘ bottom
  right := F ∘ right
  top := F ∘ top
  left := F ∘ left
  bottom_cont := hF.comp bottom_continuous
  right_cont := hF.comp right_continuous
  top_cont := hF.comp top_continuous
  left_cont := hF.comp left_continuous
  br := congrArg F br
  rt := congrArg F rt
  tl := congrArg F tl
  lb := congrArg F lb

def changeAngle (F : Perimeter → Circle) (hF : Continuous F) : ℝ :=
  loopChange (boundaryLoop F hF)

theorem correction_invariant (F G : Perimeter → Circle)
    (hF : Continuous F) (hG : Continuous G)
    (a : Perimeter → ℝ) (ha : Continuous a)
    (he : ∀ p,F p=G p*unitExp (a p)) :
    changeAngle F hF=changeAngle G hG := by
  have side (p : Interval → Perimeter) (hp : Continuous p) :
      phaseChange (F ∘ p) (hF.comp hp)=phaseChange (G ∘ p) (hG.comp hp)+
        (a (p hi)-a (p lo)) := by
    calc
      _ = phaseChange (fun t => G (p t)*unitExp (a (p t)))
          ((hG.comp hp).mul (unitExp_continuous.comp (ha.comp hp))) :=
        phaseChange_congr _ _ (fun t => he (p t))
      _ = _ := by
        rw [phaseChange_mul (fun t => G (p t)) (fun t => unitExp (a (p t)))
          (hG.comp hp) (unitExp_continuous.comp (ha.comp hp))]
        rw [phaseChange_exp (fun t => a (p t)) (ha.comp hp)]
        rfl
  change phaseChange (F ∘ bottom) _+phaseChange (F ∘ right) _-
    phaseChange (F ∘ top) _-phaseChange (F ∘ left) _ =
    phaseChange (G ∘ bottom) _+phaseChange (G ∘ right) _-
    phaseChange (G ∘ top) _-phaseChange (G ∘ left) _
  rw [side bottom bottom_continuous,side right right_continuous,
    side top top_continuous,side left left_continuous,br,rt,tl,lb]
  ring

theorem changeAngle_pow (F : Perimeter → Circle) (hF : Continuous F) (k : ℤ) :
    changeAngle (fun p => F p^k) (hF.zpow k)=(k:ℝ)*changeAngle F hF := by
  change phaseChange (fun t => F (bottom t)^k) _+phaseChange (fun t => F (right t)^k) _-
    phaseChange (fun t => F (top t)^k) _-phaseChange (fun t => F (left t)^k) _ =
    (k:ℝ)*(phaseChange (F ∘ bottom) _+phaseChange (F ∘ right) _-
      phaseChange (F ∘ top) _-phaseChange (F ∘ left) _)
  have hb := phaseChange_zpow (fun t => F (bottom t)) (hF.comp bottom_continuous) k
  have hr := phaseChange_zpow (fun t => F (right t)) (hF.comp right_continuous) k
  have ht := phaseChange_zpow (fun t => F (top t)) (hF.comp top_continuous) k
  have hl := phaseChange_zpow (fun t => F (left t)) (hF.comp left_continuous) k
  rw [hb,hr,ht,hl]
  simp only [Function.comp_def]
  ring

theorem changeAngle_const_mul (F : Perimeter → Circle) (hF : Continuous F) (w : Circle) :
    changeAngle (fun p => w*F p) (continuous_const.mul hF)=changeAngle F hF := by
  apply correction_invariant _ _ _ _ (fun _ => Complex.arg (w:ℂ)) continuous_const
  intro p
  rw [show unitExp (Complex.arg (w:ℂ))=w from Circle.exp_arg w,mul_comm]

def xy (p : XY) : ℂ := ⟨p.1,p.2⟩
theorem xy_continuous : Continuous xy := by
  convert (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_const : Continuous (fun _ : XY => Complex.I))) using 1
  funext p
  apply Complex.ext <;> simp [xy,Complex.mul_re,Complex.mul_im]

theorem xy_ne (p : Perimeter) : xy p.val≠0 := by
  intro he
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  change p.val.1=0 at hx
  change p.val.2=0 at hy
  have h := (square_mem p.val).mp p.property
  rw [hx,hy] at h
  norm_num at h

def phase (p : Perimeter) : Circle := unitFactor (xy p.val) (xy_ne p)
theorem phase_continuous : Continuous phase :=
  continuous_unitFactor _ (xy_continuous.comp continuous_subtype_val) xy_ne

theorem factor_mul (w : Circle) (z : ℂ) (hz : z≠0) :
    unitFactor (w.val*z) (mul_ne_zero (Circle.coe_ne_zero w) hz)=w*unitFactor z hz := by
  apply Subtype.ext
  change w.val*z/(‖w.val*z‖:ℂ)=w.val*(z/(‖z‖:ℂ))
  rw [norm_mul,circleNorm,one_mul,mul_div_assoc]

theorem factor_re (z : ℂ) (hz : z≠0) :
    (unitFactor z hz).val.re=z.re/‖z‖ := Complex.div_ofReal_re _ _
theorem factor_im (z : ℂ) (hz : z≠0) :
    (unitFactor z hz).val.im=z.im/‖z‖ := Complex.div_ofReal_im _ _

def quarter : Circle := circleOf Complex.I Complex.norm_I
def reverse (t : Interval) : Interval := ⟨1-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem reverse_continuous : Continuous reverse :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _
theorem reverse_lo : reverse lo=hi := by apply Subtype.ext; norm_num [reverse,lo,hi]
theorem reverse_hi : reverse hi=lo := by apply Subtype.ext; norm_num [reverse,lo,hi]
theorem reverse_linear (t : Interval) : linear (reverse t)= -linear t := by
  change 2*(1-t.val)-1= -(2*t.val-1)
  ring

theorem phaseChange_reverse (f : Interval → Circle) (hf : Continuous f) :
    phaseChange (f ∘ reverse) (hf.comp reverse_continuous)= -phaseChange f hf := by
  obtain ⟨a,ha,he⟩ := path_lift f hf
  have h₁ : phaseChange (f ∘ reverse) (hf.comp reverse_continuous) =
      a (reverse hi)-a (reverse lo) :=
    phaseChange_eq (f ∘ reverse) _ (a ∘ reverse) (ha.comp reverse_continuous) (fun t => he (reverse t))
  rw [h₁,phaseChange_eq f hf a ha he]
  rw [reverse_hi,reverse_lo]
  ring

theorem phaseChange_const_mul (f : Interval → Circle) (hf : Continuous f) (w : Circle) :
    phaseChange (fun t => w*f t) (continuous_const.mul hf)=phaseChange f hf := by
  rw [phaseChange_mul (fun _ => w) f continuous_const hf,phaseChange_const,zero_add]

theorem right_re (t : Interval) : 0<(phase (right t)).val.re := by
  unfold phase
  rw [factor_re]
  change 0<1/‖xy (right t).val‖
  exact div_pos zero_lt_one (norm_pos_iff.mpr (xy_ne (right t)))

theorem right_arg_continuous : Continuous (fun t => Complex.arg (phase (right t)).val) := by
  have hc : Continuous (fun t => (phase (right t)).val) :=
    continuous_subtype_val.comp (phase_continuous.comp right_continuous)
  have he : (fun t => Complex.arg (phase (right t)).val)=
      fun t => Real.arcsin ((phase (right t)).val.im/‖(phase (right t)).val‖) := by
    funext t
    exact Complex.arg_of_re_nonneg (right_re t).le
  rw [he]
  exact Real.continuous_arcsin.comp ((Complex.continuous_im.comp hc).div hc.norm
    (fun t => norm_ne_zero_iff.mpr (Circle.coe_ne_zero _)))

theorem right_end : phase (right hi)=quarter*phase (right lo) := by
  have he : xy (right hi).val=quarter.val*xy (right lo).val := by
    apply Complex.ext <;> norm_num [xy,right,quarter,circleOf,linear_hi,linear_lo,Complex.mul_re,Complex.mul_im]
  unfold phase
  apply Subtype.ext
  change _ / (‖_‖ : ℂ) = _
  rw [he]
  exact congrArg Subtype.val (factor_mul _ _ _)

theorem right_change :
    phaseChange (phase ∘ right) (phase_continuous.comp right_continuous)=Real.pi/2 := by
  let a (t : Interval) := Complex.arg (phase (right t)).val
  have ha : Continuous a := right_arg_continuous
  have hcov (t : Interval) : unitExp (a t)=phase (right t) := Circle.exp_arg _
  have hh : phaseChange (phase ∘ right) (phase_continuous.comp right_continuous)=a hi-a lo :=
    phaseChange_eq (phase ∘ right) _ a ha hcov
  rw [hh]
  have hq : unitExp (Real.pi/2)=quarter := by
    have he := Circle.exp_arg quarter
    change Circle.exp (Complex.arg Complex.I)=quarter at he
    rw [Complex.arg_I] at he
    exact he
  have h := hcov hi
  rw [right_end,← hcov lo,← hq,← unitExp_add] at h
  have he := (Circle.exp_eq_exp.mp h)
  obtain ⟨n,hn⟩ := he
  have hl (t : Interval) : -(Real.pi/2)≤a t :=
    Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl (right_re t).le)
  have hu (t : Interval) : a t≤Real.pi/2 :=
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (right_re t).le)
  change a hi=Real.pi/2+a lo+(n:ℝ)*(2*Real.pi) at hn
  have hmin : (-1:ℝ)<(n:ℝ) := by nlinarith [hl hi,hu lo,Real.pi_pos]
  have hmax : (n:ℝ)<1 := by nlinarith [hu hi,hl lo,Real.pi_pos]
  have hmin' : (-1:ℤ)<n := by exact_mod_cast hmin
  have hmax' : n<(1:ℤ) := by exact_mod_cast hmax
  have hz : n=0 := by omega
  rw [hz] at hn
  push_cast at hn
  linarith

theorem bottom_phase (t : Interval) :
    phase (bottom t)=quarter⁻¹*phase (right t) := by
  have he : xy (bottom t).val=((quarter⁻¹:Circle):ℂ)*xy (right t).val := by
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp [xy,bottom,right,quarter,circleOf,Complex.mul_re,Complex.mul_im]
  unfold phase
  apply Subtype.ext
  change _ / (‖_‖ : ℂ) = _
  rw [he]
  exact congrArg Subtype.val (factor_mul _ _ _)

theorem top_phase (t : Interval) :
    phase (top t)=quarter*phase (right (reverse t)) := by
  have he : xy (top t).val=quarter.val*xy (right (reverse t)).val := by
    apply Complex.ext <;> simp [xy,top,right,quarter,circleOf,reverse_linear,Complex.mul_re,Complex.mul_im]
  unfold phase
  apply Subtype.ext
  change _ / (‖_‖ : ℂ) = _
  rw [he]
  exact congrArg Subtype.val (factor_mul _ _ _)

theorem left_phase (t : Interval) :
    phase (left t)=quarter^2*phase (right (reverse t)) := by
  have he : xy (left t).val=((quarter^2:Circle):ℂ)*xy (right (reverse t)).val := by
    rw [pow_two,Circle.coe_mul]
    apply Complex.ext <;> simp [xy,left,right,quarter,circleOf,reverse_linear,Complex.I_sq,Complex.mul_re,Complex.mul_im]
  unfold phase
  apply Subtype.ext
  change _ / (‖_‖ : ℂ) = _
  rw [he]
  exact congrArg Subtype.val (factor_mul _ _ _)

/-- The actual counterclockwise square perimeter has one positive turn. -/
theorem square_degree : changeAngle phase phase_continuous=2*Real.pi := by
  let f := phase ∘ right
  have hf : Continuous f := phase_continuous.comp right_continuous
  have hB : phaseChange (phase ∘ bottom) (phase_continuous.comp bottom_continuous)=
      phaseChange f hf :=
    (phaseChange_congr _ (continuous_const.mul hf) bottom_phase).trans
      (phaseChange_const_mul f hf quarter⁻¹)
  have hT : phaseChange (phase ∘ top) (phase_continuous.comp top_continuous)=
      -phaseChange f hf := by
    calc
      _ = phaseChange (fun t => quarter*f (reverse t))
        (continuous_const.mul (hf.comp reverse_continuous)) :=
        phaseChange_congr _ _ top_phase
      _ = _ := (phaseChange_const_mul (f ∘ reverse) (hf.comp reverse_continuous) quarter).trans
        (phaseChange_reverse f hf)
  have hL : phaseChange (phase ∘ left) (phase_continuous.comp left_continuous)=
      -phaseChange f hf := by
    calc
      _ = phaseChange (fun t => quarter^2*f (reverse t))
        (continuous_const.mul (hf.comp reverse_continuous)) :=
        phaseChange_congr _ _ left_phase
      _ = _ := (phaseChange_const_mul (f ∘ reverse) (hf.comp reverse_continuous) (quarter^2)).trans
        (phaseChange_reverse f hf)
  change phaseChange (phase ∘ bottom) _+phaseChange f hf-
    phaseChange (phase ∘ top) _-phaseChange (phase ∘ left) _=_
  rw [hB,hT,hL,show phaseChange f hf=Real.pi/2 from right_change]
  ring

#print axioms square_mem
#print axioms boundaryLoop
#print axioms correction_invariant
#print axioms changeAngle_pow
#print axioms changeAngle_const_mul
#print axioms phase_continuous
#print axioms factor_mul
#print axioms phaseChange_reverse
#print axioms right_change
#print axioms bottom_phase
#print axioms top_phase
#print axioms left_phase
#print axioms square_degree
end KnotGeometry.SquarePhaseDegree
