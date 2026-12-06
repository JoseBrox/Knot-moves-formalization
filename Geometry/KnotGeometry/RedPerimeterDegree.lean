import KnotGeometry.CompactBlackCharacter
import KnotGeometry.RedPunctureGrid
import KnotGeometry.SquarePhaseDegree

/-! Compare the actual red grid perimeter with the oriented red core in
the compactification. The outer circulation is transferred without
assuming any linking symmetry or a degree theorem for a reparametrization
of the circle. -/
noncomputable section
namespace KnotGeometry.RedPerimeterDegree
open Set PolygonRealization PolygonCycle
open RedPunctureGrid RedRoundCoordinates RedExteriorIdentification
open StereographicExterior BoundaryDegree GlobalFraming FramingCoordinates
open PuncturedGridDegree PerimeterHomotopy SquarePhaseDegree
open GraphDisks PanelDisks
open scoped BigOperators

def redCore (w : Circle) : CompactBlackCharacter.SComp :=
  ⟨⟨(w.val,0),by simp [sumSq,circleNorm]⟩,by
    rintro ⟨p,hp⟩
    exact blackSphere_avoids p (congrArg (fun z : Sphere3 => z.val.2) hp)⟩

theorem redCore_continuous : Continuous redCore :=
  ((continuous_subtype_val.prodMk (continuous_const : Continuous (fun _ : Circle => (0:ℂ)))).subtype_mk _).subtype_mk _

def redCharacter : Circle → Circle := CompactBlackCharacter.extended ∘ redCore
theorem redCharacter_continuous : Continuous redCharacter :=
  CompactBlackCharacter.extended_continuous.comp redCore_continuous

def outerPoint (p : Perimeter) : R2 :=
  (55+25*p.val.1,110+10*p.val.2)

theorem graph_zero (p : R2) : gridC.diffR (graphPoint p)=0 := by
  change heightR gridC.terms p-heightR gridC.terms p=0
  ring

theorem round_outer (p : Perimeter) :
    redChart (graphPoint (outerPoint p))=((SquarePhaseDegree.phase p).val,0) := by
  change rounded (StraightenedRegions.chartC (graphPoint (outerPoint p)))=_
  rw [chartC_zero _ (graph_zero _)]
  have he : affineChart ((outerPoint p).1,(outerPoint p).2,0)=(xy p.val,0) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [affineChart,outerPoint,xy,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
    · change 10*(0:ℝ)=0
      ring
  change (roundComplex (affineChart ((outerPoint p).1,(outerPoint p).2,0)).1,
    (affineChart ((outerPoint p).1,(outerPoint p).2,0)).2)=_
  rw [he]
  apply Prod.ext
  · have hs : squareRadius (xy p.val)=1 := (square_mem p.val).mp p.property
    change (squareRadius (xy p.val)/‖xy p.val‖) • xy p.val = xy p.val/(‖xy p.val‖:ℂ)
    rw [hs,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div,mul_comm,div_eq_mul_inv]
  · rfl

theorem round_stereo (w : Circle) : (sphereEmbed (w.val,0)).val=(w.val,0) := by
  have hq : q (w.val,0)=1 := by rw [q_norm]; simp [circleNorm]
  have hd : denominator (w.val,0)=2 := by rw [denominator,hq]; norm_num
  change raw (w.val,0)=_
  unfold raw
  rw [hd,hq]
  apply Prod.ext
  · norm_num
  · apply Complex.ext <;> norm_num

theorem outerSphere (p : Perimeter) :
    sourceSphere (graphPoint (outerPoint p))=(redCore (SquarePhaseDegree.phase p)).val := by
  apply Subtype.ext
  unfold sourceSphere
  rw [round_outer]
  exact round_stereo (SquarePhaseDegree.phase p)

theorem outer_off (p : Perimeter) : graphPoint (outerPoint p)∉range (polygonMap P) := by
  rintro ⟨q,hq⟩
  have he := congrArg sourceSphere hq
  rw [outerSphere] at he
  exact (redCore (SquarePhaseDegree.phase p)).property ⟨q,he⟩

theorem outer_character (p : Perimeter) :
    redCharacter (SquarePhaseDegree.phase p)=QuaternionCharacter.polygonCharacter P
      ⟨graphPoint (outerPoint p),outer_off p⟩ := by
  let x : QuaternionCharacter.Complement P := ⟨graphPoint (outerPoint p),outer_off p⟩
  have he : CompactBlackCharacter.sourceComp x=redCore (SquarePhaseDegree.phase p) :=
    Subtype.ext (outerSphere p)
  change CompactBlackCharacter.extended (redCore (SquarePhaseDegree.phase p))=_
  rw [← he,CompactBlackCharacter.extended_source]

def perimeterCharacter : Perimeter → Circle := redCharacter ∘ SquarePhaseDegree.phase
theorem perimeterCharacter_continuous : Continuous perimeterCharacter :=
  redCharacter_continuous.comp phase_continuous

def cutT (i : ℕ) : Interval :=
  ⟨(xCut i-30)/50,by constructor <;> linarith [(xCut_bounds i).1,(xCut_bounds i).2]⟩
def reparam (i : ℕ) (t : Interval) : Interval :=
  ⟨mix (cutT i).val (cutT (i+1)).val t.val,
    mix_ge (cutT i).property.1 (cutT (i+1)).property.1 t.property.1 t.property.2,
    mix_le (cutT i).property.2 (cutT (i+1)).property.2 t.property.1 t.property.2⟩

theorem reparam_continuous (i : ℕ) : Continuous (reparam i) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : Interval => mix (cutT i).val (cutT (i+1)).val t.val)
  unfold mix
  fun_prop

theorem reparam_lo (i : ℕ) : reparam i lo=cutT i := by
  apply Subtype.ext
  simp [reparam,mix,lo]
theorem reparam_hi (i : ℕ) : reparam i hi=cutT (i+1) := by
  apply Subtype.ext
  simp [reparam,mix,hi]
theorem cutT_lo : cutT 0=lo := by
  apply Subtype.ext
  norm_num [cutT,xCut,lo]
theorem cutT_hi : cutT 3=hi := by
  apply Subtype.ext
  norm_num [cutT,xCut,hi]

theorem bottom_reparam (i : ℕ) (t : Interval) :
    outerPoint (bottom (reparam i t))=horizontalPoint i 0 t := by
  apply Prod.ext
  · change 55+25*(2*mix ((xCut i-30)/50) ((xCut (i+1)-30)/50) t.val-1)=
      mix (xCut i) (xCut (i+1)) t.val
    unfold mix
    ring
  · norm_num [outerPoint,bottom,horizontalPoint,yCut]

theorem top_reparam (i : ℕ) (t : Interval) :
    outerPoint (top (reparam i t))=horizontalPoint i 1 t := by
  apply Prod.ext
  · change 55+25*(2*mix ((xCut i-30)/50) ((xCut (i+1)-30)/50) t.val-1)=
      mix (xCut i) (xCut (i+1)) t.val
    unfold mix
    ring
  · norm_num [outerPoint,top,horizontalPoint,yCut]

theorem right_param (t : Interval) :
    outerPoint (right t)=verticalPoint 3 0 t := by
  apply Prod.ext
  · norm_num [outerPoint,right,verticalPoint,xCut]
  · change 110+10*(2*t.val-1)=mix 100 120 t.val
    unfold mix
    ring

theorem left_param (t : Interval) :
    outerPoint (left t)=verticalPoint 0 0 t := by
  apply Prod.ext
  · norm_num [outerPoint,left,verticalPoint,xCut]
  · change 110+10*(2*t.val-1)=mix 100 120 t.val
    unfold mix
    ring

theorem bottom_path (i : ℕ) (t : Interval) :
    horizontalPath i 0 t=perimeterCharacter (bottom (reparam i t)) := by
  symm
  rw [perimeterCharacter,Function.comp_apply,outer_character]
  apply congrArg (QuaternionCharacter.polygonCharacter P)
  apply Subtype.ext
  change graphPoint (outerPoint (bottom (reparam i t)))=graphPoint (horizontalPoint i 0 t)
  rw [bottom_reparam]

theorem top_path (i : ℕ) (t : Interval) :
    horizontalPath i 1 t=perimeterCharacter (top (reparam i t)) := by
  symm
  rw [perimeterCharacter,Function.comp_apply,outer_character]
  apply congrArg (QuaternionCharacter.polygonCharacter P)
  apply Subtype.ext
  change graphPoint (outerPoint (top (reparam i t)))=graphPoint (horizontalPoint i 1 t)
  rw [top_reparam]

theorem right_path (t : Interval) :
    verticalPath 3 0 t=perimeterCharacter (right t) := by
  symm
  rw [perimeterCharacter,Function.comp_apply,outer_character]
  apply congrArg (QuaternionCharacter.polygonCharacter P)
  apply Subtype.ext
  change graphPoint (outerPoint (right t))=graphPoint (verticalPoint 3 0 t)
  rw [right_param]

theorem left_path (t : Interval) :
    verticalPath 0 0 t=perimeterCharacter (left t) := by
  symm
  rw [perimeterCharacter,Function.comp_apply,outer_character]
  apply congrArg (QuaternionCharacter.polygonCharacter P)
  apply Subtype.ext
  change graphPoint (outerPoint (left t))=graphPoint (verticalPoint 0 0 t)
  rw [left_param]

/-- Additivity for this actual three-part subdivision, derived by
restricting one lift of the whole path. -/
theorem subdivision (f : Interval → Circle) (hf : Continuous f) :
    (∑ i ∈ Finset.range 3, phaseChange (f ∘ reparam i) (hf.comp (reparam_continuous i)))=
      phaseChange f hf := by
  obtain ⟨a,ha,he⟩ := path_lift f hf
  have h (i : ℕ) : phaseChange (f ∘ reparam i) (hf.comp (reparam_continuous i))=
      a (cutT (i+1))-a (cutT i) := by
    have hh := phaseChange_eq (f ∘ reparam i) (hf.comp (reparam_continuous i))
      (a ∘ reparam i) (ha.comp (reparam_continuous i)) (fun t => he (reparam i t))
    simpa [Function.comp_apply,reparam_hi,reparam_lo] using hh
  simp only [h,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [phaseChange_eq f hf a ha he,cutT_lo,cutT_hi]
  ring

theorem bottom_sum :
    (∑ i ∈ Finset.range 3,H redGrid i 0)=
      phaseChange (perimeterCharacter ∘ bottom) (perimeterCharacter_continuous.comp bottom_continuous) := by
  rw [← subdivision (perimeterCharacter ∘ bottom) (perimeterCharacter_continuous.comp bottom_continuous)]
  apply Finset.sum_congr rfl
  intro i _
  exact phaseChange_congr _ _ (bottom_path i)

theorem top_sum :
    (∑ i ∈ Finset.range 3,H redGrid i 1)=
      phaseChange (perimeterCharacter ∘ top) (perimeterCharacter_continuous.comp top_continuous) := by
  rw [← subdivision (perimeterCharacter ∘ top) (perimeterCharacter_continuous.comp top_continuous)]
  apply Finset.sum_congr rfl
  intro i _
  exact phaseChange_congr _ _ (top_path i)

theorem outer_comparison :
    outerChange redGrid 3 1=changeAngle perimeterCharacter perimeterCharacter_continuous := by
  unfold outerChange
  rw [Finset.sum_sub_distrib,bottom_sum,top_sum,Finset.sum_range_one]
  have hr : V redGrid 3 0=phaseChange (perimeterCharacter ∘ right)
      (perimeterCharacter_continuous.comp right_continuous) :=
    phaseChange_congr _ _ right_path
  have hl : V redGrid 0 0=phaseChange (perimeterCharacter ∘ left)
      (perimeterCharacter_continuous.comp left_continuous) :=
    phaseChange_congr _ _ left_path
  rw [hr,hl]
  change _ = phaseChange (perimeterCharacter ∘ bottom) _+phaseChange (perimeterCharacter ∘ right) _-
    phaseChange (perimeterCharacter ∘ top) _-phaseChange (perimeterCharacter ∘ left) _
  ring

/-- A unit outer circulation forces the exponent of the actual red
longitude to be +1 in the original coordinates. -/
theorem reciprocal_from_outer (h : outerChange redGrid 3 1=2*Real.pi) :
    ∃ a : Circle → ℝ,Continuous a ∧ ∀ w,redCharacter w=w*unitExp (a w) := by
  obtain ⟨k,l,⟨c⟩⟩ := boundary_character_exists
    (fun b => redCharacter b.2) (redCharacter_continuous.comp continuous_snd)
  let a (w : Circle) := c.correction (1,w)
  have ha : Continuous a := c.continuous_correction.comp (continuous_const.prodMk continuous_id)
  have he (w : Circle) : redCharacter w=w^l*unitExp (a w) := by
    have hh := c.formula (1,w)
    simpa [a] using hh
  have hf : changeAngle perimeterCharacter perimeterCharacter_continuous=
      changeAngle (fun p => (SquarePhaseDegree.phase p)^l) (phase_continuous.zpow l) :=
    correction_invariant _ _ _ _ (a ∘ SquarePhaseDegree.phase) (ha.comp phase_continuous) (fun p => he (SquarePhaseDegree.phase p))
  rw [changeAngle_pow,square_degree,← outer_comparison,h] at hf
  have hl : l=1 := by
    have hp := Real.pi_pos
    exact_mod_cast (show (l:ℝ)=1 by nlinarith)
  refine ⟨a,ha,?_⟩
  intro w
  simpa [hl] using he w

#print axioms redCore_continuous
#print axioms round_outer
#print axioms outerSphere
#print axioms outer_character
#print axioms subdivision
#print axioms bottom_sum
#print axioms top_sum
#print axioms outer_comparison
#print axioms reciprocal_from_outer
end KnotGeometry.RedPerimeterDegree
