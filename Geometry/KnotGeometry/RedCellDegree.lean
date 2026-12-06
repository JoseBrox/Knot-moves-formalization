import KnotGeometry.RedLocalNormal
import KnotGeometry.SquarePhaseDegree
import KnotGeometry.PuncturedTubeCharacter

/-! Compute the actual circulation around each of the three punctures.
The square is chosen inside the independently constructed local miter
chart. Its character differs from the meridional normal SquarePhaseDegree.phase by a
single-valued continuous correction. Compare that SquarePhaseDegree.phase with the
appropriate rotated or reflected square direction, using exact signs
on the zero-real-normal line. -/
noncomputable section
namespace KnotGeometry.RedCellDegree
open Set PolygonCycle PolygonRealization GraphDisks
open RedPunctureGrid RedLocalNormal
open BoundaryDegree GlobalFraming FramingCoordinates QuaternionCharacter
open MiterTube RectilinearFrames
open PerimeterHomotopy PuncturedGridDegree SquarePhaseDegree
open SolidTorusExtension
open ComplexConjugate

def cellCharacter (i : Fin 3) (p : RectangleShrink.Punctured (cell i)) : Circle :=
  polygonCharacter P ⟨graphPoint p.val,cell_no_other_punctures i p.val p.property.1 p.property.2⟩
theorem cellCharacter_continuous (i : Fin 3) : Continuous (cellCharacter i) :=
  (polygonCharacter_continuous P).comp ((graphPoint_continuous.comp continuous_subtype_val).subtype_mk _)

def centeredPoint {i : Fin 3} (S : RectangleShrink.Size (cell i)) (p : Perimeter) : R2 :=
  ((puncture i).1+S.δ*p.val.1,(puncture i).2+S.δ*p.val.2)
theorem centeredPoint_continuous {i : Fin 3} (S : RectangleShrink.Size (cell i)) :
    Continuous (centeredPoint S) := by
  unfold centeredPoint
  fun_prop

theorem centered_small {i : Fin 3} (S : RectangleShrink.Size (cell i)) (p : Perimeter) :
    centeredPoint S p∈RectangleShrink.smallSquare (cell i) S := by
  obtain ⟨hx,hy⟩ := bound p
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  change (puncture i).1-S.δ≤(puncture i).1+S.δ*p.val.1 ∧
      (puncture i).1+S.δ*p.val.1≤(puncture i).1+S.δ ∧
      (puncture i).2-S.δ≤(puncture i).2+S.δ*p.val.2 ∧
      (puncture i).2+S.δ*p.val.2≤(puncture i).2+S.δ
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤p.val.1+1 by linarith)]
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤1-p.val.1 by linarith)]
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤p.val.2+1 by linarith)]
  · nlinarith [mul_nonneg S.pos.le (show 0≤1-p.val.2 by linarith)]

theorem centered_inside {i : Fin 3} (S : RectangleShrink.Size (cell i)) (p : Perimeter) :
    cellInside i (centeredPoint S p) := by
  obtain ⟨hl,hr,hb,ht⟩ := centered_small S p
  exact ⟨S.left.trans hl,hr.trans S.right,S.bottom.trans hb,ht.trans S.top⟩

theorem centered_ne {i : Fin 3} (S : RectangleShrink.Size (cell i)) (p : Perimeter) :
    centeredPoint S p≠puncture i := by
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (puncture i).1+S.δ*p.val.1=(puncture i).1 at hx
  change (puncture i).2+S.δ*p.val.2=(puncture i).2 at hy
  have h1 : p.val.1=0 := (mul_eq_zero.mp (show S.δ*p.val.1=0 by linarith)).resolve_left S.pos.ne'
  have h2 : p.val.2=0 := (mul_eq_zero.mp (show S.δ*p.val.2=0 by linarith)).resolve_left S.pos.ne'
  have h := (square_mem p.val).mp p.property
  rw [h1,h2] at h
  norm_num at h

def centered {i : Fin 3} (S : RectangleShrink.Size (cell i)) (p : Perimeter) :
    RectangleShrink.Punctured (cell i) :=
  ⟨centeredPoint S p,centered_inside S p,centered_ne S p⟩

def smallCharacter {i : Fin 3} (S : RectangleShrink.Size (cell i)) : Perimeter → Circle :=
  cellCharacter i ∘ centered S

theorem smallCharacter_continuous {i : Fin 3} (S : RectangleShrink.Size (cell i)) :
    Continuous (smallCharacter S) :=
  (cellCharacter_continuous i).comp ((centeredPoint_continuous S).subtype_mk _)

theorem initial_circulation (i : Fin 3) (S : RectangleShrink.Size (cell i)) :
    loopChange (loopAt (RectangleShrink.homotopy (cell i) S (cellCharacter i)
      (cellCharacter_continuous i)) lo)=circulation redGrid i.val 0 := by
  let L := RectangleShrink.homotopy (cell i) S (cellCharacter i) (cellCharacter_continuous i)
  have hb (t : Interval) : atTime L.bottom lo t=horizontalPath i.val 0 t := by
    apply congrArg (polygonCharacter P)
    apply Subtype.ext
    apply congrArg graphPoint
    exact RectangleShrink.bottom_initial (cell i) S t
  have hr (t : Interval) : atTime L.right lo t=verticalPath (i.val+1) 0 t := by
    apply congrArg (polygonCharacter P)
    apply Subtype.ext
    apply congrArg graphPoint
    exact RectangleShrink.right_initial (cell i) S t
  have ht (t : Interval) : atTime L.top lo t=horizontalPath i.val 1 t := by
    apply congrArg (polygonCharacter P)
    apply Subtype.ext
    apply congrArg graphPoint
    exact RectangleShrink.top_initial (cell i) S t
  have hl (t : Interval) : atTime L.left lo t=verticalPath i.val 0 t := by
    apply congrArg (polygonCharacter P)
    apply Subtype.ext
    apply congrArg graphPoint
    exact RectangleShrink.left_initial (cell i) S t
  change phaseChange (atTime L.bottom lo) _+phaseChange (atTime L.right lo) _-
    phaseChange (atTime L.top lo) _-phaseChange (atTime L.left lo) _ =
    phaseChange (horizontalPath i.val 0) _+phaseChange (verticalPath (i.val+1) 0) _-
    phaseChange (horizontalPath i.val 1) _-phaseChange (verticalPath i.val 0) _
  rw [phaseChange_congr _ _ hb,phaseChange_congr _ _ hr,
    phaseChange_congr _ _ ht,phaseChange_congr _ _ hl]

theorem final_circulation (i : Fin 3) (S : RectangleShrink.Size (cell i)) :
    loopChange (loopAt (RectangleShrink.homotopy (cell i) S (cellCharacter i)
      (cellCharacter_continuous i)) hi)=changeAngle (smallCharacter S) (smallCharacter_continuous S) := by
  let L := RectangleShrink.homotopy (cell i) S (cellCharacter i) (cellCharacter_continuous i)
  have hb (t : Interval) : atTime L.bottom hi t=smallCharacter S (SquarePhaseDegree.bottom t) := by
    apply congrArg (cellCharacter i)
    apply Subtype.ext
    rw [RectangleShrink.bottom_final]
    apply Prod.ext
    · change mix ((puncture i).1-S.δ) ((puncture i).1+S.δ) t.val =
        (puncture i).1+S.δ*linear t
      unfold mix linear
      ring
    · change (puncture i).2-S.δ=(puncture i).2+S.δ*(-1)
      ring
  have hr (t : Interval) : atTime L.right hi t=smallCharacter S (SquarePhaseDegree.right t) := by
    apply congrArg (cellCharacter i)
    apply Subtype.ext
    rw [RectangleShrink.right_final]
    apply Prod.ext
    · change (puncture i).1+S.δ=(puncture i).1+S.δ*1
      ring
    · change mix ((puncture i).2-S.δ) ((puncture i).2+S.δ) t.val =
        (puncture i).2+S.δ*linear t
      unfold mix linear
      ring
  have ht (t : Interval) : atTime L.top hi t=smallCharacter S (SquarePhaseDegree.top t) := by
    apply congrArg (cellCharacter i)
    apply Subtype.ext
    rw [RectangleShrink.top_final]
    apply Prod.ext
    · change mix ((puncture i).1-S.δ) ((puncture i).1+S.δ) t.val =
        (puncture i).1+S.δ*linear t
      unfold mix linear
      ring
    · change (puncture i).2+S.δ=(puncture i).2+S.δ*1
      ring
  have hl (t : Interval) : atTime L.left hi t=smallCharacter S (SquarePhaseDegree.left t) := by
    apply congrArg (cellCharacter i)
    apply Subtype.ext
    rw [RectangleShrink.left_final]
    apply Prod.ext
    · change (puncture i).1-S.δ=(puncture i).1+S.δ*(-1)
      ring
    · change mix ((puncture i).2-S.δ) ((puncture i).2+S.δ) t.val =
        (puncture i).2+S.δ*linear t
      unfold mix linear
      ring
  change phaseChange (atTime L.bottom hi) _+phaseChange (atTime L.right hi) _-
    phaseChange (atTime L.top hi) _-phaseChange (atTime L.left hi) _ =
    phaseChange (smallCharacter S ∘ SquarePhaseDegree.bottom) _+
    phaseChange (smallCharacter S ∘ SquarePhaseDegree.right) _-
    phaseChange (smallCharacter S ∘ SquarePhaseDegree.top) _-
    phaseChange (smallCharacter S ∘ SquarePhaseDegree.left) _
  rw [phaseChange_congr _ ((smallCharacter_continuous S).comp bottom_continuous) hb,
    phaseChange_congr _ ((smallCharacter_continuous S).comp right_continuous) hr,
    phaseChange_congr _ ((smallCharacter_continuous S).comp top_continuous) ht,
    phaseChange_congr _ ((smallCharacter_continuous S).comp left_continuous) hl]

theorem shrink_circulation (i : Fin 3) (S : RectangleShrink.Size (cell i)) :
    circulation redGrid i.val 0=changeAngle (smallCharacter S) (smallCharacter_continuous S) := by
  have h := RectangleShrink.shrink_preserves_degree (cell i) S (cellCharacter i) (cellCharacter_continuous i)
  rw [initial_circulation i S,final_circulation i S] at h
  exact h.symm

def tubeCharacter (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ))
    (p : PuncturedTubeCharacter.Punctured) : Circle :=
  polygonCharacter P ⟨tube blackFrames ρ p.val,
    BlackMeridianBoundary.tube_off_core ρ hi p.val.1
      (fun he => p.property (congrArg Subtype.val he)) p.val.2⟩

theorem tubeCharacter_continuous (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ)) :
    Continuous (tubeCharacter ρ hi) :=
  (polygonCharacter_continuous P).comp
    (((tube_continuous blackFrames ρ).comp continuous_subtype_val).subtype_mk _)

def localPoint {ρ : ℝ} {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) :
    Local ρ i :=
  ⟨centeredPoint S p,hS (centered_small S p)⟩

def localFamily {ρ : ℝ} (hρ : 0<ρ) {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) :
    PuncturedTubeCharacter.Punctured :=
  ⟨localTube ρ hρ i (localPoint S hS p),
    local_normal_nonzero ρ hρ i _ (centered_inside S p) (centered_ne S p)⟩

theorem localFamily_continuous {ρ : ℝ} (hρ : 0<ρ) {i : Fin 3}
    (S : RectangleShrink.Size (cell i)) (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) :
    Continuous (localFamily hρ S hS) :=
  ((localTube_continuous ρ hρ i).comp ((centeredPoint_continuous S).subtype_mk _)).subtype_mk _

theorem localFamily_character {ρ : ℝ} (hρ : 0<ρ) (hi : Function.Injective (tube blackFrames ρ))
    {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) :
    smallCharacter S p=tubeCharacter ρ hi (localFamily hρ S hS p) := by
  apply congrArg (polygonCharacter P)
  apply Subtype.ext
  exact (localTube_value ρ hρ i (localPoint S hS p)).symm

def localLongitude {ρ : ℝ} {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) : ℝ :=
  2*Real.pi*(timeCoord (edge i) (localTime ρ i (localPoint S hS p)) / period P.n)

theorem localLongitude_continuous {ρ : ℝ} {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) :
    Continuous (localLongitude S hS) := by
  have hn := (local_normal_continuous ρ i).comp ((centeredPoint_continuous S).subtype_mk (fun p => hS (centered_small S p)))
  unfold localLongitude timeCoord
  change Continuous (fun p : Perimeter => 2*Real.pi*
    (((edge i).val+(normal i (centeredPoint S p)).1)/period P.n))
  exact continuous_const.mul ((continuous_const.add hn.fst).div_const _)

theorem localLongitude_value {ρ : ℝ} (hρ : 0<ρ) {i : Fin 3}
    (S : RectangleShrink.Size (cell i)) (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i)
    (p : Perimeter) :
    (PuncturedTubeCharacter.angular (localFamily hρ S hS p)).2=unitExp (localLongitude S hS p) := by
  change AddCircle.homeomorphCircle (period_pos P.n).ne'
    (↑(timeCoord (edge i) (localTime ρ i (localPoint S hS p))) : AddCircle (period P.n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  congr 1
  unfold localLongitude
  ring

def normalPhase {ρ : ℝ} (hρ : 0<ρ) {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) : Circle :=
  (PuncturedTubeCharacter.angular (localFamily hρ S hS p)).1
theorem normalPhase_continuous {ρ : ℝ} (hρ : 0<ρ) {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) :
    Continuous (normalPhase hρ S hS) :=
  continuous_fst.comp (PuncturedTubeCharacter.angular_continuous.comp (localFamily_continuous hρ S hS))

theorem normal_correction {ρ : ℝ} (hρ : 0<ρ) (hi : Function.Injective (tube blackFrames ρ))
    {i : Fin 3} (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) :
    changeAngle (smallCharacter S) (smallCharacter_continuous S)=
      changeAngle (normalPhase hρ S hS) (normalPhase_continuous hρ S hS) := by
  obtain ⟨l,⟨c⟩⟩ := BlackMeridianBoundary.black_boundary_degrees ρ hρ hi
  have hc : BoundaryCharacter (tubeCharacter ρ hi ∘ PuncturedTubeCharacter.boundaryPoint) 1 l := c
  obtain ⟨a,ha,he⟩ := PuncturedTubeCharacter.normal_family_character
    (tubeCharacter ρ hi) (tubeCharacter_continuous ρ hi) hc
    (localFamily hρ S hS) (localFamily_continuous hρ S hS)
    (localLongitude S hS) (localLongitude_continuous S hS) (localLongitude_value hρ S hS)
  apply correction_invariant _ _ _ _ a ha
  intro p
  exact (localFamily_character hρ hi S hS p).trans (he p)

def ideal (i : Fin 3) (p : Perimeter) : ℂ :=
  if i=0 then ⟨-p.val.1,p.val.2⟩ else if i=1 then ⟨-p.val.2,p.val.1⟩
  else ⟨p.val.2,-p.val.1⟩

theorem ideal_ne (i : Fin 3) (p : Perimeter) : ideal i p≠0 := by
  intro he
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  have h := (square_mem p.val).mp p.property
  fin_cases i <;> simp [ideal] at h1 h2 <;> simp [h1,h2] at h

def target (i : Fin 3) (p : Perimeter) : Circle := unitFactor (ideal i p) (ideal_ne i p)
theorem ideal0 (p : Perimeter) : ideal 0 p=(((quarter^2:Circle):ℂ)*conj (xy p.val)) := by
  rw [pow_two,Circle.coe_mul]
  apply Complex.ext <;> simp [ideal,xy,quarter,circleOf,Complex.I_sq,Complex.mul_re,Complex.mul_im]
theorem ideal1 (p : Perimeter) : ideal 1 p=quarter.val*xy p.val := by
  apply Complex.ext <;> simp [ideal,xy,quarter,circleOf,Complex.mul_re,Complex.mul_im]
theorem ideal2 (p : Perimeter) : ideal 2 p=((quarter⁻¹:Circle):ℂ)*xy p.val := by
  rw [Circle.coe_inv_eq_conj]
  apply Complex.ext <;> simp [ideal,xy,quarter,circleOf,Complex.mul_re,Complex.mul_im]

theorem factor_conj (z : ℂ) (hz : z≠0) (hn : conj z≠0) :
    unitFactor (conj z) hn=(unitFactor z hz)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj]
  change conj z/(‖conj z‖:ℂ)=conj (z/(‖z‖:ℂ))
  rw [Complex.norm_conj, map_div₀, Complex.conj_ofReal]

theorem factor_congr {z w : ℂ} (he : z=w) (hz : z≠0) (hw : w≠0) :
    unitFactor z hz=unitFactor w hw := by
  subst w
  rfl

theorem target0 (p : Perimeter) : target 0 p=quarter^2*(SquarePhaseDegree.phase p)⁻¹ := by
  have hn : conj (xy p.val)≠0 := by
    intro he
    exact xy_ne p (by simpa using congrArg conj he)
  calc
    _ = unitFactor (((quarter^2:Circle):ℂ)*conj (xy p.val))
        (mul_ne_zero (Circle.coe_ne_zero _) hn) := factor_congr (ideal0 p) _ _
    _ = quarter^2*unitFactor (conj (xy p.val)) hn := factor_mul _ _ _
    _ = _ := by rw [factor_conj _ (xy_ne p) hn] <;> rfl

theorem target1 (p : Perimeter) : target 1 p=quarter*SquarePhaseDegree.phase p := by
  calc
    _ = unitFactor (quarter.val*xy p.val)
        (mul_ne_zero (Circle.coe_ne_zero _) (xy_ne p)) := factor_congr (ideal1 p) _ _
    _ = _ := factor_mul _ _ _

theorem target2 (p : Perimeter) : target 2 p=quarter⁻¹*SquarePhaseDegree.phase p := by
  calc
    _ = unitFactor (((quarter⁻¹:Circle):ℂ)*xy p.val)
        (mul_ne_zero (Circle.coe_ne_zero _) (xy_ne p)) := factor_congr (ideal2 p) _ _
    _ = _ := factor_mul _ _ _

theorem target_continuous (i : Fin 3) : Continuous (target i) := by
  fin_cases i
  · change Continuous (target 0)
    rw [show target 0=(fun p : Perimeter => quarter^2*(SquarePhaseDegree.phase p)⁻¹) from funext target0]
    exact continuous_const.mul phase_continuous.inv
  · change Continuous (target 1)
    rw [show target 1=(fun p : Perimeter => quarter*SquarePhaseDegree.phase p) from funext target1]
    exact continuous_const.mul phase_continuous
  · change Continuous (target 2)
    rw [show target 2=(fun p : Perimeter => quarter⁻¹*SquarePhaseDegree.phase p) from funext target2]
    exact continuous_const.mul phase_continuous

theorem changeAngle_congr (F G : Perimeter → Circle) (hf : Continuous F)
    (hg : Continuous G) (h : F=G) : changeAngle F hf=changeAngle G hg := by
  subst G
  rfl

theorem target_degree (i : Fin 3) :
    changeAngle (target i) (target_continuous i)=
      (if i=0 then (-1:ℝ) else 1)*(2*Real.pi) := by
  fin_cases i
  · change changeAngle (target (0:Fin 3)) (target_continuous 0)=
      (if (0:Fin 3)=0 then (-1:ℝ) else 1)*(2*Real.pi)
    calc
      _ = changeAngle (fun p : Perimeter => quarter^2*(SquarePhaseDegree.phase p)⁻¹)
        (continuous_const.mul phase_continuous.inv) :=
        changeAngle_congr _ _ _ _ (funext target0)
      _ = changeAngle (fun p : Perimeter => (SquarePhaseDegree.phase p)⁻¹)
        phase_continuous.inv := changeAngle_const_mul _ _ _
      _ = _ := by
        have hh := changeAngle_pow SquarePhaseDegree.phase phase_continuous (-1)
        rw [square_degree] at hh
        simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,if_pos rfl] using hh
  · change changeAngle (target (1:Fin 3)) (target_continuous 1)=
      (if (1:Fin 3)=0 then (-1:ℝ) else 1)*(2*Real.pi)
    have hn : (1:Fin 3)≠0 := by decide
    calc
      _ = changeAngle (fun p : Perimeter => quarter*SquarePhaseDegree.phase p)
        (continuous_const.mul phase_continuous) :=
        changeAngle_congr _ _ _ _ (funext target1)
      _ = changeAngle SquarePhaseDegree.phase phase_continuous := changeAngle_const_mul _ _ _
      _ = _ := by rw [square_degree,if_neg hn,one_mul]
  · change changeAngle (target (2:Fin 3)) (target_continuous 2)=
      (if (2:Fin 3)=0 then (-1:ℝ) else 1)*(2*Real.pi)
    have hn : (2:Fin 3)≠0 := by decide
    calc
      _ = changeAngle (fun p : Perimeter => quarter⁻¹*SquarePhaseDegree.phase p)
        (continuous_const.mul phase_continuous) :=
        changeAngle_congr _ _ _ _ (funext target2)
      _ = changeAngle SquarePhaseDegree.phase phase_continuous := changeAngle_const_mul _ _ _
      _ = _ := by rw [square_degree,if_neg hn,one_mul]

theorem factors_not_opposite (z w : ℂ) (hz : z≠0) (hw : w≠0)
    (h : 0<z.re*w.re ∨ 0<z.im*w.im) :
    (unitFactor z hz : ℂ)≠ -(unitFactor w hw : ℂ) := by
  intro he
  have hnz := norm_pos_iff.mpr hz
  have hnw := norm_pos_iff.mpr hw
  rcases h with h|h
  · have hr := congrArg Complex.re he
    change (unitFactor z hz).val.re= -(unitFactor w hw).val.re at hr
    rw [factor_re,factor_re] at hr
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · linarith [div_pos a hnz,div_pos b hnw]
    · linarith [div_neg_of_neg_of_pos a hnz,div_neg_of_neg_of_pos b hnw]
  · have hr := congrArg Complex.im he
    change (unitFactor z hz).val.im= -(unitFactor w hw).val.im at hr
    rw [factor_im,factor_im] at hr
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · linarith [div_pos a hnz,div_pos b hnw]
    · linarith [div_neg_of_neg_of_pos a hnz,div_neg_of_neg_of_pos b hnw]

theorem square_other (p : Perimeter) :
    (p.val.1=0 → p.val.2≠0) ∧ (p.val.2=0 → p.val.1≠0) := by
  have h := (square_mem p.val).mp p.property
  constructor <;> intro hx hy <;> rw [hx,hy] at h <;> norm_num at h

theorem normal_agrees {ρ : ℝ} (hρ : 0<ρ) (i : Fin 3) (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) (p : Perimeter) :
    let z := (localDisk ρ hρ i (localPoint S hS p)).val
    0<z.re*(ideal i p).re ∨ 0<z.im*(ideal i p).im := by
  fin_cases i
  · by_cases hx : p.val.1=0
    · right
      have hy := (square_other p).1 hx
      have hnear := (localPoint S hS p).property.2.2.le
      change |(centeredPoint S p).2-108|≤1/10 at hnear
      have hzero : (centeredPoint S p).1=40 := by
        change 40+S.δ*p.val.1=40
        rw [hx]
        ring
      change 0<((normal 0 (centeredPoint S p)).2.2/ρ)*p.val.2
      rw [normal_im0 _ hzero hnear]
      change 0<((108+S.δ*p.val.2-108)/4/ρ)*p.val.2
      have he : ((108+S.δ*p.val.2-108)/4/ρ)*p.val.2=(S.δ/4/ρ)*p.val.2^2 := by ring
      rw [he]
      exact mul_pos (div_pos (div_pos S.pos (by norm_num)) hρ) (sq_pos_of_ne_zero hy)
    · left
      change 0<((normal 0 (centeredPoint S p)).2.1/ρ)*(-p.val.1)
      rw [normal_re0]
      change 0<((40-(40+S.δ*p.val.1))/ρ)*(-p.val.1)
      have he : ((40-(40+S.δ*p.val.1))/ρ)*(-p.val.1)=(S.δ/ρ)*p.val.1^2 := by ring
      rw [he]
      exact mul_pos (div_pos S.pos hρ) (sq_pos_of_ne_zero hx)
  · by_cases hy : p.val.2=0
    · right
      have hx := (square_other p).2 hy
      have hnear := (localPoint S hS p).property.2.1.le
      change |(centeredPoint S p).1-55|≤1/10 at hnear
      have hzero : (centeredPoint S p).2=110 := by
        change 110+S.δ*p.val.2=110
        rw [hy]
        ring
      change 0<((normal 1 (centeredPoint S p)).2.2/ρ)*p.val.1
      rw [normal_im1 _ hzero hnear]
      change 0<((55+S.δ*p.val.1-55)/5/ρ)*p.val.1
      have he : ((55+S.δ*p.val.1-55)/5/ρ)*p.val.1=(S.δ/5/ρ)*p.val.1^2 := by ring
      rw [he]
      exact mul_pos (div_pos (div_pos S.pos (by norm_num)) hρ) (sq_pos_of_ne_zero hx)
    · left
      change 0<((normal 1 (centeredPoint S p)).2.1/ρ)*(-p.val.2)
      rw [normal_re1]
      change 0<((110-(110+S.δ*p.val.2))/ρ)*(-p.val.2)
      have he : ((110-(110+S.δ*p.val.2))/ρ)*(-p.val.2)=(S.δ/ρ)*p.val.2^2 := by ring
      rw [he]
      exact mul_pos (div_pos S.pos hρ) (sq_pos_of_ne_zero hy)
  · by_cases hy : p.val.2=0
    · right
      have hx := (square_other p).2 hy
      have hnear := (localPoint S hS p).property.2.1.le
      change |(centeredPoint S p).1-220/3|≤1/10 at hnear
      have hzero : (centeredPoint S p).2=110 := by
        change 110+S.δ*p.val.2=110
        rw [hy]
        ring
      change 0<((normal 2 (centeredPoint S p)).2.2/ρ)*(-p.val.1)
      rw [normal_im2 _ hzero hnear]
      change 0<(-(3/10)*(220/3+S.δ*p.val.1-220/3)/ρ)*(-p.val.1)
      have he : (-(3/10)*(220/3+S.δ*p.val.1-220/3)/ρ)*(-p.val.1)=
        ((3/10)*S.δ/ρ)*p.val.1^2 := by ring
      rw [he]
      exact mul_pos (div_pos (mul_pos (by norm_num) S.pos) hρ) (sq_pos_of_ne_zero hx)
    · left
      change 0<((normal 2 (centeredPoint S p)).2.1/ρ)*p.val.2
      rw [normal_re2]
      change 0<((110+S.δ*p.val.2-110)/ρ)*p.val.2
      have he : ((110+S.δ*p.val.2-110)/ρ)*p.val.2=(S.δ/ρ)*p.val.2^2 := by ring
      rw [he]
      exact mul_pos (div_pos S.pos hρ) (sq_pos_of_ne_zero hy)

theorem normal_target {ρ : ℝ} (hρ : 0<ρ) (i : Fin 3) (S : RectangleShrink.Size (cell i))
    (hS : RectangleShrink.smallSquare (cell i) S⊆localSet ρ i) :
    changeAngle (normalPhase hρ S hS) (normalPhase_continuous hρ S hS)=
      changeAngle (target i) (target_continuous i) := by
  have hn (p : Perimeter) : (normalPhase hρ S hS p:ℂ)≠ -(target i p:ℂ) :=
    factors_not_opposite _ _ (localFamily hρ S hS p).property (ideal_ne i p) (normal_agrees hρ i S hS p)
  obtain ⟨a,ha,he⟩ := GraphPhaseComparison.continuous_phase_correction
    (normalPhase hρ S hS) (target i) (normalPhase_continuous hρ S hS) (target_continuous i) hn
  exact correction_invariant _ _ _ _ a ha he

/-- All three actual puncture circulations, including the reversed
passage at edge 58. No signed crossing count is used as a degree axiom. -/
theorem cell_degree (ρ : ℝ) (hρ : 0<ρ) (hi : Function.Injective (tube blackFrames ρ)) (i : Fin 3) :
    circulation redGrid i.val 0=(if i=0 then (-1:ℝ) else 1)*(2*Real.pi) := by
  obtain ⟨S,hS⟩ := small_square_exists ρ hρ i
  rw [shrink_circulation i S,normal_correction hρ hi S hS,normal_target hρ i S hS,target_degree]

theorem actual_outer_change :
    outerChange redGrid 3 1=2*Real.pi := by
  obtain ⟨ρ,hρ,_,h⟩ := black_reference_tube
  have hi := (h ρ hρ le_rfl).1
  rw [red_grid_sum]
  have h0 := cell_degree ρ hρ hi (0:Fin 3)
  have h1 := cell_degree ρ hρ hi (1:Fin 3)
  have h2 := cell_degree ρ hρ hi (2:Fin 3)
  norm_num at h0 h1 h2
  have hne : (2 : Fin 3) ≠ 0 := by decide
  simp only [if_neg hne] at h2
  rw [h0,h1,h2]
  ring

#print axioms centered_ne
#print axioms shrink_circulation
#print axioms localFamily_character
#print axioms localLongitude_value
#print axioms normal_correction
#print axioms target_degree
#print axioms normal_agrees
#print axioms normal_target
#print axioms cell_degree
#print axioms actual_outer_change
end KnotGeometry.RedCellDegree
