import KnotGeometry.BlueFilledCollar
import KnotGeometry.BlueMeridianChart

/-! A genuine open 3D chart in the actual enlarged upper filling
collar. Its central square maps radially to the disk of radius 3/4,
so there is room on every side of that disk. Its right side is the
actual marked preferred longitude, and outward continuations of
its right corners are the exact radial extensions at the marked
endpoints. The transverse coordinate is a genuine open semicircle
chart of the second factor, not a collapsed surface. -/
noncomputable section
namespace KnotGeometry.SquareRadialScale
open Set PolygonCycle
open SquarePhaseDegree (Perimeter right)
open RadialDiskChart
open scoped Topology
set_option maxHeartbeats 6000000

def shrinkTime (s : ℝ) (hs : 0≤s) (hs' : s≤1) (t : Time) : Time :=
  ⟨1/2+s*(t.val-1/2),by
    have h₀ : 0≤s*t.val := mul_nonneg hs t.property.1
    have h₁ : s*t.val≤s := by simpa using mul_le_mul_of_nonneg_left t.property.2 hs
    constructor <;> linarith⟩

def shrink (s : ℝ) (hs : 0≤s) (hs' : s≤1) (p : Rect) : Rect :=
  (shrinkTime s hs hs' p.1,shrinkTime s hs hs' p.2)

theorem xy_shrink (s : ℝ) (hs : 0≤s) (hs' : s≤1) (p : Rect) :
    xy (shrink s hs hs' p)=(s*(xy p).1,s*(xy p).2) := by
  apply Prod.ext
  · change 2*(1/2+s*(p.1.val-1/2))-1=s*(2*p.1.val-1)
    ring
  · change 2*(1/2+s*(p.2.val-1/2))-1=s*(2*p.2.val-1)
    ring

theorem r_shrink (s : ℝ) (hs : 0≤s) (hs' : s≤1) (p : Rect) :
    r (shrink s hs hs' p)=s*r p := by
  unfold r
  rw [xy_shrink]
  simp only [Prod.fst,Prod.snd,abs_mul,abs_of_nonneg hs]
  rcases le_total |(xy p).1| |(xy p).2| with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hs)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hs)]

theorem direction_shrink (s : ℝ) (hs : 0<s) (hs' : s≤1) (p : Rect) :
    direction (shrink s hs.le hs' p)=direction p := by
  by_cases h : r p=0
  · have hh : r (shrink s hs.le hs' p)=0 := by rw [r_shrink,h,mul_zero]
    simp [direction,h,hh]
  have hh : r (shrink s hs.le hs' p)≠0 := by
    rw [r_shrink]
    exact mul_ne_zero hs.ne' h
  apply Subtype.ext
  rw [direction_value _ hh,direction_value _ h,xy_shrink,r_shrink]
  apply Prod.ext <;> dsimp only <;> field_simp [hs.ne',h] <;> ring

theorem disk_shrink (B : Perimeter ≃ₜ Circle) (s : ℝ) (hs : 0<s) (hs' : s≤1) (p : Rect) :
    (diskChart B (shrink s hs.le hs' p)).val=s • (diskChart B p).val := by
  change diskVal B (shrink s hs.le hs' p)=s • diskVal B p
  unfold diskVal
  rw [r_shrink,direction_shrink s hs hs' p,mul_smul]

theorem right_radial (B : Perimeter ≃ₜ Circle) (s : ℝ) (hs : 0<s) (hs' : s≤1) (v : Time) :
    (diskChart B (shrink s hs.le hs' (oneTime,v))).val=s • (B (right v)).val := by
  rw [disk_shrink B s hs hs' (oneTime,v),chart_right]
  rfl

#print axioms xy_shrink
#print axioms r_shrink
#print axioms direction_shrink
#print axioms disk_shrink
#print axioms right_radial
end KnotGeometry.SquareRadialScale

namespace KnotGeometry.CircleNormalChart
open Set SolidTorusExtension CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000

def base (w : ℝ) : ℂ := ⟨-1,w⟩
theorem base_nonzero (w : ℝ) : base w≠0 := by
  intro h
  have hh := congrArg Complex.re h
  change (-1:ℝ)=0 at hh
  norm_num at hh
theorem base_continuous : Continuous base := by
  have h : base=(fun w : ℝ => (-1:ℂ)+(w:ℂ)*Complex.I) := by
    funext w
    apply Complex.ext <;> simp [base]
  rw [h]
  fun_prop

def angle (w : ℝ) : Circle := unitFactor (base w) (base_nonzero w)

theorem angle_continuous : Continuous angle := continuous_unitFactor base base_continuous base_nonzero

theorem angle_scaled (w : ℝ) : ‖base w‖ • (angle w).val=base w := by
  change ‖base w‖ • (base w/(‖base w‖:ℂ))=base w
  rw [Complex.real_smul]
  have hn : (↑‖base w‖ : ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr (base_nonzero w))
  field_simp [hn] <;> ring

theorem angle_re (w : ℝ) : (angle w).val.re<0 := by
  have hh := congrArg Complex.re (angle_scaled w)
  rw [Complex.smul_re,smul_eq_mul] at hh
  change ‖base w‖*(angle w).val.re=(-1:ℝ) at hh
  by_contra hn
  nlinarith [mul_nonneg (norm_nonneg (base w)) (le_of_not_gt hn)]

def semicircle : Set Circle := {u | u.val.re<0}
theorem semicircle_open : IsOpen semicircle :=
  isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const

abbrev Half := ↥semicircle

def slope (u : Half) : ℝ := -u.val.val.im/u.val.val.re

theorem slope_angle (w : ℝ) :
    slope ⟨angle w,angle_re w⟩=w := by
  have hr := congrArg Complex.re (angle_scaled w)
  have hi := congrArg Complex.im (angle_scaled w)
  rw [Complex.smul_re,smul_eq_mul] at hr
  rw [Complex.smul_im,smul_eq_mul] at hi
  change ‖base w‖*(angle w).val.re=(-1:ℝ) at hr
  change ‖base w‖*(angle w).val.im=w at hi
  change -(angle w).val.im/(angle w).val.re=w
  apply (div_eq_iff (angle_re w).ne).mpr
  have hh : ‖base w‖*(-(angle w).val.im-w*(angle w).val.re)=0 := by
    linear_combination -hi-w*hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr (base_nonzero w)))

theorem angle_slope (u : Half) : angle (slope u)=u.val := by
  have hr : u.val.val.re<0 := u.property
  let a : ℝ := -1/u.val.val.re
  have ha : 0<a := div_pos_of_neg_of_neg (by norm_num) hr
  have hh : base (slope u)=a • u.val.val := by
    apply Complex.ext
    · change (-1:ℝ)=(a • u.val.val).re
      rw [Complex.smul_re,smul_eq_mul]
      dsimp [a]
      field_simp [hr.ne]
    · change -u.val.val.im/u.val.val.re=(a • u.val.val).im
      rw [Complex.smul_im,smul_eq_mul]
      dsimp [a]
      field_simp [hr.ne] <;> ring
  unfold angle
  rw [show unitFactor (base (slope u)) (base_nonzero (slope u)) =
    unitFactor (a • u.val.val) (by rw [← hh]; exact base_nonzero _) by
      apply Subtype.ext
      change base (slope u)/(‖base (slope u)‖:ℂ)=
        (a • u.val.val)/(‖a • u.val.val‖:ℂ)
      rw [hh]]
  exact unit_scaled_circle a ha u.val _

def chart : ℝ ≃ₜ Half where
  toFun := fun w => ⟨angle w,angle_re w⟩
  invFun := slope
  left_inv := slope_angle
  right_inv := fun u => Subtype.ext (angle_slope u)
  continuous_toFun := angle_continuous.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun u : Half => u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((Complex.continuous_im.comp h).neg).div
      (Complex.continuous_re.comp h) (fun u => (show u.val.val.re<0 from u.property).ne)

theorem angle_zero : angle 0=(-1:Circle) := by
  have h : base 0=(1:ℝ) • (-1:Circle).val := by
    apply Complex.ext <;> simp [base]
  unfold angle
  have he : unitFactor (base 0) (base_nonzero 0)=
    unitFactor ((1:ℝ) • (-1:Circle).val) (by rw [← h]; exact base_nonzero 0) := by
      apply Subtype.ext
      change base 0/(‖base 0‖:ℂ)=
        ((1:ℝ) • (-1:Circle).val)/(‖(1:ℝ) • (-1:Circle).val‖:ℂ)
      rw [h]
  rw [he]
  exact unit_scaled_circle 1 zero_lt_one (-1) _

#print axioms angle_scaled
#print axioms angle_re
#print axioms slope_angle
#print axioms angle_slope
#print axioms chart
#print axioms angle_zero
end KnotGeometry.CircleNormalChart

namespace KnotGeometry.BlueRadialCollarChart
open Set PolygonCycle FramedTubes FramingCoordinates
open SlabMoves (Space)
open BlueEnlargedUpper BlueActualDetour BlueFilledCollar
open SquareRadialScale
open scoped Topology
set_option maxHeartbeats 6000000

def scale : ℝ := 3/4
theorem scale_pos : 0<scale := by norm_num [scale]
theorem scale_lt : scale<1 := by norm_num [scale]

def coord (x : ℝ) : ℝ := 1/2+scale*(x-1/2)
def back (x : ℝ) : ℝ := 1/2+(x-1/2)/scale

theorem coord_back (x : ℝ) : coord (back x)=x := by unfold coord back scale; ring
theorem back_coord (x : ℝ) : back (coord x)=x := by unfold coord back scale; ring

def domain : Set Space := {p | 0<coord p.1.1 ∧ coord p.1.1<1 ∧
  0<coord p.1.2 ∧ coord p.1.2<1}
theorem domain_open : IsOpen domain := by
  have hc : Continuous coord := by unfold coord; fun_prop
  exact (isOpen_lt continuous_const (hc.comp continuous_fst.fst)).inter
    ((isOpen_lt (hc.comp continuous_fst.fst) continuous_const).inter
    ((isOpen_lt continuous_const (hc.comp continuous_fst.snd)).inter
    (isOpen_lt (hc.comp continuous_fst.snd) continuous_const)))

abbrev Model := ↥domain

def toRect (p : Model) : DetourDisk.Rectangle :=
  (⟨coord p.val.1.1,p.property.1.le,p.property.2.1.le⟩,
   ⟨coord p.val.1.2,p.property.2.2.1.le,p.property.2.2.2.le⟩)

theorem toRect_continuous : Continuous toRect := by
  have hc : Continuous coord := by unfold coord; fun_prop
  exact ((hc.comp (continuous_fst.fst.comp continuous_subtype_val)).subtype_mk _).prodMk
    ((hc.comp (continuous_fst.snd.comp continuous_subtype_val)).subtype_mk _)

theorem rect_interior (p : Model) : RadialDiskChart.r (toRect p)<1 := by
  unfold RadialDiskChart.r
  apply max_lt
  · apply abs_lt.mpr
    change -1<2*coord p.val.1.1-1 ∧ 2*coord p.val.1.1-1<1
    exact ⟨by linarith [p.property.1],by linarith [p.property.2.1]⟩
  · apply abs_lt.mpr
    change -1<2*coord p.val.1.2-1 ∧ 2*coord p.val.1.2-1<1
    exact ⟨by linarith [p.property.2.2.1],by linarith [p.property.2.2.2]⟩

def target : Set Torus := {t | ‖t.1.val‖<1 ∧ t.2.val.re<0}
theorem target_open : IsOpen target := by
  have h : Continuous (fun t : Torus => t.1.val) := continuous_subtype_val.comp continuous_fst
  have h' : Continuous (fun t : Torus => t.2.val.re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  exact (isOpen_lt h.norm continuous_const).inter (isOpen_lt h' continuous_const)

abbrev Target := ↥target

def toTarget (ρ : ℝ) (p : Model) : Target :=
  ⟨(BlueMeridianChart.chart ρ (toRect p),CircleNormalChart.angle p.val.2),by
    refine ⟨?_,CircleNormalChart.angle_re p.val.2⟩
    change ‖RadialDiskChart.diskVal (BlueMeridianChart.perimeter ρ) (toRect p)‖<1
    rw [RadialDiskChart.diskVal_norm]
    exact rect_interior p⟩

def fromTarget (ρ : ℝ) (t : Target) : Model := by
  let p := (BlueMeridianChart.chart ρ).symm t.val.1
  let w := CircleNormalChart.slope ⟨t.val.2,t.property.2⟩
  have hn : RadialDiskChart.r p<1 := by
    rw [← RadialDiskChart.diskVal_norm (BlueMeridianChart.perimeter ρ)]
    change ‖(BlueMeridianChart.chart ρ p).val‖<1
    rw [show BlueMeridianChart.chart ρ p=t.val.1 from (BlueMeridianChart.chart ρ).apply_symm_apply _]
    exact t.property.1
  have hx := abs_lt.mp ((RadialDiskChart.xy_bound p).1.trans_lt hn)
  have hy := abs_lt.mp ((RadialDiskChart.xy_bound p).2.trans_lt hn)
  change -1<2*p.1.val-1 ∧ 2*p.1.val-1<1 at hx
  change -1<2*p.2.val-1 ∧ 2*p.2.val-1<1 at hy
  refine ⟨((back p.1.val,back p.2.val),w),?_⟩
  change 0<coord (back p.1.val) ∧ coord (back p.1.val)<1 ∧
    0<coord (back p.2.val) ∧ coord (back p.2.val)<1
  rw [coord_back,coord_back]
  exact ⟨by linarith [hx.1],by linarith [hx.2],by linarith [hy.1],by linarith [hy.2]⟩

theorem from_to (ρ : ℝ) (p : Model) : fromTarget ρ (toTarget ρ p)=p := by
  apply Subtype.ext
  change ((back ((BlueMeridianChart.chart ρ).symm (BlueMeridianChart.chart ρ (toRect p))).1.val,
    back ((BlueMeridianChart.chart ρ).symm (BlueMeridianChart.chart ρ (toRect p))).2.val),
    CircleNormalChart.slope ⟨CircleNormalChart.angle p.val.2,_⟩)=p.val
  rw [Homeomorph.symm_apply_apply,CircleNormalChart.slope_angle]
  change ((back (coord p.val.1.1),back (coord p.val.1.2)),p.val.2)=p.val
  rw [back_coord,back_coord]

theorem rect_from (ρ : ℝ) (t : Target) :
    toRect (fromTarget ρ t)=(BlueMeridianChart.chart ρ).symm t.val.1 := by
  apply Prod.ext <;> apply Subtype.ext <;> exact coord_back _

theorem to_from (ρ : ℝ) (t : Target) : toTarget ρ (fromTarget ρ t)=t := by
  apply Subtype.ext
  apply Prod.ext
  · change BlueMeridianChart.chart ρ (toRect (fromTarget ρ t))=t.val.1
    rw [rect_from,Homeomorph.apply_symm_apply]
  · exact CircleNormalChart.angle_slope ⟨t.val.2,t.property.2⟩

theorem toTarget_continuous (ρ : ℝ) : Continuous (toTarget ρ) :=
  (((BlueMeridianChart.chart ρ).continuous.comp toRect_continuous).prodMk
    (CircleNormalChart.angle_continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem fromTarget_continuous (ρ : ℝ) : Continuous (fromTarget ρ) := by
  have hb : Continuous back := by unfold back; fun_prop
  have hp : Continuous (fun t : Target => (BlueMeridianChart.chart ρ).symm t.val.1) :=
    (BlueMeridianChart.chart ρ).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hw : Continuous (fun t : Target => (⟨t.val.2,t.property.2⟩ : CircleNormalChart.Half)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact (((hb.comp (continuous_subtype_val.comp hp.fst)).prodMk
    (hb.comp (continuous_subtype_val.comp hp.snd))).prodMk
      (CircleNormalChart.chart.symm.continuous.comp hw)).subtype_mk _

def coordinates (ρ : ℝ) : Model ≃ₜ Target where
  toFun := toTarget ρ
  invFun := fromTarget ρ
  left_inv := from_to ρ
  right_inv := to_from ρ
  continuous_toFun := toTarget_continuous ρ
  continuous_invFun := fromTarget_continuous ρ

variable (A : Enlarged)

def embed (p : Model) : Filled (upper A.D) :=
  (actualCollar A).tube () (coordinates A.D.ρ p).val

theorem embed_openEmbedding : Topology.IsOpenEmbedding (embed A) := by
  letI : CompactSpace Sphere3 := by
    have hc := isCompact_range meridionalSphere.continuous
    rw [meridionalSphere.surjective.range_eq] at hc
    exact ⟨hc⟩
  letI : CompactSpace (Exterior (upper A.D)) :=
    isCompact_iff_compactSpace.mp ((upper A.D).removed_open.isClosed_compl.isCompact)
  letI : CompactSpace (Filled (upper A.D)) := inferInstance
  letI : T2Space (Filled (upper A.D)) := ClosedSeam.filling_hausdorff (upper A.D)
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact ((actualCollar A).continuous_tube ()).comp
      (continuous_subtype_val.comp (coordinates A.D.ρ).continuous)
  · exact ((actualCollar A).injective_tube ()).comp
      (Subtype.val_injective.comp (coordinates A.D.ρ).injective)
  · intro U hU
    let S : Set Torus := Subtype.val '' ((coordinates A.D.ρ) '' U)
    have hS : IsOpen S := target_open.isOpenMap_subtype_val _
      ((coordinates A.D.ρ).isOpenMap _ hU)
    have hsub : S⊆tubeInterior := by
      rintro t ⟨u,_,rfl⟩
      exact u.property.1
    have he : embed A '' U=(actualCollar A).tube () '' S := by
      unfold embed S
      rw [← Set.image_comp,← Set.image_comp]
      rfl
    rw [he]
    exact LocalTubeCancellation.open_image (actualCollar A) S hS hsub

theorem rect_domain (p : Space)
    (hp : 0≤p.1.1 ∧ p.1.1≤1 ∧ 0≤p.1.2 ∧ p.1.2≤1 ∧ p.2=0) :
    p∈domain := by
  change 0<coord p.1.1 ∧ coord p.1.1<1 ∧ 0<coord p.1.2 ∧ coord p.1.2<1
  unfold coord scale
  exact ⟨by linarith [hp.1],by linarith [hp.2.1],
    by linarith [hp.2.2.1],by linarith [hp.2.2.2.1]⟩

def rightPoint (v : Time) : Model :=
  ⟨((1,v.val),0),rect_domain _ ⟨by norm_num,by norm_num,v.property.1,v.property.2,rfl⟩⟩

theorem right_rect (v : Time) :
    toRect (rightPoint v)=shrink scale scale_pos.le scale_lt.le (oneTime,v) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem right_value (v : Time) :
    (coordinates A.D.ρ (rightPoint v)).val.1.val=scale • (longitude A.D v).val ∧
    (coordinates A.D.ρ (rightPoint v)).val.2=(-1:Circle) := by
  constructor
  · change (BlueMeridianChart.chart A.D.ρ (toRect (rightPoint v))).val=_
    rw [right_rect]
    change (RadialDiskChart.diskChart (BlueMeridianChart.perimeter A.D.ρ)
      (shrink scale scale_pos.le scale_lt.le (oneTime,v))).val=_
    rw [right_radial _ scale scale_pos scale_lt.le v,BlueMeridianChart.perimeter_right]
    rfl
  · exact CircleNormalChart.angle_zero

#print axioms coordinates
#print axioms embed_openEmbedding
#print axioms right_rect
#print axioms right_value
end KnotGeometry.BlueRadialCollarChart
