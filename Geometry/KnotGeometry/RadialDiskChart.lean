import KnotGeometry.SquarePhaseDegree
import KnotGeometry.PolygonCycle

/-! Extend any actual square-perimeter homeomorphism to a closed
disk homeomorphism by radial coordinates. In particular a prescribed
circle arc on the right side is preserved pointwise. Continuity at
the center is proved by the radius estimate, not assumed. -/
noncomputable section
namespace KnotGeometry.RadialDiskChart
open Set PolygonCycle
open SquarePhaseDegree (XY Perimeter squareSet square_mem bound right)
open scoped Topology

abbrev Rect := Time × Time

def xy (p : Rect) : XY := (2*p.1.val-1,2*p.2.val-1)
def r (p : Rect) : ℝ := max |(xy p).1| |(xy p).2|

theorem xy_continuous : Continuous xy := by unfold xy; fun_prop
theorem r_continuous : Continuous r := by
  unfold r
  exact xy_continuous.fst.abs.max xy_continuous.snd.abs

theorem r_nonneg (p : Rect) : 0≤r p := (abs_nonneg _).trans (le_max_left _ _)
theorem xy_bound (p : Rect) : |(xy p).1|≤r p ∧ |(xy p).2|≤r p :=
  ⟨le_max_left _ _,le_max_right _ _⟩
theorem r_le_one (p : Rect) : r p≤1 := by
  apply max_le
  · apply abs_le.mpr
    change -1≤2*p.1.val-1 ∧ 2*p.1.val-1≤1
    constructor <;> linarith [p.1.property.1,p.1.property.2]
  · apply abs_le.mpr
    change -1≤2*p.2.val-1 ∧ 2*p.2.val-1≤1
    constructor <;> linarith [p.2.property.1,p.2.property.2]

theorem xy_injective : Function.Injective xy := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change 2*p.1.val-1=2*q.1.val-1 at hx
  change 2*p.2.val-1=2*q.2.val-1 at hy
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

theorem zero_xy (p : Rect) (h : r p=0) : xy p=(0,0) := by
  have h₀ := (xy_bound p).1
  have h₁ := (xy_bound p).2
  rw [h] at h₀ h₁
  exact Prod.ext (abs_eq_zero.mp (le_antisymm h₀ (abs_nonneg _)))
    (abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _)))

def direction (p : Rect) : Perimeter :=
  if h : r p=0 then right zeroTime else
    ⟨((xy p).1/r p,(xy p).2/r p), (square_mem _).mpr (by
      have hp := lt_of_le_of_ne (r_nonneg p) (Ne.symm h)
      rw [abs_div,abs_div,abs_of_pos hp]
      rcases le_total |(xy p).1| |(xy p).2| with h₀|h₀
      · rw [show r p=|(xy p).2| from max_eq_right h₀]
        have h₁ : |(xy p).2|≠0 := by
          intro he
          exact h ((max_eq_right h₀).trans he)
        rw [div_self h₁,max_eq_right]
        exact (div_le_one (show 0 < |(xy p).2| from
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm h₁))).mpr h₀
      · rw [show r p=|(xy p).1| from max_eq_left h₀]
        have h₁ : |(xy p).1|≠0 := by
          intro he
          exact h ((max_eq_left h₀).trans he)
        rw [div_self h₁,max_eq_left]
        exact (div_le_one (show 0 < |(xy p).1| from
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm h₁))).mpr h₀)⟩

theorem direction_value (p : Rect) (h : r p≠0) :
    (direction p).val=((xy p).1/r p,(xy p).2/r p) := by
  simp [direction,h]

theorem direction_continuousAt (p : Rect) (h : r p≠0) : ContinuousAt direction p := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc : ContinuousAt (fun q : Rect => ((xy q).1/r q,(xy q).2/r q)) p :=
    (xy_continuous.fst.continuousAt.div r_continuous.continuousAt h).prodMk
      (xy_continuous.snd.continuousAt.div r_continuous.continuousAt h)
  apply hc.congr_of_eventuallyEq
  have ho : IsOpen {q : Rect | r q≠0} :=
    (isClosed_eq r_continuous continuous_const).isOpen_compl
  filter_upwards [ho.mem_nhds h] with q hq
  exact direction_value q hq

variable (B : Perimeter ≃ₜ Circle)

def diskVal (p : Rect) : ℂ := r p • (B (direction p)).val

theorem diskVal_norm (p : Rect) : ‖diskVal B p‖=r p := by
  unfold diskVal
  rw [norm_smul,Real.norm_of_nonneg (r_nonneg p),circleNorm,mul_one]

theorem diskVal_continuous : Continuous (diskVal B) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : r p=0
  · have hz : diskVal B p=0 := by
      apply norm_eq_zero.mp
      rw [diskVal_norm,hp]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt r p from r_continuous.continuousAt) ε hε
    refine ⟨δ,hδ,?_⟩
    intro q hq
    have hh := hd hq
    rw [hp,Real.dist_eq,sub_zero,abs_of_nonneg (r_nonneg q)] at hh
    rw [hz,dist_zero_right,diskVal_norm]
    exact hh
  · exact r_continuous.continuousAt.smul
      (continuous_subtype_val.continuousAt.comp
        (B.continuous.continuousAt.comp (direction_continuousAt p hp)))

def toDisk (p : Rect) : Disk :=
  diskOf (diskVal B p) (by rw [diskVal_norm]; exact r_le_one p)

theorem toDisk_continuous : Continuous (toDisk B) :=
  (diskVal_continuous B).subtype_mk _

theorem toDisk_injective : Function.Injective (toDisk B) := by
  intro p q h
  have he : diskVal B p=diskVal B q := congrArg Subtype.val h
  have hr : r p=r q := by
    have hh := congrArg norm he
    simpa only [diskVal_norm] using hh
  by_cases hp : r p=0
  · apply xy_injective
    rw [zero_xy p hp,zero_xy q (hr.symm.trans hp)]
  · have hh := congrArg (fun z : ℂ => (r p)⁻¹ • z) he
    change (r p)⁻¹ • (r p • (B (direction p)).val)=
      (r p)⁻¹ • (r q • (B (direction q)).val) at hh
    rw [← hr,smul_smul,smul_smul,inv_mul_cancel₀ hp,one_smul,one_smul] at hh
    have hd := B.injective (Subtype.ext hh)
    have hxy := congrArg Subtype.val hd
    rw [direction_value p hp,direction_value q (hr ▸ hp),← hr] at hxy
    apply xy_injective
    apply Prod.ext
    · have h₀ := congrArg Prod.fst hxy
      exact (div_left_inj' hp).mp h₀
    · have h₁ := congrArg Prod.snd hxy
      exact (div_left_inj' hp).mp h₁

def center : Rect := (⟨1/2,by norm_num⟩,⟨1/2,by norm_num⟩)
theorem r_center : r center=0 := by norm_num [r,xy,center]

def fromDirection (s : ℝ) (hs : 0≤s) (hs' : s≤1) (q : Perimeter) : Rect :=
  (⟨(1+s*q.val.1)/2,by
    obtain ⟨a,b⟩ := abs_le.mp (bound q).1
    constructor <;> nlinarith [mul_nonneg hs (show 0≤q.val.1+1 by linarith),
      mul_nonneg hs (show 0≤1-q.val.1 by linarith)]⟩,
   ⟨(1+s*q.val.2)/2,by
    obtain ⟨a,b⟩ := abs_le.mp (bound q).2
    constructor <;> nlinarith [mul_nonneg hs (show 0≤q.val.2+1 by linarith),
      mul_nonneg hs (show 0≤1-q.val.2 by linarith)]⟩)

theorem from_xy (s : ℝ) (hs : 0≤s) (hs' : s≤1) (q : Perimeter) :
    xy (fromDirection s hs hs' q)=(s*q.val.1,s*q.val.2) := by
  apply Prod.ext <;> simp [xy,fromDirection] <;> ring

theorem from_r (s : ℝ) (hs : 0≤s) (hs' : s≤1) (q : Perimeter) :
    r (fromDirection s hs hs' q)=s := by
  have hq := (square_mem q.val).mp q.property
  unfold r
  rw [from_xy,abs_mul,abs_mul,abs_of_nonneg hs]
  rcases le_total |q.val.1| |q.val.2| with h|h
  · rw [max_eq_right (mul_le_mul_of_nonneg_left h hs)]
    rw [max_eq_right h] at hq
    rw [hq,mul_one]
  · rw [max_eq_left (mul_le_mul_of_nonneg_left h hs)]
    rw [max_eq_left h] at hq
    rw [hq,mul_one]

theorem from_direction (s : ℝ) (hs : 0<s) (hs' : s≤1) (q : Perimeter) :
    direction (fromDirection s hs.le hs' q)=q := by
  have hr := from_r s hs.le hs' q
  apply Subtype.ext
  rw [direction_value _ (by rw [hr]; exact hs.ne'),from_xy,hr]
  apply Prod.ext <;> dsimp only <;> field_simp [hs.ne']

theorem toDisk_surjective : Function.Surjective (toDisk B) := by
  intro z
  by_cases hz : ‖z.val‖=0
  · refine ⟨center,Subtype.ext ?_⟩
    change r center • (B (direction center)).val=z.val
    rw [r_center,zero_smul,norm_eq_zero.mp hz]
  · have hr : 0<‖z.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    let w : Circle := circleOf (‖z.val‖⁻¹ • z.val) (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hz])
    let q := B.symm w
    let p := fromDirection ‖z.val‖ hr.le (diskNorm z) q
    refine ⟨p,Subtype.ext ?_⟩
    change r p • (B (direction p)).val=z.val
    rw [show r p=‖z.val‖ from from_r _ _ _ _,
      show direction p=q from from_direction _ hr _ _,
      show B q=w from B.apply_symm_apply _]
    change ‖z.val‖ • (‖z.val‖⁻¹ • z.val)=_
    rw [smul_smul,mul_inv_cancel₀ hz,one_smul]

def diskChart : Rect ≃ₜ Disk :=
  (Equiv.ofBijective (toDisk B) ⟨toDisk_injective B,toDisk_surjective B⟩).toHomeomorphOfContinuousClosed
    (toDisk_continuous B) (toDisk_continuous B).isClosedMap

theorem chart_right (v : Time) :
    diskChart B (oneTime,v)=asDisk (B (right v)) := by
  have hxy : xy (oneTime,v)=(1,2*v.val-1) := by norm_num [xy,oneTime]
  have hr : r (oneTime,v)=1 := by
    unfold r
    rw [hxy]
    change max |(1:ℝ)| |2*v.val-1|=1
    rw [abs_one,max_eq_left]
    apply abs_le.mpr
    constructor <;> linarith [v.property.1,v.property.2]
  have hd : direction (oneTime,v)=right v := by
    apply Subtype.ext
    rw [direction_value _ (by rw [hr]; norm_num),hxy,hr]
    change (1/1,(2*v.val-1)/1)=(1,2*v.val-1)
    simp
  apply Subtype.ext
  change r (oneTime,v) • (B (direction (oneTime,v))).val=(B (right v)).val
  rw [hr,hd,one_smul]

#print axioms direction_value
#print axioms direction_continuousAt
#print axioms diskVal_norm
#print axioms diskVal_continuous
#print axioms toDisk_injective
#print axioms from_r
#print axioms from_direction
#print axioms toDisk_surjective
#print axioms diskChart
#print axioms chart_right
end KnotGeometry.RadialDiskChart
