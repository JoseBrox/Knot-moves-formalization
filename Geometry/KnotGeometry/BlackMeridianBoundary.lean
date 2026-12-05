import KnotGeometry.PolygonMeridian
import KnotGeometry.BlackSourceTube

/-! Preferred-longitude normalization on the actual surviving black
reference tube. The meridian is taken at the midpoint of edge 33 of the
certified C polygon, where the normal miter section is perpendicular to
the edge. No numerical self-linking assumption enters the normalization.
The circle-valued character still has to be extended to the compactified
complement and its reciprocal red degree has to be calculated. -/
noncomputable section
namespace KnotGeometry.BlackMeridianBoundary
open Set PolygonCycle PolygonRealization QuaternionCharacter QuaternionMeridian
open BoundaryDegree FramingWinding GlobalFraming FramingCoordinates
open MiterTube RectilinearFrames GraphMeridian (blackIndex)
open Figure2Realizations PolygonMeridian
open scoped Quaternion

abbrev P : Polygon := panelC.get blackIndex
def edge : Edge P.n := ⟨33,by decide⟩
def e : Q := ⟨0,-1,0,0⟩
def f : Q := ⟨0,0,-1,0⟩

theorem e_unit : PureUnit e := by
  refine ⟨rfl,norm_one_of_sq _ ?_⟩
  norm_num [Quaternion.normSq_def',e]

theorem f_unit : PureUnit f := by
  refine ⟨rfl,norm_one_of_sq _ ?_⟩
  norm_num [Quaternion.normSq_def',f]

theorem anti : f*e= -(e*f) := by
  apply Quaternion.ext <;>
    norm_num [e,f,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK]

theorem edge_start : P.at edge=⟨60,110,0,0,false⟩ := rfl
theorem edge_finish : P.at (next edge)=⟨50,110,0,0,false⟩ := rfl

theorem center : midpoint P edge=(55,110,0) := by
  change PolygonRealization.segment (P.at edge) (P.at (next edge)) midpointTime=_
  rw [edge_start,edge_finish]
  apply Prod.ext
  · norm_num [PolygonRealization.segment,midpointTime,lerp]
  · apply Prod.ext <;> norm_num [PolygonRealization.segment,midpointTime,lerp]

theorem endpoint_start : delta (P.at edge) (midpoint P edge)=(-(5:ℝ)) • e := by
  rw [edge_start,center]
  apply Quaternion.ext <;>
    norm_num [delta,QuaternionCharacter.pure,e,Quaternion.smul_re,Quaternion.smul_imI,
      Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul]

theorem endpoint_finish : delta (P.at (next edge)) (midpoint P edge)=(5:ℝ) • e := by
  rw [edge_finish,center]
  apply Quaternion.ext <;>
    norm_num [delta,QuaternionCharacter.pure,e,Quaternion.smul_re,Quaternion.smul_imI,
      Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul]

theorem transverse_coordinates (w : Circle) :
    (transverse e f w).imI=0 ∧
    (transverse e f w).imJ= -w.val.re ∧
    (transverse e f w).imK=w.val.im := by
  norm_num [transverse,e,f,Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK,
    Quaternion.smul_imI,Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul]

theorem point_coordinates (r : ℝ) (w : Circle) :
    meridianPoint (midpoint P edge) e f r w=(55,110-r*w.val.re,r*w.val.im) := by
  obtain ⟨hI,hJ,hK⟩ := transverse_coordinates w
  rw [center]
  unfold meridianPoint
  dsimp only
  rw [hI,hJ,hK]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

def rawEdge := RectilinearFrames.raw P edge

theorem raw_values :
    rawEdge.dx=(-1:ℤ) ∧ rawEdge.dy=0 ∧ rawEdge.L=10 ∧ rawEdge.a=1 ∧ rawEdge.b=(-1:ℤ) := by
  decide +kernel

/-- The actual miter section, not just an arbitrary perpendicular
disk about an unrelated straight arc. -/
theorem midpoint_tube (ρ : ℝ) (z : Disk) :
    spatial blackFrames ρ z (sample edge midpointTime)=(55,110-ρ*z.val.re,ρ*z.val.im) := by
  rw [spatial_sample]
  obtain ⟨hdx,hdy,hL,ha,hb⟩ := raw_values
  unfold MiterEdge.Data.forward MiterEdge.Data.xi samplePoint
  change (((P.at edge).x:ℝ)+(rawEdge.dx:ℝ)*
        ((rawEdge.L:ℝ)*midpointTime.val+ρ*z.val.re*((rawEdge.a:ℝ)+
          ((rawEdge.b:ℝ)-rawEdge.a)*midpointTime.val))-(rawEdge.dy:ℝ)*(ρ*z.val.re),
      ((P.at edge).y:ℝ)+(rawEdge.dy:ℝ)*
        ((rawEdge.L:ℝ)*midpointTime.val+ρ*z.val.re*((rawEdge.a:ℝ)+
          ((rawEdge.b:ℝ)-rawEdge.a)*midpointTime.val))+(rawEdge.dx:ℝ)*(ρ*z.val.re),
      ((P.at edge).z:ℝ)+((P.at (next edge)).z-(P.at edge).z:ℝ)*midpointTime.val+ρ*z.val.im)=_
  rw [edge_start,edge_finish,hdx,hdy,hL,ha,hb]
  apply Prod.ext
  · norm_num [midpointTime] <;> ring
  · apply Prod.ext <;> norm_num [midpointTime] <;> ring

def w0 : Circle := domainHomeo P.n (sample edge midpointTime)

def radialDisk (t : Interval) (w : Circle) : Disk :=
  diskOf (t.val • w.val) (by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,circleNorm,mul_one]
    exact t.property.2)

theorem radialDisk_norm (t : Interval) (w : Circle) :
    ‖(radialDisk t w).val‖=t.val := by
  change ‖t.val • w.val‖=t.val
  rw [norm_smul,Real.norm_of_nonneg t.property.1,circleNorm,mul_one]

theorem radialDisk_hi (w : Circle) : radialDisk hi w=asDisk w := by
  apply Subtype.ext
  change (1:ℝ) • w.val=w.val
  simp

theorem radialDisk_ne (t : Interval) (w : Circle) (ht : t≠lo) :
    radialDisk t w≠zeroDisk := by
  intro he
  have hn := radialDisk_norm t w
  rw [he] at hn
  change ‖(0:ℂ)‖=t.val at hn
  rw [norm_zero] at hn
  exact ht (Subtype.ext hn.symm)

theorem tube_meridian (ρ : ℝ) (t : Interval) (w : Circle) :
    tube blackFrames ρ (radialDisk t w,w0)=
      meridianPoint (midpoint P edge) e f (ρ*t.val) w := by
  unfold tube w0
  rw [Homeomorph.symm_apply_apply,midpoint_tube,point_coordinates]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change 110-ρ*(t.val • w.val).re=110-ρ*t.val*w.val.re
      rw [Complex.smul_re,smul_eq_mul]
      ring
    · change ρ*(t.val • w.val).im=ρ*t.val*w.val.im
      rw [Complex.smul_im,smul_eq_mul]
      ring

theorem tube_off_core (ρ : ℝ) (hρ : Function.Injective (tube blackFrames ρ))
    (z : Disk) (hz : z≠zeroDisk) (v : Circle) :
    tube blackFrames ρ (z,v) ∉ range (polygonMap P) := by
  rintro ⟨q,hq⟩
  have he : tube blackFrames ρ (zeroDisk,domainHomeo P.n q)=tube blackFrames ρ (z,v) := by
    rw [tube_core,Homeomorph.symm_apply_apply,hq]
  exact hz (congrArg Prod.fst (hρ he)).symm

def meridianData (ρ : ℝ) (hρ : 0<ρ)
    (hi : Function.Injective (tube blackFrames ρ)) : PolygonMeridian.Data P edge where
  e := e
  f := f
  e_unit := e_unit
  f_unit := f_unit
  anti := anti
  L := 5
  L_pos := by norm_num
  start := endpoint_start
  finish := endpoint_finish
  ρ := ρ
  ρ_pos := hρ
  avoids := by
    intro t w ht
    rw [← tube_meridian]
    exact tube_off_core ρ hi _ (radialDisk_ne t w ht) _

theorem asDisk_ne_zero (w : Circle) : asDisk w≠zeroDisk := by
  intro he
  have h := circleNorm w
  change ‖(asDisk w).val‖=1 at h
  rw [he] at h
  change ‖(0:ℂ)‖=1 at h
  norm_num at h

def blackBoundary (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ))
    (b : Boundary) : Complement P :=
  ⟨tube blackFrames ρ (fillingInclusion b),tube_off_core ρ hi _ (asDisk_ne_zero b.1) _⟩

theorem blackBoundary_continuous (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ)) :
    Continuous (blackBoundary ρ hi) :=
  ((tube_continuous blackFrames ρ).comp fillingInclusion_continuous).subtype_mk _

def boundaryCharacter (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ)) : Boundary → Circle :=
  polygonCharacter P ∘ blackBoundary ρ hi

theorem boundaryCharacter_continuous (ρ : ℝ) (hi : Function.Injective (tube blackFrames ρ)) :
    Continuous (boundaryCharacter ρ hi) :=
  (polygonCharacter_continuous P).comp (blackBoundary_continuous ρ hi)

theorem meridian_at (ρ : ℝ) (hρ : 0<ρ) (hi' : Function.Injective (tube blackFrames ρ))
    (w : Circle) :
    meridianCharacter (meridianData ρ hρ hi') w=boundaryCharacter ρ hi' (w,w0) := by
  apply congrArg (polygonCharacter P)
  apply Subtype.ext
  change meridianPoint (midpoint P edge) e f (ρ*1) w =
    tube blackFrames ρ (asDisk w,w0)
  rw [← radialDisk_hi w, tube_meridian]
  rfl

theorem actual_meridian_degree (ρ : ℝ) (hρ : 0<ρ) (hi' : Function.Injective (tube blackFrames ρ)) :
    ∃ a : AngleLift (fun t => boundaryCharacter ρ hi' (Circle.exp (2*Real.pi*t),w0)),
      increment a=1 := by
  obtain ⟨a,ha⟩ := meridianCharacter_degree (meridianData ρ hρ hi') black_polygon_injective
  refine ⟨⟨a.angle,a.continuous_angle,?_⟩,ha⟩
  intro t ht
  exact (a.covers t ht).trans (meridian_at ρ hρ hi' _)

/-- Boundary exponents can be read on a meridian at any longitude. -/
theorem meridian_degree_at {F : Boundary → Circle} {k l : ℤ}
    (c : BoundaryCharacter F k l) (v : Circle) :
    ∃ a : AngleLift (fun t => F (Circle.exp (2*Real.pi*t),v)),increment a=(k:ℝ) := by
  let a : AngleLift (fun t => F (Circle.exp (2*Real.pi*t),v)) :=
    { angle := fun t => (k:ℝ)*(2*Real.pi*t)+Complex.arg ((v^l:Circle):ℂ)+
        c.correction (Circle.exp (2*Real.pi*t),v)
      continuous_angle := (show Continuous (fun t : ℝ => (k:ℝ)*(2*Real.pi*t)+
        Complex.arg ((v^l:Circle):ℂ)+c.correction (Circle.exp (2*Real.pi*t),v)) from
        ((by fun_prop : Continuous (fun t : ℝ => (k:ℝ)*(2*Real.pi*t)+
          Complex.arg ((v^l:Circle):ℂ))).add
          (c.continuous_correction.comp
            ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).prodMk continuous_const)))).continuousOn
      covers := by
        intro t ht
        rw [c.formula,Circle.exp_add,Circle.exp_add,exp_zpow,Circle.exp_arg]
        rfl }
  refine ⟨a,?_⟩
  unfold increment
  change ((k:ℝ)*(2*Real.pi*1)+Complex.arg ((v^l:Circle):ℂ)+
      c.correction (Circle.exp (2*Real.pi*1),v)-
      ((k:ℝ)*(2*Real.pi*0)+Complex.arg ((v^l:Circle):ℂ)+
      c.correction (Circle.exp (2*Real.pi*0),v)))/(2*Real.pi)=(k:ℝ)
  rw [mul_one,mul_zero,Circle.exp_zero]
  have hp : Circle.exp (2*Real.pi)=1 := by simpa using Circle.exp_int_mul_two_pi (1:ℤ)
  rw [hp]
  field_simp [Real.pi_ne_zero] <;> ring

theorem black_boundary_degrees (ρ : ℝ) (hρ : 0<ρ)
    (hi' : Function.Injective (tube blackFrames ρ)) :
    ∃ l : ℤ, Nonempty (BoundaryCharacter (boundaryCharacter ρ hi') 1 l) := by
  obtain ⟨k,l,⟨c⟩⟩ := boundary_character_exists _ (boundaryCharacter_continuous ρ hi')
  obtain ⟨a,ha⟩ := actual_meridian_degree ρ hρ hi'
  obtain ⟨b,hb⟩ := meridian_degree_at c w0
  have hk : k=1 := by
    have h := increment_unique a b
    rw [ha,hb] at h
    exact_mod_cast h.symm
  subst k
  exact ⟨l,⟨c⟩⟩

/-- Actual integral rotation of the surviving source tube normalizes
the longitude relative to the independently defined meridian character. -/
theorem black_preferred_tube (ρ : ℝ) (hρ : 0<ρ)
    (hi' : Function.Injective (tube blackFrames ρ)) :
    ∃ l : ℤ, Nonempty (BoundaryCharacter
      (boundaryCharacter ρ hi' ∘ angularReframe (-l)) 1 0) := by
  obtain ⟨l,⟨c⟩⟩ := black_boundary_degrees ρ hρ hi'
  exact ⟨l,normalize_longitude c⟩

#print axioms raw_values
#print axioms midpoint_tube
#print axioms tube_meridian
#print axioms tube_off_core
#print axioms meridianData
#print axioms blackBoundary_continuous
#print axioms actual_meridian_degree
#print axioms meridian_degree_at
#print axioms black_boundary_degrees
#print axioms black_preferred_tube
end KnotGeometry.BlackMeridianBoundary
