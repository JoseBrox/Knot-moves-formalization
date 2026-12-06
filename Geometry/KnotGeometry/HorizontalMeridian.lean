import KnotGeometry.BlackMeridianBoundary

/-! A meridian test for any rectilinear reference tube having one flat
horizontal edge with a symmetric midpoint miter. No assumption on the
other edges, the knot type, or the reference framing is made. The
quaternion character has meridional exponent one, so its longitudinal
exponent supplies the intrinsic normalization of the reference tube. -/
noncomputable section
namespace KnotGeometry.HorizontalMeridian
open Set PolygonCycle PolygonRealization QuaternionCharacter QuaternionMeridian
open BoundaryDegree FramingWinding GlobalFraming FramingCoordinates
open MiterTube PolygonMeridian
open BlackMeridianBoundary (radialDisk radialDisk_hi radialDisk_ne asDisk_ne_zero meridian_degree_at)
open scoped Quaternion
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {P : Polygon} (D : Frames P) (i : Edge P.n)

/-- Only the local midpoint cross-section is constrained. -/
structure Flat : Prop where
  dy_zero : (D.edge i).dy=0
  z_flat : (D.edge i).z1=(D.edge i).z0
  symmetric : (D.edge i).a+(D.edge i).b=0

variable (F : Flat D i)

def e : Q := ⟨0,(D.edge i).dx,0,0⟩
def f : Q := ⟨0,0,(D.edge i).dx,0⟩

include F in
theorem dx_sq : (D.edge i).dx^2=1 := by
  have h := (D.edge i).unit
  rw [F.dy_zero] at h
  nlinarith

include F in
theorem e_unit : PureUnit (e D i) := by
  refine ⟨rfl,norm_one_of_sq _ ?_⟩
  simpa [Quaternion.normSq_def',e] using dx_sq D i F

include F in
theorem f_unit : PureUnit (f D i) := by
  refine ⟨rfl,norm_one_of_sq _ ?_⟩
  simpa [Quaternion.normSq_def',f] using dx_sq D i F

theorem anti : f D i*e D i= -(e D i*f D i) := by
  apply Quaternion.ext <;>
    simp [e,f,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK] <;> ring

def center : R3 := ((D.edge i).x+(D.edge i).dx*((D.edge i).L/2),(D.edge i).y,(D.edge i).z0)

theorem vertex_start : point (P.at i)=((D.edge i).x,(D.edge i).y,(D.edge i).z0) := by
  have h := D.core_eq i zeroTime
  rw [segment_zero] at h
  simpa [MiterEdge.Data.forward,MiterEdge.Data.xi,zeroTime] using h.symm

include F in
theorem vertex_finish : point (P.at (next i))=((D.edge i).x+(D.edge i).dx*(D.edge i).L,(D.edge i).y,(D.edge i).z0) := by
  have h := D.core_eq i oneTime
  rw [segment_one] at h
  simpa [MiterEdge.Data.forward,MiterEdge.Data.xi,oneTime,F.dy_zero,F.z_flat] using h.symm

include F in
theorem midpoint_eq : midpoint P i=center D i := by
  change segment (P.at i) (P.at (next i)) midpointTime=center D i
  rw [← D.core_eq]
  simp [MiterEdge.Data.forward,MiterEdge.Data.xi,midpointTime,center,F.dy_zero,F.z_flat]
  <;> ring <;> tauto

include F in
theorem endpoint_start :
    delta (P.at i) (midpoint P i)=(-((D.edge i).L/2)) • e D i := by
  rw [midpoint_eq D i F]
  have h := vertex_start D i
  change QuaternionCharacter.pure ((point (P.at i)).1-(center D i).1,
    (point (P.at i)).2.1-(center D i).2.1,(point (P.at i)).2.2-(center D i).2.2)=_
  rw [h]
  apply Quaternion.ext <;>
    simp [QuaternionCharacter.pure,center,e,Quaternion.smul_re,Quaternion.smul_imI,
      Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul] <;> ring

include F in
theorem endpoint_finish :
    delta (P.at (next i)) (midpoint P i)=((D.edge i).L/2) • e D i := by
  rw [midpoint_eq D i F]
  have h := vertex_finish D i F
  change QuaternionCharacter.pure ((point (P.at (next i))).1-(center D i).1,
    (point (P.at (next i))).2.1-(center D i).2.1,(point (P.at (next i))).2.2-(center D i).2.2)=_
  rw [h]
  apply Quaternion.ext <;>
    simp [QuaternionCharacter.pure,center,e,Quaternion.smul_re,Quaternion.smul_imI,
      Quaternion.smul_imJ,Quaternion.smul_imK,smul_eq_mul] <;> ring

include F in
theorem transverse_coordinates (w : Circle) :
    (transverse (e D i) (f D i) w).imI=0 ∧
    (transverse (e D i) (f D i) w).imJ=(D.edge i).dx*w.val.re ∧
    (transverse (e D i) (f D i) w).imK=w.val.im := by
  have hd : (D.edge i).dx*(D.edge i).dx=1 := by rw [← pow_two]; exact dx_sq D i F
  constructor
  · simp [transverse,e,f,Quaternion.mul_imI,Quaternion.smul_imI,smul_eq_mul]
  constructor
  · simp [transverse,e,f,Quaternion.mul_imJ,Quaternion.smul_imJ,smul_eq_mul,mul_comm]
  · simp [transverse,e,f,Quaternion.mul_imK,Quaternion.smul_imK,smul_eq_mul,hd]

include F in
theorem point_coordinates (r : ℝ) (w : Circle) :
    meridianPoint (midpoint P i) (e D i) (f D i) r w=
      ((center D i).1,(D.edge i).y+(D.edge i).dx*r*w.val.re,(D.edge i).z0+r*w.val.im) := by
  obtain ⟨hI,hJ,hK⟩ := transverse_coordinates D i F w
  rw [midpoint_eq D i F]
  unfold meridianPoint
  dsimp only
  rw [hI,hJ,hK]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> simp [center] <;> ring

include F in
theorem midpoint_tube (ρ : ℝ) (z : Disk) :
    spatial D ρ z (sample i midpointTime)=
      ((center D i).1,(D.edge i).y+(D.edge i).dx*ρ*z.val.re,(D.edge i).z0+ρ*z.val.im) := by
  rw [spatial_sample]
  have hb : (D.edge i).b= -(D.edge i).a := by linarith [F.symmetric]
  unfold MiterEdge.Data.forward MiterEdge.Data.xi samplePoint
  apply Prod.ext
  · simp [midpointTime,center,F.dy_zero,hb] <;> ring <;> tauto
  · apply Prod.ext <;> simp [midpointTime,center,F.dy_zero,F.z_flat,hb] <;> ring

def w0 : Circle := domainHomeo P.n (sample i midpointTime)

include F in
theorem tube_meridian (ρ : ℝ) (t : Interval) (w : Circle) :
    tube D ρ (radialDisk t w,w0 i)=
      meridianPoint (midpoint P i) (e D i) (f D i) (ρ*t.val) w := by
  unfold tube w0
  rw [Homeomorph.symm_apply_apply,midpoint_tube D i F,point_coordinates D i F]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (D.edge i).y+(D.edge i).dx*ρ*(t.val • w.val).re=(D.edge i).y+(D.edge i).dx*(ρ*t.val)*w.val.re
      rw [Complex.smul_re,smul_eq_mul]
      ring
    · change (D.edge i).z0+ρ*(t.val • w.val).im=(D.edge i).z0+ρ*t.val*w.val.im
      rw [Complex.smul_im,smul_eq_mul]
      ring

theorem tube_off_core (ρ : ℝ) (hρ : Function.Injective (tube D ρ))
    (z : Disk) (hz : z≠zeroDisk) (v : Circle) :
    tube D ρ (z,v) ∉ range (polygonMap P) := by
  rintro ⟨q,hq⟩
  have he : tube D ρ (zeroDisk,domainHomeo P.n q)=tube D ρ (z,v) := by
    rw [tube_core,Homeomorph.symm_apply_apply,hq]
  exact hz (congrArg Prod.fst (hρ he)).symm

def meridianData (ρ : ℝ) (hρ : 0<ρ)
    (hi : Function.Injective (tube D ρ)) : PolygonMeridian.Data P i where
  e := e D i
  f := f D i
  e_unit := e_unit D i F
  f_unit := f_unit D i F
  anti := anti D i
  L := (D.edge i).L/2
  L_pos := by linarith [(D.edge i).long]
  start := endpoint_start D i F
  finish := endpoint_finish D i F
  ρ := ρ
  ρ_pos := hρ
  avoids := by
    intro t w ht
    rw [← tube_meridian D i F]
    exact tube_off_core D ρ hi _ (radialDisk_ne t w ht) _

def boundaryPoint (ρ : ℝ) (hi : Function.Injective (tube D ρ)) (b : Boundary) : Complement P :=
  ⟨tube D ρ (fillingInclusion b),tube_off_core D ρ hi _ (asDisk_ne_zero b.1) _⟩

theorem boundaryPoint_continuous (ρ : ℝ) (hi : Function.Injective (tube D ρ)) :
    Continuous (boundaryPoint D ρ hi) :=
  ((tube_continuous D ρ).comp fillingInclusion_continuous).subtype_mk _

def boundaryCharacter (ρ : ℝ) (hi : Function.Injective (tube D ρ)) : Boundary → Circle :=
  polygonCharacter P ∘ boundaryPoint D ρ hi

theorem boundaryCharacter_continuous (ρ : ℝ) (hi : Function.Injective (tube D ρ)) :
    Continuous (boundaryCharacter D ρ hi) :=
  (polygonCharacter_continuous P).comp (boundaryPoint_continuous D ρ hi)

theorem meridian_at (ρ : ℝ) (hρ : 0<ρ) (hi : Function.Injective (tube D ρ)) (w : Circle) :
    meridianCharacter (meridianData D i F ρ hρ hi) w=boundaryCharacter D ρ hi (w,w0 i) := by
  apply congrArg (polygonCharacter P)
  apply Subtype.ext
  change meridianPoint (midpoint P i) (e D i) (f D i) (ρ*1) w =
    tube D ρ (asDisk w,w0 i)
  rw [← radialDisk_hi w,tube_meridian D i F]
  rfl

include F in
theorem actual_meridian_degree (hP : Function.Injective (polygonMap P))
    (ρ : ℝ) (hρ : 0<ρ) (hi : Function.Injective (tube D ρ)) :
    ∃ a : AngleLift (fun t => boundaryCharacter D ρ hi (Circle.exp (2*Real.pi*t),w0 i)),
      increment a=1 := by
  obtain ⟨a,ha⟩ := meridianCharacter_degree (meridianData D i F ρ hρ hi) hP
  refine ⟨⟨a.angle,a.continuous_angle,?_⟩,ha⟩
  intro t ht
  exact (a.covers t ht).trans (meridian_at D i F ρ hρ hi _)

include F in
theorem boundary_degrees (hP : Function.Injective (polygonMap P))
    (ρ : ℝ) (hρ : 0<ρ) (hi : Function.Injective (tube D ρ)) :
    ∃ l : ℤ, Nonempty (BoundaryCharacter (boundaryCharacter D ρ hi) 1 l) := by
  obtain ⟨k,l,⟨c⟩⟩ := boundary_character_exists _ (boundaryCharacter_continuous D ρ hi)
  obtain ⟨a,ha⟩ := actual_meridian_degree D i F hP ρ hρ hi
  obtain ⟨b,hb⟩ := meridian_degree_at c (w0 i)
  have hk : k=1 := by
    have h := increment_unique a b
    rw [ha,hb] at h
    exact_mod_cast h.symm
  subst k
  exact ⟨l,⟨c⟩⟩

#print axioms dx_sq
#print axioms e_unit
#print axioms f_unit
#print axioms anti
#print axioms midpoint_eq
#print axioms endpoint_start
#print axioms endpoint_finish
#print axioms midpoint_tube
#print axioms tube_meridian
#print axioms tube_off_core
#print axioms meridianData
#print axioms actual_meridian_degree
#print axioms boundary_degrees
end KnotGeometry.HorizontalMeridian
