import KnotGeometry.FramedFilling
import KnotGeometry.FramingCoordinates

/-!
A zero-framed core filling *inside an outer solid torus*. Exchanging
the two angular variables in the annular exterior identifies the
actual surgery quotient with the original solid torus. Crucially its
outer boundary map is the angular exchange, not the identity.

A parallel core in a disk patch obtained by a boundary-fixed disk
homeomorphism has the same relative filling description. Two such
successive zero fillings exchange the outer angles twice, so their
composite fixes the entire outer boundary. This is the local
dual-core filling model needed for the blue cancellation; it does not
identify the actual blue and black components with this model or
prove the band-sum statement.
-/
noncomputable section
namespace KnotGeometry.CoreTubeFilling
open Set FramedTubes FramingCoordinates SolidTorusExtension

def scaledDisk (r : ℝ) (hr : 0<r) (hr' : r<1) (z : Disk) : Disk :=
  diskOf (r • z.val) (by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (diskNorm z) hr.le).trans (by simpa using hr'.le))

theorem scaledDisk_norm (r : ℝ) (hr : 0<r) (hr' : r<1) (z : Disk) :
    ‖(scaledDisk r hr hr' z).val‖=r*‖z.val‖ := by
  change ‖r • z.val‖=_
  rw [norm_smul,Real.norm_of_nonneg hr.le]

theorem scaledDisk_continuous (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Continuous (scaledDisk r hr hr') :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

theorem scaledDisk_injective (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Function.Injective (scaledDisk r hr hr') := by
  intro z w h
  apply Subtype.ext
  have he := congrArg (fun z : Disk => z.val) h
  change r • z.val=r • w.val at he
  have hh := congrArg (fun z : ℂ => r⁻¹ • z) he
  simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at hh
  exact hh

def coreMap (r : ℝ) (hr : 0<r) (hr' : r<1) (x : Torus) : Torus :=
  (scaledDisk r hr hr' x.1,x.2)

theorem coreMap_continuous (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Continuous (coreMap r hr hr') :=
  ((scaledDisk_continuous r hr hr').comp continuous_fst).prodMk continuous_snd

theorem coreMap_injective (r : ℝ) (hr : 0<r) (hr' : r<1) :
    Function.Injective (coreMap r hr hr') := by
  intro x y he
  have h1 : scaledDisk r hr hr' x.1=scaledDisk r hr hr' y.1 := congrArg (fun z : Torus => z.1) he
  have h2 := congrArg (fun z : Torus => z.2) he
  change x.2=y.2 at h2
  exact Prod.ext (scaledDisk_injective r hr hr' h1) h2

theorem coreMap_image (r : ℝ) (hr : 0<r) (hr' : r<1) :
    coreMap r hr hr' '' tubeInterior={x : Torus | ‖x.1.val‖<r} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ‖(scaledDisk r hr hr' y.1).val‖<r
    rw [scaledDisk_norm]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hy hr
  · intro hx
    change ‖x.1.val‖<r at hx
    have hn : ‖r⁻¹ • x.1.val‖<1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
      exact (div_lt_one hr).mpr hx
    let y : Torus := (diskOf (r⁻¹ • x.1.val) hn.le,x.2)
    refine ⟨y,hn,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change r • (r⁻¹ • x.1.val)=x.1.val
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    · rfl

def coreTube (r : ℝ) (hr : 0<r) (hr' : r<1) : FramedTubes Torus Unit where
  tube := fun _ => coreMap r hr hr'
  continuous_tube := fun _ => coreMap_continuous r hr hr'
  injective_tube := fun _ => coreMap_injective r hr hr'
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen (coreMap r hr hr' '' tubeInterior)
    rw [coreMap_image]
    exact isOpen_lt ((continuous_subtype_val.comp continuous_fst).norm) continuous_const

theorem core_removed (r : ℝ) (hr : 0<r) (hr' : r<1) (x : Torus) :
    x∈(coreTube r hr hr').removed ↔ ‖x.1.val‖<r := by
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    have hh : x∈coreMap r hr hr' '' tubeInterior := ⟨t,ht,he⟩
    rw [coreMap_image] at hh
    exact hh
  · intro hx
    have hh : x∈coreMap r hr hr' '' tubeInterior := by
      rw [coreMap_image]
      exact hx
    obtain ⟨t,ht,he⟩ := hh
    exact ⟨(),t,ht,he⟩

variable (r : ℝ) (hr : 0<r) (hr' : r<1)

abbrev E := Exterior (coreTube r hr hr')

theorem exterior_radius (x : E r hr hr') : r≤‖x.val.1.val‖ :=
  le_of_not_gt (fun h => x.property ((core_removed r hr hr' x.val).mpr h))

theorem exterior_nonzero (x : E r hr hr') : x.val.1.val≠0 :=
  norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le (exterior_radius r hr hr' x)))

def exteriorUnit (x : E r hr hr') : Circle :=
  unitFactor x.val.1.val (exterior_nonzero r hr hr' x)

def angularExchange (x : E r hr hr') : E r hr hr' := by
  let z := ‖x.val.1.val‖ • x.val.2.val
  have hn : ‖z‖=‖x.val.1.val‖ := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),circleNorm,mul_one]
  let t : Torus := (diskOf z (by rw [hn]; exact diskNorm x.val.1),exteriorUnit r hr hr' x)
  refine ⟨t,?_⟩
  rw [core_removed]
  change ¬ ‖z‖<r
  rw [hn]
  exact not_lt_of_ge (exterior_radius r hr hr' x)

theorem exchange_coordinates (x : E r hr hr') :
    (angularExchange r hr hr' x).val.1.val=‖x.val.1.val‖ • x.val.2.val ∧
    (angularExchange r hr hr' x).val.2=exteriorUnit r hr hr' x := ⟨rfl,rfl⟩

theorem exchange_radius (x : E r hr hr') :
    ‖(angularExchange r hr hr' x).val.1.val‖=‖x.val.1.val‖ := by
  rw [(exchange_coordinates r hr hr' x).1,norm_smul,
    Real.norm_of_nonneg (norm_nonneg _),circleNorm,mul_one]

theorem unit_scaled_circle (a : ℝ) (ha : 0<a) (w : Circle) (h : a • w.val≠0) :
    unitFactor (a • w.val) h=w := by
  apply Subtype.ext
  change (a • w.val)/(‖a • w.val‖:ℂ)=w.val
  rw [norm_smul,Real.norm_of_nonneg ha.le,circleNorm,mul_one,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')

theorem exchange_involutive (x : E r hr hr') :
    angularExchange r hr hr' (angularExchange r hr hr' x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [(exchange_coordinates r hr hr' _).1,exchange_radius,
      (exchange_coordinates r hr hr' x).2]
    change ‖x.val.1.val‖ • (x.val.1.val/(‖x.val.1.val‖:ℂ))=x.val.1.val
    rw [Complex.real_smul]
    have hn : (‖x.val.1.val‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (exterior_nonzero r hr hr' x))
    field_simp [hn] <;> ring
  · rw [(exchange_coordinates r hr hr' _).2]
    change unitFactor (‖x.val.1.val‖ • x.val.2.val) _=x.val.2
    exact unit_scaled_circle _ (hr.trans_le (exterior_radius r hr hr' x)) _ _

theorem exchange_continuous : Continuous (angularExchange r hr hr') := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun x : E r hr hr' => x.val.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h2 : Continuous (fun x : E r hr hr' => x.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact ((h1.norm.smul h2).subtype_mk _).prodMk
    (continuous_unitFactor _ h1 (exterior_nonzero r hr hr'))

def exchangeHomeo : E r hr hr' ≃ₜ E r hr hr' where
  toFun := angularExchange r hr hr'
  invFun := angularExchange r hr hr'
  left_inv := exchange_involutive r hr hr'
  right_inv := exchange_involutive r hr hr'
  continuous_toFun := exchange_continuous r hr hr'
  continuous_invFun := exchange_continuous r hr hr'

theorem exchange_seam (b : Port Unit) :
    exchangeHomeo r hr hr' ((coreTube r hr hr').surgeryAttach b) =
      (coreTube r hr hr').originalAttach b := by
  rcases b with ⟨⟨⟩,v,u⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change ‖r • u.val‖ • v.val=r • v.val
    rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]
  · have hn : r • u.val≠0 := by
      rw [← norm_ne_zero_iff,norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one]
      exact hr.ne'
    change unitFactor (r • u.val) hn=u
    exact unit_scaled_circle r hr u hn

/-- Actual 0 surgery on the core inside a solid torus. -/
def coreFilled : Filled (coreTube r hr hr') ≃ₜ Torus :=
  (changeGluingBetween _ _ _ (exchangeHomeo r hr hr') (exchange_seam r hr hr')).trans
    (restoredHomeo (coreTube r hr hr'))

def outerBoundary (b : Boundary) : E r hr hr' :=
  ⟨fillingInclusion b,by
    rw [core_removed]
    change ¬ ‖b.1.val‖<r
    rw [circleNorm]
    exact not_lt_of_ge hr'.le⟩

def outerClass (b : Boundary) : Filled (coreTube r hr hr') :=
  Quot.mk _ (.inl (outerBoundary r hr hr' b))

def swap (b : Boundary) : Boundary := (b.2,b.1)

theorem coreFilled_on_exterior (x : E r hr hr') :
    coreFilled r hr hr' (Quot.mk _ (.inl x))=(angularExchange r hr hr' x).val := rfl

theorem coreFilled_on_piece (x : Torus) :
    coreFilled r hr hr' (Quot.mk _ (.inr (⟨(),x⟩ : Piece Unit)))=coreMap r hr hr' x := rfl

/-- The outer boundary coordinates are exchanged by the actual
core-filling homeomorphism; this is the relative marking. -/
theorem coreFilled_outer (b : Boundary) :
    coreFilled r hr hr' (outerClass r hr hr' b)=fillingInclusion (swap b) := by
  rw [outerClass,coreFilled_on_exterior]
  apply Prod.ext
  · apply Subtype.ext
    change ‖b.1.val‖ • b.2.val=b.2.val
    rw [circleNorm,one_smul]
  · have hn : b.1.val≠0 := by
      rw [← norm_ne_zero_iff,circleNorm]
      norm_num
    change unitFactor b.1.val hn=b.1
    apply Subtype.ext
    change b.1.val/(‖b.1.val‖:ℂ)=b.1.val
    rw [circleNorm,Complex.ofReal_one,div_one]

/-! A parallel core in an arbitrarily positioned disk patch. -/
variable (H : Disk ≃ₜ Disk) (hH : ∀ w : Circle,H (asDisk w)=asDisk w)

def baseChange : Torus ≃ₜ Torus := H.prodCongr (Homeomorph.refl Circle)

include hH in
theorem baseChange_outer (b : Boundary) :
    baseChange H (fillingInclusion b)=fillingInclusion b :=
  Prod.ext (hH b.1) rfl

def parallelTube : FramedTubes Torus Unit :=
  (coreTube r hr hr').push (baseChange H).symm

def parallelFilled : Filled (parallelTube r hr hr' H) ≃ₜ Torus :=
  (filledPush (coreTube r hr hr') (baseChange H).symm).symm.trans (coreFilled r hr hr')

def parallelOuterClass (b : Boundary) : Filled (parallelTube r hr hr' H) :=
  filledPush (coreTube r hr hr') (baseChange H).symm (outerClass r hr hr' b)

include hH in
/-- A disk change fixing the outer circle preserves the outer
boundary point represented by the exterior class. -/
theorem parallelOuter_point (b : Boundary) :
    ∃ x : Exterior (parallelTube r hr hr' H), x.val=fillingInclusion b ∧
      parallelOuterClass r hr hr' H b=Quot.mk _ (.inl x) := by
  let x := pushExterior (coreTube r hr hr') (baseChange H).symm (outerBoundary r hr hr' b)
  refine ⟨x,?_,rfl⟩
  change (baseChange H).symm (fillingInclusion b)=fillingInclusion b
  apply (baseChange H).injective
  rw [Homeomorph.apply_symm_apply,baseChange_outer H hH]

theorem parallelFilled_outer (b : Boundary) :
    parallelFilled r hr hr' H (parallelOuterClass r hr hr' H b)=fillingInclusion (swap b) := by
  change coreFilled r hr hr'
    ((filledPush (coreTube r hr hr') (baseChange H).symm).symm
      (filledPush (coreTube r hr hr') (baseChange H).symm (outerClass r hr hr' b)))=_
  rw [Homeomorph.symm_apply_apply,coreFilled_outer]

/-- Pull a second parallel-core tube back to the first actual surgery
space. This states the relative effect of two successive actual
fillings and uses the independently defined ambient transport. The
identification with a pair of simultaneously embedded source tubes
is deliberately a separate obligation. -/
def secondTube (r' : ℝ) (hs : 0<r') (hs' : r'<1) :
    FramedTubes (Filled (coreTube r hr hr')) Unit :=
  (parallelTube r' hs hs' H).push (coreFilled r hr hr').symm

def doubleFilled (r' : ℝ) (hs : 0<r') (hs' : r'<1) :
    Filled (secondTube r hr hr' H r' hs hs') ≃ₜ Torus :=
  (filledPush (parallelTube r' hs hs' H) (coreFilled r hr hr').symm).symm.trans
    (parallelFilled r' hs hs' H)

def doubleOuter (r' : ℝ) (hs : 0<r') (hs' : r'<1) (b : Boundary) :
    Filled (secondTube r hr hr' H r' hs hs') :=
  filledPush (parallelTube r' hs hs' H) (coreFilled r hr hr').symm
    (parallelOuterClass r' hs hs' H (swap b))

theorem doubleFilled_outer (r' : ℝ) (hs : 0<r') (hs' : r'<1) (b : Boundary) :
    doubleFilled r hr hr' H r' hs hs' (doubleOuter r hr hr' H r' hs hs' b)=fillingInclusion b := by
  change parallelFilled r' hs hs' H
    ((filledPush (parallelTube r' hs hs' H) (coreFilled r hr hr').symm).symm
      (filledPush (parallelTube r' hs hs' H) (coreFilled r hr hr').symm
        (parallelOuterClass r' hs hs' H (swap b))))=_
  rw [Homeomorph.symm_apply_apply,parallelFilled_outer]
  rfl

#print axioms coreTube
#print axioms core_removed
#print axioms exchange_involutive
#print axioms exchange_continuous
#print axioms exchange_seam
#print axioms coreFilled
#print axioms coreFilled_on_exterior
#print axioms coreFilled_on_piece
#print axioms coreFilled_outer
#print axioms parallelOuter_point
#print axioms parallelFilled_outer
#print axioms doubleFilled
#print axioms doubleFilled_outer
end KnotGeometry.CoreTubeFilling
