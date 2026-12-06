import KnotGeometry.SphericalRedTube
import KnotGeometry.IntrinsicFraming

/-! Actual zero surgery on the spherical product tube. Both solid tori
are independently defined and their full seam maps are matched. The
identity double of a disk times a circle is identified with the
ordinary unit 2-sphere times a circle by the two hemispheres. This
is a topological assertion and does not by itself cancel a source
component or construct a smooth atlas. -/
noncomputable section
namespace KnotGeometry.BlueZeroFilling
open Set FramedTubes FramingCoordinates SphericalRedTube IntrinsicFraming GlobalFraming

abbrev ZeroDouble := Glued fillingInclusion fillingInclusion

def zeroPort : Port Unit ≃ Boundary where
  toFun p := p.2
  invFun b := ((),b)
  left_inv := by rintro ⟨⟨⟩,b⟩; rfl
  right_inv _ := rfl

theorem zero_preferred (R : Radii) : HasCoefficient (productTube R) 0 := by
  let F : Exterior (productTube R) → Circle := fun p => (productExterior R p).2
  refine ⟨F,continuous_snd.comp (productExterior R).continuous,?_⟩
  refine ⟨⟨fun _ => 0,continuous_const,?_⟩⟩
  rintro ⟨u,v⟩
  change (productExterior R ((productTube R).originalAttach ((),(u,v)))).2 =
    u^(1:ℤ)*v^(0:ℤ)*unitExp 0
  rw [product_boundary_coordinates]
  simp [unitExp]

theorem zero_exterior_seam (R : Radii) (p : Port Unit) :
    productExterior R ((productTube R).surgeryAttach p)=fillingInclusion (zeroPort p) := by
  rcases p with ⟨⟨⟩,u,v⟩
  exact product_boundary_coordinates R v u

def zeroDouble (R : Radii) : Filled (productTube R) ≃ₜ ZeroDouble :=
  changeGluingBoth (productTube R).surgeryAttach pieceInclusion
    fillingInclusion fillingInclusion (productExterior R)
    FramedUnknot.pieceHomeo zeroPort (zero_exterior_seam R) (fun _ => rfl)

theorem zeroDouble_exterior (R : Radii) (x : Exterior (productTube R)) :
    zeroDouble R (Quot.mk _ (.inl x))=Quot.mk _ (.inl (productExterior R x)) := rfl

theorem zeroDouble_filler (R : Radii) (x : Torus) :
    zeroDouble R (Quot.mk _ (.inr ⟨(),x⟩))=Quot.mk _ (.inr x) := rfl

abbrev Sphere2 := {p : ℂ × ℝ // ‖p.1‖^2+p.2^2=1}

def radius (z : Disk) : ℝ := Real.sqrt (1-‖z.val‖^2)

theorem radius_nonneg (z : Disk) : 0≤radius z := Real.sqrt_nonneg _

theorem radius_sq (z : Disk) : radius z^2=1-‖z.val‖^2 := by
  apply Real.sq_sqrt
  nlinarith [diskNorm z,norm_nonneg z.val]

theorem radius_boundary (w : Circle) : radius (asDisk w)=0 := by
  unfold radius
  change Real.sqrt (1-‖w.val‖^2)=0
  rw [circleNorm]
  norm_num

def hemisphere (s : ℝ) (hs : s^2=1) (p : Torus) : Sphere2 × Circle :=
  (⟨(p.1.val,s*radius p.1),by
    change ‖p.1.val‖^2+(s*radius p.1)^2=1
    rw [mul_pow,hs,one_mul,radius_sq]
    ring⟩,p.2)

theorem hemisphere_continuous (s : ℝ) (hs : s^2=1) :
    Continuous (hemisphere s hs) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun p : Torus => (p.1.val,s*radius p.1))
    unfold radius
    fun_prop
  · exact continuous_snd

theorem hemisphere_injective (s : ℝ) (hs : s^2=1) :
    Function.Injective (hemisphere s hs) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg (fun x : Sphere2 × Circle => x.1.val.1) h))
    (congrArg (fun x : Sphere2 × Circle => x.2) h)

def upper := hemisphere 1 (by norm_num)
def lower := hemisphere (-1) (by norm_num)

theorem hemisphere_seam (b : Boundary) :
    upper (fillingInclusion b)=lower (fillingInclusion b) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · change 1*radius (asDisk b.1)=(-1)*radius (asDisk b.1)
      rw [radius_boundary]
      ring
  · rfl

def doubleMap : ZeroDouble → Sphere2 × Circle :=
  Quot.lift (Sum.elim upper lower) (by intro a b h; cases h with | join b => exact hemisphere_seam b)

theorem doubleMap_continuous : Continuous doubleMap :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨hemisphere_continuous 1 (by norm_num),hemisphere_continuous (-1) (by norm_num)⟩)

theorem opposite_seam (p q : Torus) (h : upper p=lower q) :
    (Quot.mk _ (.inl p) : ZeroDouble)=Quot.mk _ (.inr q) := by
  have hz := congrArg (fun x : Sphere2 × Circle => x.1.val.1) h
  have hw := congrArg Prod.snd h
  have hh := congrArg (fun x : Sphere2 × Circle => x.1.val.2) h
  change p.1.val=q.1.val at hz
  change p.2=q.2 at hw
  change 1*radius p.1=(-1)*radius q.1 at hh
  have hp0 : radius p.1=0 := by linarith [radius_nonneg p.1,radius_nonneg q.1]
  have hn : ‖p.1.val‖=1 := by
    have hs := radius_sq p.1
    rw [hp0] at hs
    nlinarith [norm_nonneg p.1.val]
  have he : p=q := Prod.ext (Subtype.ext hz) hw
  subst q
  let b : Boundary := (circleOf p.1.val hn,p.2)
  have hbp : fillingInclusion b=p := Prod.ext (Subtype.ext rfl) rfl
  rw [← hbp]
  exact Quot.sound (Seam.join b)

theorem doubleMap_injective : Function.Injective doubleMap := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      have he := hemisphere_injective 1 (by norm_num) (show upper p=upper q from h)
      rw [he]
    | inr q => exact opposite_seam p q h
  | inr p =>
    cases y with
    | inl q => exact (opposite_seam q p h.symm).symm
    | inr q =>
      have he := hemisphere_injective (-1) (by norm_num) (show lower p=lower q from h)
      rw [he]

theorem doubleMap_surjective : Function.Surjective doubleMap := by
  rintro ⟨p,w⟩
  have hn : ‖p.val.1‖≤1 := by
    have hp := p.property
    nlinarith [norm_nonneg p.val.1,sq_nonneg p.val.2]
  let z : Disk := diskOf p.val.1 hn
  have hs : 1-‖z.val‖^2=p.val.2^2 := by
    change 1-‖p.val.1‖^2=p.val.2^2
    linarith [p.property]
  have he : radius z=|p.val.2| := by
    rw [radius,hs,Real.sqrt_sq_eq_abs]
  by_cases hh : 0≤p.val.2
  · refine ⟨Quot.mk _ (.inl (z,w)),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · change 1*radius z=p.val.2
        rw [one_mul,he,abs_of_nonneg hh]
    · rfl
  · refine ⟨Quot.mk _ (.inr (z,w)),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · change (-1)*radius z=p.val.2
        rw [he,abs_of_neg (lt_of_not_ge hh)]
        ring
    · rfl

def doubleHomeo : ZeroDouble ≃ₜ Sphere2 × Circle :=
  (Equiv.ofBijective doubleMap ⟨doubleMap_injective,doubleMap_surjective⟩).toHomeomorphOfContinuousClosed
    doubleMap_continuous doubleMap_continuous.isClosedMap

/-- Zero surgery on the actual product tube has the independently
defined product-sphere topology. -/
def zeroSphereProduct (R : Radii) : Filled (productTube R) ≃ₜ Sphere2 × Circle :=
  (zeroDouble R).trans doubleHomeo

theorem zeroSphereProduct_exterior (R : Radii) (x : Exterior (productTube R)) :
    zeroSphereProduct R (Quot.mk _ (.inl x))=upper (productExterior R x) := rfl

theorem zeroSphereProduct_filler (R : Radii) (x : Torus) :
    zeroSphereProduct R (Quot.mk _ (.inr ⟨(),x⟩))=lower x := rfl

end KnotGeometry.BlueZeroFilling

#print axioms KnotGeometry.BlueZeroFilling.zero_preferred
#print axioms KnotGeometry.BlueZeroFilling.zero_exterior_seam
#print axioms KnotGeometry.BlueZeroFilling.zeroDouble
#print axioms KnotGeometry.BlueZeroFilling.zeroDouble_exterior
#print axioms KnotGeometry.BlueZeroFilling.zeroDouble_filler
#print axioms KnotGeometry.BlueZeroFilling.radius_sq
#print axioms KnotGeometry.BlueZeroFilling.hemisphere_continuous
#print axioms KnotGeometry.BlueZeroFilling.hemisphere_injective
#print axioms KnotGeometry.BlueZeroFilling.hemisphere_seam
#print axioms KnotGeometry.BlueZeroFilling.doubleMap_continuous
#print axioms KnotGeometry.BlueZeroFilling.opposite_seam
#print axioms KnotGeometry.BlueZeroFilling.doubleMap_injective
#print axioms KnotGeometry.BlueZeroFilling.doubleMap_surjective
#print axioms KnotGeometry.BlueZeroFilling.doubleHomeo
#print axioms KnotGeometry.BlueZeroFilling.zeroSphereProduct
#print axioms KnotGeometry.BlueZeroFilling.zeroSphereProduct_exterior
#print axioms KnotGeometry.BlueZeroFilling.zeroSphereProduct_filler
