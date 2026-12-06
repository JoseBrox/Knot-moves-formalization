import KnotGeometry.IntrinsicFraming
import KnotGeometry.LocalizedSurgeryTwist

/-! A preferred-framing adjustment may be supported away from a marked
longitude arc. A zero-degree normal rephasing preserves the intrinsic
coefficient and, by an actual extension over the attached solid torus,
the actual surgery quotient. Thus the local framing is not required
to change along with the globally necessary integer correction. -/
noncomputable section
namespace KnotGeometry.RelativePreferredFraming
open Set FramedTubes FramingCoordinates IntrinsicFraming IntrinsicLongitude
open GlobalFraming LocalizedSurgeryTwist SolidTorusExtension

variable (a : Circle → ℝ) (ha : Continuous a)

def phase : Torus ≃ₜ Torus := phaseTorus (fun w => unitExp (a w))
  (unitExp_continuous.comp ha)

theorem phase_norm (x : Torus) : ‖(phase a ha x).1.val‖=‖x.1.val‖ := by
  change ‖(unitExp (a x.2):ℂ)*x.1.val‖=‖x.1.val‖
  rw [norm_mul,circleNorm,one_mul]

theorem phase_core (w : Circle) : phase a ha (zeroDisk,w)=(zeroDisk,w) := by
  apply Prod.ext
  · apply Subtype.ext
    change (unitExp (a w):ℂ)*0=0
    simp
  · rfl

theorem phase_interior : phase a ha '' tubeInterior=tubeInterior := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ‖(phase a ha y).1.val‖<1
    rwa [phase_norm]
  · intro hx
    refine ⟨(phase a ha).symm x,?_,(phase a ha).apply_symm_apply x⟩
    change ‖((phase a ha).symm x).1.val‖<1
    rw [← phase_norm a ha ((phase a ha).symm x),Homeomorph.apply_symm_apply]
    exact hx

def angular (b : Boundary) : Boundary := (unitExp (a b.2)*b.1,b.2)

include ha in
theorem angular_continuous : Continuous (angular a) :=
  (((unitExp_continuous.comp ha).comp continuous_snd).mul continuous_fst).prodMk continuous_snd

theorem phase_boundary (b : Boundary) :
    phase a ha (fillingInclusion b)=fillingInclusion (angular a b) := by
  apply Prod.ext
  · apply Subtype.ext
    change (unitExp (a b.2):ℂ)*b.1.val=((unitExp (a b.2)*b.1 : Circle):ℂ)
    rw [Circle.coe_mul]
  · rfl

variable {X : Type*} [TopologicalSpace X] (L : FramedTubes X Unit)

def rephase : FramedTubes X Unit where
  tube := fun _ x => L.tube () (phase a ha x)
  continuous_tube := fun _ => (L.continuous_tube ()).comp (phase a ha).continuous
  injective_tube := fun _ => (L.injective_tube ()).comp (phase a ha).injective
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen ((L.tube () ∘ phase a ha) '' tubeInterior)
    rw [Set.image_comp,phase_interior]
    exact L.interior_open ()

theorem rephase_removed : (rephase a ha L).removed=L.removed := by
  ext x
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    cases i
    refine ⟨(),phase a ha t,?_,he⟩
    rwa [phase_norm]
  · rintro ⟨i,t,ht,he⟩
    cases i
    refine ⟨(),(phase a ha).symm t,?_,?_⟩
    · rw [← phase_norm a ha ((phase a ha).symm t),Homeomorph.apply_symm_apply]
      exact ht
    · change L.tube () (phase a ha ((phase a ha).symm t))=x
      rw [Homeomorph.apply_symm_apply,he]

theorem rephase_core (w : Circle) :
    (rephase a ha L).tube () (zeroDisk,w)=L.tube () (zeroDisk,w) := by
  change L.tube () (phase a ha (zeroDisk,w))=_
  rw [phase_core]

def exterior : Exterior (rephase a ha L) ≃ₜ Exterior L :=
  cutCongr (rephase_removed a ha L)

theorem peripheral_value (b : Boundary) :
    exterior a ha L (peripheral (rephase a ha L) b)=peripheral L (angular a b) := by
  apply Subtype.ext
  rw [exterior,cutCongr_val]
  change L.tube () (phase a ha (fillingInclusion b))=
    L.tube () (fillingInclusion (angular a b))
  rw [phase_boundary]

def rephaseCharacter {F : Boundary → Circle} {l : ℤ}
    (c : BoundaryCharacter F 1 l) : BoundaryCharacter (F ∘ angular a) 1 l where
  correction := fun b => a b.2+c.correction (angular a b)
  continuous_correction := (ha.comp continuous_snd).add
    (c.continuous_correction.comp (angular_continuous a ha))
  formula := by
    intro b
    change F (angular a b)=b.1^(1:ℤ)*b.2^l*
      unitExp (a b.2+c.correction (angular a b))
    rw [c.formula,unitExp_add]
    simp only [angular,zpow_one]
    ac_rfl

theorem coefficient_rephase (l : ℤ) (hl : HasCoefficient L l) :
    HasCoefficient (rephase a ha L) l := by
  obtain ⟨F,hF,⟨c⟩⟩ := hl
  let G := F ∘ exterior a ha L
  refine ⟨G,hF.comp (exterior a ha L).continuous,?_⟩
  have he : G ∘ peripheral (rephase a ha L)=(F ∘ peripheral L) ∘ angular a := by
    funext b
    change F (exterior a ha L (peripheral (rephase a ha L) b))=_
    rw [peripheral_value]
    rfl
  rw [he]
  exact ⟨rephaseCharacter a ha c⟩

/-- The compensating phase extends over the new meridian disk, not
just over the deleted old tube. -/
def filler : Piece Unit ≃ₜ Piece Unit :=
  (FramedUnknot.pieceHomeo.trans (fillingRotation (phaseExtension a ha)
    (phaseExtension_continuous a ha))).trans FramedUnknot.pieceHomeo.symm

def ports : Port Unit ≃ Port Unit :=
  Equiv.prodCongr (Equiv.refl Unit) (seamChange a)

theorem rephase_seam (p : Port Unit) :
    exterior a ha L ((rephase a ha L).surgeryAttach p)=L.surgeryAttach (ports a p) := by
  rcases p with ⟨⟨⟩,v,u⟩
  change exterior a ha L (peripheral (rephase a ha L) (u,v))=
    peripheral L (unitExp (a v)*u,v)
  exact peripheral_value a ha L (u,v)

theorem filler_seam (p : Port Unit) :
    filler a ha (pieceInclusion p)=pieceInclusion (ports a p) := by
  rcases p with ⟨⟨⟩,v,u⟩
  change (Sigma.mk () (asDisk v,unitExp (phaseExtension a ha (asDisk v))*u) : Piece Unit)=_
  rw [phaseExtension_boundary]
  rfl

def filledRephase : Filled (rephase a ha L) ≃ₜ Filled L :=
  changeGluingBoth (rephase a ha L).surgeryAttach pieceInclusion L.surgeryAttach pieceInclusion
    (exterior a ha L) (filler a ha) (ports a) (rephase_seam a ha L) (filler_seam a ha)

theorem filledRephase_exterior (x : Exterior (rephase a ha L)) :
    filledRephase a ha L (Quot.mk _ (.inl x))=Quot.mk _ (.inl (exterior a ha L x)) := rfl

section Local
variable (n : ℤ) (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4)

def correction (w : Circle) : ℝ := -(n:ℝ)*localCorrection l h w

include hl hlh hh in
theorem correction_continuous : Continuous (correction n l h) :=
  continuous_const.mul (localCorrection_continuous l h hl hlh hh)

theorem combined_unit (w : Circle) :
    w^n*unitExp (correction n l h w)=(correctedUnit (localCorrection l h) w)^(-n) := by
  unfold correctedUnit correction
  rw [mul_zpow,inv_zpow,← zpow_neg,neg_neg,← unitExp_zpow,Int.cast_neg]

/-- Localized integer adjustment of the original tube. -/
def localizedTube (L : FramedTubes X Unit) : FramedTubes X Unit :=
  rephase (correction n l h) (correction_continuous n l h hl hlh hh)
    (reframe L (fun _ => n))

theorem localized_removed (L : FramedTubes X Unit) :
    (localizedTube n l h hl hlh hh L).removed=L.removed := by
  rw [localizedTube,rephase_removed,reframe_removed]

theorem localized_core (L : FramedTubes X Unit) (w : Circle) :
    (localizedTube n l h hl hlh hh L).tube () (zeroDisk,w)=L.tube () (zeroDisk,w) := by
  rw [localizedTube,rephase_core,reframe_core]

theorem localized_coefficient (L : FramedTubes X Unit) (k : ℤ) (hk : HasCoefficient L k) :
    HasCoefficient (localizedTube n l h hl hlh hh L) (k+n) :=
  coefficient_rephase _ _ _ _ (coefficient_reframe L k n hk)

theorem localized_fibre_fixed (L : FramedTubes X Unit) (s : ℝ)
    (hs : s∈Ico (0:ℝ) 4) (ho : s≤l ∨ h≤s) (z : Disk) :
    (localizedTube n l h hl hlh hh L).tube () (z,meridianParam (s:AddCircle (4:ℝ)))=
      L.tube () (z,meridianParam (s:AddCircle (4:ℝ))) := by
  let w := meridianParam (s:AddCircle (4:ℝ))
  have hu : correctedUnit (localCorrection l h) w=1 := by
    change correctedUnit (localCorrection l h) (meridianParam (s:AddCircle (4:ℝ)))=1
    rw [localUnit_value l h s hs]
    rcases ho with ho|ho
    · rw [localAngle_left l h s hlh ho]
      exact Circle.exp_zero
    · rw [localAngle_right l h s hlh ho]
      exact Circle.exp_two_pi
  have hv : w^n*unitExp (correction n l h w)=1 := by
    rw [combined_unit,hu,one_zpow]
  change L.tube () (rotation n (phase (correction n l h) _ (z,w)))=L.tube () (z,w)
  apply congrArg (L.tube ())
  apply Prod.ext
  · apply Subtype.ext
    change ((w^n:Circle):ℂ)*((unitExp (correction n l h w):ℂ)*z.val)=z.val
    rw [← mul_assoc,← Circle.coe_mul,hv,Circle.coe_one,one_mul]
  · rfl

def localizedFilling (L : FramedTubes X Unit) :
    Filled (localizedTube n l h hl hlh hh L) ≃ₜ Filled (reframe L (fun _ => n)) :=
  filledRephase _ _ _

end Local
#print axioms phase_interior
#print axioms rephase_removed
#print axioms rephase_core
#print axioms rephaseCharacter
#print axioms coefficient_rephase
#print axioms filler_seam
#print axioms filledRephase
#print axioms filledRephase_exterior
#print axioms correction_continuous
#print axioms combined_unit
#print axioms localized_removed
#print axioms localized_core
#print axioms localized_coefficient
#print axioms localized_fibre_fixed
#print axioms localizedFilling
end KnotGeometry.RelativePreferredFraming
