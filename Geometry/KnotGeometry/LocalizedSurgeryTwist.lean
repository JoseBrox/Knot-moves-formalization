import KnotGeometry.GlobalFraming
import KnotGeometry.FramedUnknot
import KnotGeometry.SolidTorusExtension

/-!
A representative of the +1 exterior twist supported over a prescribed
proper meridian arc. The real phase correction extends over the new
filling disk. Reparametrizing that filling piece gives an actual
homeomorphism of surgery quotients, retaining arbitrary other pieces
and transporting their attaching maps. This does not yet identify a
particular source collar with the chosen meridian arc.
-/
noncomputable section
namespace KnotGeometry.LocalizedSurgeryTwist
open Set ComplexConjugate SolidTorusExtension DiskTwistRealization GlobalFraming

def correctedUnit (a : Circle → ℝ) (w : Circle) : Circle :=
  w⁻¹*GlobalFraming.unitExp (a w)

theorem correctedUnit_continuous (a : Circle → ℝ) (ha : Continuous a) :
    Continuous (correctedUnit a) :=
  continuous_inv.mul (GlobalFraming.unitExp_continuous.comp ha)

def localizedTwist (a : Circle → ℝ) (ha : Continuous a) : Torus ≃ₜ Torus :=
  phaseTorus (correctedUnit a) (correctedUnit_continuous a ha)

theorem localized_coordinates (a : Circle → ℝ) (ha : Continuous a) (x : Torus) :
    (localizedTwist a ha x).1.val = (correctedUnit a x.2 : ℂ)*x.1.val ∧
    (localizedTwist a ha x).2=x.2 := ⟨rfl,rfl⟩

theorem localized_fixed (a : Circle → ℝ) (ha : Continuous a) (x : Torus)
    (h : correctedUnit a x.2=1) : localizedTwist a ha x=x := by
  apply Prod.ext
  · apply Subtype.ext
    rw [(localized_coordinates a ha x).1,h,Circle.coe_one,one_mul]
  · rfl

/-- Boundary change on the filling torus: leave its meridian coordinate
    fixed and rotate the longitude by a real phase of that meridian. -/
def seamChange (a : Circle → ℝ) : Boundary ≃ Boundary where
  toFun := fun b => (b.1,GlobalFraming.unitExp (a b.1)*b.2)
  invFun := fun b => (b.1,(GlobalFraming.unitExp (a b.1))⁻¹*b.2)
  left_inv := by
    intro b
    apply Prod.ext
    · rfl
    · change (GlobalFraming.unitExp (a b.1))⁻¹*
        (GlobalFraming.unitExp (a b.1)*b.2)=b.2
      rw [← mul_assoc,inv_mul_cancel,one_mul]
  right_inv := by
    intro b
    apply Prod.ext
    · rfl
    · change GlobalFraming.unitExp (a b.1)*
        ((GlobalFraming.unitExp (a b.1))⁻¹*b.2)=b.2
      rw [← mul_assoc,mul_inv_cancel,one_mul]

theorem localized_seam (a : Circle → ℝ) (ha : Continuous a) (b : Boundary) :
    localizedTwist a ha (plusOne b)=meridional (seamChange a b) := by
  rcases b with ⟨v,u⟩
  apply Prod.ext
  · apply Subtype.ext
    rw [(localized_coordinates a ha (plusOne (v,u))).1]
    rw [(plus_coordinates v u).1,(plus_coordinates v u).2]
    change ((v⁻¹*GlobalFraming.unitExp (a v) : Circle):ℂ)*
      ((v:ℂ)*(u:ℂ))=((GlobalFraming.unitExp (a v)*u : Circle):ℂ)
    rw [Circle.coe_mul,Circle.coe_mul,Circle.coe_inv_eq_conj]
    calc
      _ = (conj (v:ℂ)*(v:ℂ))*((GlobalFraming.unitExp (a v):ℂ)*(u:ℂ)) := by ring
      _ = _ := by rw [unit_conj_mul,one_mul]
  · rfl

theorem asDisk_closedEmbedding : Topology.IsClosedEmbedding asDisk :=
  .of_continuous_injective_isClosedMap
    (continuous_subtype_val.subtype_mk _)
    (fun _ _ h => Subtype.ext (congrArg (fun z : Disk => z.val) h))
    (continuous_subtype_val.subtype_mk _).isClosedMap

/-- The extension is required on the filling disk alone, not on both
    coordinates: this ensures that the following map is invertible. -/
theorem extend_disk_phase (a : Circle → ℝ) (ha : Continuous a) :
    ∃ A : Disk → ℝ, Continuous A ∧ ∀ w, A (asDisk w)=a w := by
  obtain ⟨g,hg⟩ := (show ContinuousMap Circle ℝ from ⟨a,ha⟩).exists_extension'
    asDisk_closedEmbedding
  exact ⟨g,g.continuous,fun w => congrFun hg w⟩

def phaseExtension (a : Circle → ℝ) (ha : Continuous a) : Disk → ℝ :=
  Classical.choose (extend_disk_phase a ha)

theorem phaseExtension_continuous (a : Circle → ℝ) (ha : Continuous a) :
    Continuous (phaseExtension a ha) :=
  (Classical.choose_spec (extend_disk_phase a ha)).1

theorem phaseExtension_boundary (a : Circle → ℝ) (ha : Continuous a) (w : Circle) :
    phaseExtension a ha (asDisk w)=a w :=
  (Classical.choose_spec (extend_disk_phase a ha)).2 w

def fillingRotation (A : Disk → ℝ) (hA : Continuous A) : Torus ≃ₜ Torus where
  toFun := fun x => (x.1,GlobalFraming.unitExp (A x.1)*x.2)
  invFun := fun x => (x.1,(GlobalFraming.unitExp (A x.1))⁻¹*x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · change (GlobalFraming.unitExp (A x.1))⁻¹*
        (GlobalFraming.unitExp (A x.1)*x.2)=x.2
      rw [← mul_assoc,inv_mul_cancel,one_mul]
  right_inv := by
    intro x
    apply Prod.ext
    · rfl
    · change GlobalFraming.unitExp (A x.1)*
        ((GlobalFraming.unitExp (A x.1))⁻¹*x.2)=x.2
      rw [← mul_assoc,mul_inv_cancel,one_mul]
  continuous_toFun := continuous_fst.prodMk
    ((GlobalFraming.unitExp_continuous.comp (hA.comp continuous_fst)).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((GlobalFraming.unitExp_continuous.comp (hA.comp continuous_fst)).inv).mul continuous_snd)

def newFillingMap (a : Circle → ℝ) (ha : Continuous a) : Torus ≃ₜ Torus :=
  fillingRotation (phaseExtension a ha) (phaseExtension_continuous a ha)

theorem newFillingMap_seam (a : Circle → ℝ) (ha : Continuous a) (b : Boundary) :
    newFillingMap a ha (fillingInclusion b)=fillingInclusion (seamChange a b) := by
  apply Prod.ext
  · rfl
  · change GlobalFraming.unitExp (phaseExtension a ha (asDisk b.1))*b.2 =
      GlobalFraming.unitExp (a b.1)*b.2
    rw [phaseExtension_boundary]

def localizedMeridionalCut (a : Circle → ℝ) (ha : Continuous a)
    (U : Set Torus) (h : ∀ b, plusOne b ∉ U) (b : Boundary) :
    Cut (movedSet (localizedTwist a ha) U) :=
  ⟨meridional b,by
    change (localizedTwist a ha).symm (meridional b) ∉ U
    have he := localized_seam a ha ((seamChange a).symm b)
    rw [(seamChange a).apply_symm_apply] at he
    rw [← he,(localizedTwist a ha).symm_apply_apply]
    exact h _⟩

theorem localized_cut_seam (a : Circle → ℝ) (ha : Continuous a)
    (U : Set Torus) (h : ∀ b, plusOne b ∉ U) (b : Boundary) :
    cutHomeo (localizedTwist a ha) U (plusCut U h b) =
      localizedMeridionalCut a ha U h (seamChange a b) :=
  Subtype.ext (localized_seam a ha b)

/-- Actual filling equivalence for any continuous real phase correction.
    Other filling pieces are unchanged and their attaching maps are
    transported through precisely this representative of the exterior
    twist, not through an unspecified isotopy class. -/
def localizedPlusWithOthers {B V : Type*} [TopologicalSpace V]
    (a : Circle → ℝ) (ha : Continuous a) (U : Set Torus)
    (h : ∀ b, plusOne b ∉ U) (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (plusCut U h) e) (bothInclusions j) ≃ₜ
    Glued (Sum.elim (localizedMeridionalCut a ha U h)
      (fun b => cutHomeo (localizedTwist a ha) U (e b))) (bothInclusions j) := by
  refine changeGluingBoth _ _ _ _ (cutHomeo (localizedTwist a ha) U)
    ((newFillingMap a ha).sumCongr (Homeomorph.refl V))
    ((seamChange a).sumCongr (Equiv.refl B)) ?_ ?_
  · intro b
    cases b with
    | inl b => exact localized_cut_seam a ha U h b
    | inr b => rfl
  · intro b
    cases b with
    | inl b => exact congrArg Sum.inl (newFillingMap_seam a ha b)
    | inr b => rfl

/-! Localize the full turn over a proper subinterval of the meridian.
    The existing meridianParam uses the negative circle orientation. -/

def localAngle (l h s : ℝ) : ℝ :=
  2*Real.pi*clip ((s-l)/(h-l))

theorem localAngle_left (l h s : ℝ) (hlh : l<h) (hs : s≤l) :
    localAngle l h s=0 := by
  rw [localAngle,clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr hlh.le)),mul_zero]

theorem localAngle_right (l h s : ℝ) (hlh : l<h) (hs : h≤s) :
    localAngle l h s=2*Real.pi := by
  rw [localAngle,clip_one ((le_div_iff₀ (sub_pos.mpr hlh)).mpr (by linarith)),mul_one]

theorem localAngle_middle (l h s : ℝ) (hlh : l<h) (hs : l≤s) (hs' : s≤h) :
    localAngle l h s=2*Real.pi*((s-l)/(h-l)) := by
  rw [localAngle,clip_self (div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlh.le))
    ((div_le_iff₀ (sub_pos.mpr hlh)).mpr (by linarith))]

def localCorrection (l h : ℝ) (w : Circle) : ℝ :=
  AddCircle.liftIco (4:ℝ) 0 (fun s => localAngle l h s-Real.pi/2*s)
    (meridianParam.symm w)

theorem localCorrection_continuous (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4) :
    Continuous (localCorrection l h) := by
  have hc : Continuous (AddCircle.liftIco (4:ℝ) 0
      (fun s => localAngle l h s-Real.pi/2*s)) := by
    apply AddCircle.liftIco_zero_continuous
    · rw [localAngle_left l h 0 hlh hl.le,localAngle_right l h 4 hlh hh.le]
      ring
    · apply Continuous.continuousOn
      unfold localAngle clip
      fun_prop
  exact hc.comp meridianParam.symm.continuous

theorem localCorrection_value (l h s : ℝ) (hs : s ∈ Ico (0:ℝ) 4) :
    localCorrection l h (meridianParam (s:AddCircle (4:ℝ))) =
      localAngle l h s-Real.pi/2*s := by
  rw [localCorrection,meridianParam.symm_apply_apply]
  exact AddCircle.liftIco_zero_coe_apply hs

theorem meridianParam_unit (s : ℝ) :
    meridianParam (s:AddCircle (4:ℝ))=(GlobalFraming.unitExp (Real.pi/2*s))⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj,meridianParam_coord]
  rfl

theorem localUnit_value (l h s : ℝ) (hs : s ∈ Ico (0:ℝ) 4) :
    correctedUnit (localCorrection l h) (meridianParam (s:AddCircle (4:ℝ))) =
      GlobalFraming.unitExp (localAngle l h s) := by
  unfold correctedUnit
  rw [localCorrection_value l h s hs,meridianParam_unit,inv_inv,← unitExp_add]
  congr 1
  ring

/-- The representative is the identity on the whole disk fibre for
    every meridian angle outside the chosen interval, not just at the
    two ends of the marked strands. -/
theorem localTwist_fixed (l h s : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4)
    (hs : s ∈ Ico (0:ℝ) 4) (ho : s≤l ∨ h≤s) (z : Disk) :
    localizedTwist (localCorrection l h) (localCorrection_continuous l h hl hlh hh)
      (z,meridianParam (s:AddCircle (4:ℝ)))=(z,meridianParam (s:AddCircle (4:ℝ))) := by
  apply localized_fixed
  change correctedUnit (localCorrection l h) (meridianParam (s:AddCircle (4:ℝ)))=1
  rw [localUnit_value l h s hs]
  rcases ho with ho | ho
  · rw [localAngle_left l h s hlh ho]
    exact Circle.exp_zero
  · rw [localAngle_right l h s hlh ho]
    exact Circle.exp_two_pi

#print axioms localizedTwist
#print axioms localized_fixed
#print axioms localized_seam
#print axioms asDisk_closedEmbedding
#print axioms extend_disk_phase
#print axioms fillingRotation
#print axioms newFillingMap_seam
#print axioms localized_cut_seam
#print axioms localizedPlusWithOthers
#print axioms localAngle_middle
#print axioms localCorrection_continuous
#print axioms localUnit_value
#print axioms localTwist_fixed
end KnotGeometry.LocalizedSurgeryTwist
