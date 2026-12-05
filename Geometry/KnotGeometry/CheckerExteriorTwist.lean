import KnotGeometry.LocalizedSurgeryTwist
import KnotGeometry.GraphPhaseComparison

/-!
The exact PL checker multiplier on a proper meridian arc of the
actual solid torus. The multiplier can change radius as well as angle:
extend it by the verified radial warp, and prove its boundary phase
is a real correction of the +1 surgery phase. The filling-piece
correction then gives the actual surgery quotient map with other
attachments retained.

The central checker strands are matched exactly in scaled disk
coordinates. Identifying those coordinates with the actual source
three punctures is a separate boundary-relative conjugation problem.
-/
noncomputable section
namespace KnotGeometry.CheckerExteriorTwist
open Set DiskTwistRealization SolidTorusExtension LocalizedSurgeryTwist
set_option maxHeartbeats 1500000

def index (l h s : ℝ) : ℝ := 1+4*clip ((s-l)/(h-l))

theorem index_bounds (l h s : ℝ) : 1 ≤ index l h s ∧ index l h s ≤ 5 := by
  unfold index
  constructor <;> linarith [clip_nonneg ((s-l)/(h-l)),clip_le_one ((s-l)/(h-l))]

theorem index_left (l h s : ℝ) (hlh : l<h) (hs : s≤l) : index l h s=1 := by
  rw [index,clip_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr hlh.le))]
  ring

theorem index_right (l h s : ℝ) (hlh : l<h) (hs : h≤s) : index l h s=5 := by
  rw [index,clip_one ((le_div_iff₀ (sub_pos.mpr hlh)).mpr (by linarith))]
  ring

theorem index_continuous (l h : ℝ) : Continuous (index l h) := by
  unfold index
  fun_prop

def localFactor (l h : ℝ) (w : Circle) : ℂ :=
  AddCircle.liftIco (4:ℝ) 0 (fun s => factor (index l h s)) (meridianParam.symm w)

theorem localFactor_value (l h s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    localFactor l h (meridianParam (s:AddCircle (4:ℝ)))=factor (index l h s) := by
  rw [localFactor,meridianParam.symm_apply_apply]
  exact AddCircle.liftIco_zero_coe_apply hs

theorem localFactor_continuous (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4) :
    Continuous (localFactor l h) := by
  have hc : Continuous (AddCircle.liftIco (4:ℝ) 0 (fun s => factor (index l h s))) := by
    apply AddCircle.liftIco_zero_continuous
    · rw [index_left l h 0 hlh hl.le,index_right l h 4 hlh hh.le,
        factor_left le_rfl,factor_right le_rfl]
    · exact (factor_continuous.comp (index_continuous l h)).continuousOn
  exact hc.comp meridianParam.symm.continuous

theorem localFactor_nonzero (l h : ℝ) (w : Circle) : localFactor l h w≠0 := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have hw : meridianParam (s:AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  rw [← hw,localFactor_value l h s hs]
  exact factor_nonzero _

theorem localFactor_off (l h s : ℝ) (hlh : l<h) (hs : s∈Ico (0:ℝ) 4)
    (ho : s≤l ∨ h≤s) :
    localFactor l h (meridianParam (s:AddCircle (4:ℝ)))=1 := by
  rw [localFactor_value l h s hs]
  rcases ho with ho | ho
  · rw [index_left l h s hlh ho,factor_left le_rfl]
  · rw [index_right l h s hlh ho,factor_right le_rfl]

theorem uniform_norm (z : ℝ) : ‖uniformFactor z‖=1 := phase_norm _

/-- Nonvanishing of the already verified straight-line interpolation
    precludes opposite normalized directions of its two endpoints. -/
theorem checker_not_opposite (z : ℝ) :
    (unitFactor (factor z) (factor_nonzero z) : ℂ)≠ -uniformFactor z := by
  intro he
  let N := ‖factor z‖
  have hN : 0<N := norm_pos_iff.mpr (factor_nonzero z)
  have hn : (N:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hN.ne'
  change factor z/(N:ℂ)= -uniformFactor z at he
  have hrel : factor z= -(N:ℂ)*uniformFactor z := by
    calc
      factor z = (factor z/(N:ℂ))*(N:ℂ) := (div_mul_cancel₀ _ hn).symm
      _ = _ := by rw [he]; ring
  let t := N/(N+1)
  have ht : 0≤t := div_nonneg hN.le (by linarith)
  have ht' : t≤1 := (div_le_one (by linarith : 0<N+1)).mpr (by linarith)
  apply homFactor_nonzero t z ht ht'
  change (((1-t:ℝ):ℂ)*factor z+(t:ℂ)*uniformFactor z)=0
  rw [hrel]
  dsimp only [t]
  push_cast
  field_simp [show (N:ℂ)+1≠0 by exact_mod_cast (show N+1≠0 by linarith)]
  <;> ring

def checkerUnit (l h : ℝ) (w : Circle) : Circle :=
  unitFactor (localFactor l h w) (localFactor_nonzero l h w)

theorem checkerUnit_continuous (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4) :
    Continuous (checkerUnit l h) :=
  continuous_unitFactor _ (localFactor_continuous l h hl hlh hh) (localFactor_nonzero l h)

theorem uniformUnit_value (l h s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    (correctedUnit (localCorrection l h) (meridianParam (s:AddCircle (4:ℝ))) : ℂ)
      = uniformFactor (index l h s) := by
  rw [localUnit_value l h s hs,uniformFactor_middle (index_bounds l h s).1 (index_bounds l h s).2]
  have he : Real.pi/2*(index l h s-1)=localAngle l h s := by
    unfold index localAngle
    ring
  rw [he]
  rfl

theorem localUnits_not_opposite (l h : ℝ) (w : Circle) :
    (checkerUnit l h w:ℂ)≠ -(correctedUnit (localCorrection l h) w:ℂ) := by
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  have hw : meridianParam (s:AddCircle (4:ℝ))=w := by rw [he,meridianParam.apply_symm_apply]
  rw [← hw,uniformUnit_value l h s hs]
  intro hn
  change localFactor l h (meridianParam (s:AddCircle (4:ℝ)))/
    (‖localFactor l h (meridianParam (s:AddCircle (4:ℝ)))‖:ℂ)= -uniformFactor (index l h s) at hn
  rw [localFactor_value l h s hs] at hn
  exact checker_not_opposite _ hn

/-- A real continuous correction for the exact checker phase, relative
    to the canonical exterior meridional angle. -/
theorem checker_correction (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4) :
    ∃ a : Circle → ℝ, Continuous a ∧ ∀ w, checkerUnit l h w=correctedUnit a w := by
  obtain ⟨b,hb,he⟩ := GraphPhaseComparison.continuous_phase_correction
    (checkerUnit l h) (correctedUnit (localCorrection l h))
    (checkerUnit_continuous l h hl hlh hh)
    (correctedUnit_continuous _ (localCorrection_continuous l h hl hlh hh))
    (localUnits_not_opposite l h)
  refine ⟨fun w => localCorrection l h w+b w,
    (localCorrection_continuous l h hl hlh hh).add hb,?_⟩
  intro w
  rw [he w]
  change w⁻¹*GlobalFraming.unitExp (localCorrection l h w)*GlobalFraming.unitExp (b w)=
    w⁻¹*GlobalFraming.unitExp (localCorrection l h w+b w)
  rw [GlobalFraming.unitExp_add,mul_assoc]

theorem radius_exists (c : Circle → ℂ) (hc : Continuous c) :
    ∃ a : ℝ, 0<a ∧ a<1 ∧ ∀ w, a*‖c w‖<1 := by
  obtain ⟨w,_,hm⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).exists_isMaxOn
    ⟨1,mem_univ _⟩ hc.norm.continuousOn
  let a := 1/(2*(1+‖c w‖))
  have hd : 0<2*(1+‖c w‖) := by positivity
  have ha : 0<a := div_pos (by norm_num) hd
  refine ⟨a,ha,?_,?_⟩
  · exact (div_lt_one hd).mpr (by nlinarith [norm_nonneg (c w)])
  · intro v
    have hv : ‖c v‖≤‖c w‖ := hm (mem_univ v)
    change 1/(2*(1+‖c w‖))*‖c v‖<1
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_lt_one hd).mpr (by linarith [norm_nonneg (c w)])

structure Model (l h : ℝ) where
  left_pos : 0<l
  order : l<h
  right_lt : h<4
  a : ℝ
  a_pos : 0<a
  a_lt : a<1
  bound : ∀ w, a*‖localFactor l h w‖<1
  correction : Circle → ℝ
  correction_continuous : Continuous correction
  phase_eq : ∀ w, checkerUnit l h w=correctedUnit correction w

theorem model_exists (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<4) :
    Nonempty (Model l h) := by
  obtain ⟨a,ha,ha',hb⟩ := radius_exists _ (localFactor_continuous l h hl hlh hh)
  obtain ⟨c,hc,he⟩ := checker_correction l h hl hlh hh
  exact ⟨⟨hl,hlh,hh,a,ha,ha',hb,c,hc,he⟩⟩

variable {l h : ℝ}

def exterior (M : Model l h) : Torus ≃ₜ Torus :=
  extend M.a M.a_pos M.a_lt (localFactor l h)
    (localFactor_continuous l h M.left_pos M.order M.right_lt)
    (localFactor_nonzero l h) M.bound

theorem exterior_core (M : Model l h) (x : Torus) (hx : ‖x.1.val‖≤M.a) :
    (exterior M x).1.val=localFactor l h x.2*x.1.val :=
  extend_core M.a M.a_pos M.a_lt _ _ _ _ x hx

theorem exterior_second (M : Model l h) (x : Torus) : (exterior M x).2=x.2 := rfl

theorem scale_self (a r : ℝ) (ha : a<1) : scale a a r=1 := by
  unfold scale
  rw [sub_self,zero_div,add_zero,div_self (sub_pos.mpr ha).ne']

theorem exterior_fixed (M : Model l h) (x : Torus) (hx : localFactor l h x.2=1) :
    exterior M x=x := by
  apply Prod.ext
  · apply Subtype.ext
    change (localFactor l h x.2/(‖localFactor l h x.2‖:ℂ))*
      ((scale M.a (M.a*‖localFactor l h x.2‖) ‖x.1.val‖:ℂ)*x.1.val)=x.1.val
    rw [hx,norm_one,mul_one,scale_self M.a _ M.a_lt]
    simp
  · rfl

theorem exterior_boundary (M : Model l h) (v w : Circle) :
    (exterior M (asDisk v,w)).1.val =
      (correctedUnit M.correction w:ℂ)*v.val := by
  unfold exterior
  rw [extend_boundary]
  change (checkerUnit l h w:ℂ)*v.val=_
  rw [M.phase_eq]

theorem exterior_seam (M : Model l h) (b : Boundary) :
    exterior M (plusOne b)=meridional (seamChange M.correction b) := by
  have he := LocalizedSurgeryTwist.localized_seam M.correction M.correction_continuous b
  rw [← he]
  rcases b with ⟨v,u⟩
  rw [GlobalFraming.plus_as_meridional]
  apply Prod.ext
  · apply Subtype.ext
    change (exterior M (asDisk (v*u),v)).1.val =
      (localizedTwist M.correction M.correction_continuous (asDisk (v*u),v)).1.val
    rw [exterior_boundary,(localized_coordinates _ _ _).1]
    rfl
  · rfl

def targetCut (M : Model l h) (U : Set Torus) (hu : ∀ b, plusOne b∉U) (b : Boundary) :
    Cut (movedSet (exterior M) U) :=
  ⟨meridional b,by
    change (exterior M).symm (meridional b)∉U
    have he := exterior_seam M ((seamChange M.correction).symm b)
    rw [(seamChange M.correction).apply_symm_apply] at he
    rw [← he,(exterior M).symm_apply_apply]
    exact hu _⟩

/-- Surgery with the *exact* PL multiplier on the core disk and its
    radial extension to the boundary. The remainder of the filling
    pieces are unchanged. -/
def checkerPlusWithOthers {B V : Type*} [TopologicalSpace V]
    (M : Model l h) (U : Set Torus) (hu : ∀ b, plusOne b∉U)
    (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (plusCut U hu) e) (bothInclusions j) ≃ₜ
    Glued (Sum.elim (targetCut M U hu)
      (fun b => cutHomeo (exterior M) U (e b))) (bothInclusions j) := by
  refine changeGluingBoth _ _ _ _ (cutHomeo (exterior M) U)
    ((newFillingMap M.correction M.correction_continuous).sumCongr (Homeomorph.refl V))
    ((seamChange M.correction).sumCongr (Equiv.refl B)) ?_ ?_
  · intro b
    cases b with
    | inl b => exact Subtype.ext (exterior_seam M b)
    | inr b => rfl
  · intro b
    cases b with
    | inl b => exact congrArg Sum.inl (newFillingMap_seam _ _ b)
    | inr b => rfl

theorem checker_fixed_off (M : Model l h) (s : ℝ) (hs : s∈Ico (0:ℝ) 4)
    (ho : s≤l ∨ h≤s) (z : Disk) :
    exterior M (z,meridianParam (s:AddCircle (4:ℝ)))=
      (z,meridianParam (s:AddCircle (4:ℝ))) :=
  exterior_fixed M _ (localFactor_off l h s M.order hs ho)

/-! The exact central PL strands in a small disk of the exterior. -/
theorem direction_bound (i : Strand) : ‖direction i‖≤50 := by
  have h := Complex.norm_le_abs_re_add_abs_im (direction i)
  apply h.trans
  fin_cases i <;> norm_num [direction,complexXY,KnotMoves.Figure2.Blowdown.endpoints]

theorem base_bound (i : Strand) (z : ℝ) (hz : 1≤z) (hz' : z≤5) :
    ‖curveXY baseCoeff i z‖≤4400 := by
  rw [curve_middle _ _ hz hz',norm_mul,baseCoeff,Complex.norm_real,
    Real.norm_of_nonneg (baseScale_pos z).le]
  have hs : baseScale z≤88 := by
    unfold baseScale
    linarith [clip_le_one ((z-1)/4)]
  exact (mul_le_mul hs (direction_bound i) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def scaledBase (M : Model l h) (i : Strand) (s : ℝ) : ℂ :=
  (M.a/10000) • curveXY baseCoeff i (index l h s)

def scaledTwisted (M : Model l h) (i : Strand) (s : ℝ) : ℂ :=
  (M.a/10000) • curveXY coeff i (index l h s)

theorem scaledBase_bound (M : Model l h) (i : Strand) (s : ℝ) :
    ‖scaledBase M i s‖≤M.a := by
  have he := base_bound i _ (index_bounds l h s).1 (index_bounds l h s).2
  have ha : 0 ≤ M.a/10000 := div_nonneg M.a_pos.le (by norm_num)
  rw [scaledBase,norm_smul,Real.norm_of_nonneg ha]
  have hh := mul_le_mul_of_nonneg_left he ha
  linarith [M.a_pos]

def baseInTorus (M : Model l h) (i : Strand) (s : ℝ) : Torus :=
  (diskOf (scaledBase M i s) ((scaledBase_bound M i s).trans M.a_lt.le),
    meridianParam (s:AddCircle (4:ℝ)))

/-- Exact, real-parameter equality with the checker PL central paths.
    This uses the original coefficient and direction vectors, not only
    the winding or crossing sum of a representative. -/
theorem checker_paths (M : Model l h) (i : Strand) (s : ℝ) (hs : s∈Ico (0:ℝ) 4) :
    ((exterior M (baseInTorus M i s)).1.val,(exterior M (baseInTorus M i s)).2)=
      (scaledTwisted M i s,meridianParam (s:AddCircle (4:ℝ))) := by
  apply Prod.ext
  · have hb : ‖(baseInTorus M i s).1.val‖ ≤ M.a := scaledBase_bound M i s
    change (exterior M (baseInTorus M i s)).1.val = scaledTwisted M i s
    rw [exterior_core M (baseInTorus M i s) hb]
    change localFactor l h (meridianParam (s:AddCircle (4:ℝ)))*scaledBase M i s=
      scaledTwisted M i s
    rw [localFactor_value l h s hs,scaledBase,scaledTwisted,Complex.real_smul,Complex.real_smul]
    have he := congrArg (fun x : DiskTwistRealization.Space => x.1) (arcs_transport i (index l h s))
    change factor (index l h s)*curveXY baseCoeff i (index l h s)=
      curveXY coeff i (index l h s) at he
    rw [← he]
    ring
  · rfl

#print axioms localFactor_continuous
#print axioms localFactor_nonzero
#print axioms checker_not_opposite
#print axioms checker_correction
#print axioms model_exists
#print axioms exterior_core
#print axioms exterior_fixed
#print axioms exterior_boundary
#print axioms exterior_seam
#print axioms checkerPlusWithOthers
#print axioms checker_fixed_off
#print axioms scaledBase_bound
#print axioms checker_paths
end KnotGeometry.CheckerExteriorTwist
