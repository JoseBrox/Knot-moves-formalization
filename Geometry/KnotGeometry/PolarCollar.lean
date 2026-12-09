import KnotGeometry.CoreTubeFilling
import KnotGeometry.RelativeChartMotion

/-! Explicit product coordinates on a closed radial collar of a solid
 torus. An isotopy of its boundary, starting at the identity, extends
 over the entire torus and is stationary on the smaller solid torus. -/
noncomputable section
namespace KnotGeometry.PolarCollar
open Set FramedTubes FramingCoordinates CoreTubeFilling SolidTorusExtension
open scoped Topology

abbrev I := ↥(Icc (0:ℝ) 1)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
abbrev A := E r hr hr'
abbrev R := ↥(Icc r 1)

def coords (x : A r hr hr') : R r × Boundary :=
  (⟨‖x.val.1.val‖,exterior_radius r hr hr' x,diskNorm x.val.1⟩,exteriorUnit r hr hr' x,x.val.2)

def point (p : R r × Boundary) : A r hr hr' := by
  have hp : 0<p.1.val := hr.trans_le p.1.property.1
  have hn : ‖p.1.val • p.2.1.val‖=p.1.val := by rw [norm_smul,Real.norm_of_nonneg hp.le,circleNorm,mul_one]
  refine ⟨(diskOf (p.1.val • p.2.1.val) (by rw [hn]; exact p.1.property.2),p.2.2),?_⟩
  rw [core_removed]
  change ¬ ‖p.1.val • p.2.1.val‖<r
  rw [hn]
  exact not_lt_of_ge p.1.property.1

theorem coords_point (p : R r × Boundary) : coords r hr hr' (point r hr hr' p)=p := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖p.1.val • p.2.1.val‖=p.1.val
    rw [norm_smul,Real.norm_of_nonneg (hr.le.trans p.1.property.1),circleNorm,mul_one]
  · apply Prod.ext
    · exact unit_scaled_circle _ (hr.trans_le p.1.property.1) _ (by rw [← norm_ne_zero_iff,norm_smul,Real.norm_of_nonneg (hr.le.trans p.1.property.1),circleNorm,mul_one]; exact (hr.trans_le p.1.property.1).ne')
    · rfl

theorem point_coords (x : A r hr hr') : point r hr hr' (coords r hr hr' x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change ‖x.val.1.val‖ • (x.val.1.val/(‖x.val.1.val‖:ℂ))=x.val.1.val
    rw [Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (exterior_nonzero r hr hr' x)))
  · rfl

theorem coords_continuous : Continuous (coords r hr hr') := by
  have hz : Continuous (fun x : A r hr hr' => x.val.1.val) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact (hz.norm.subtype_mk _).prodMk ((continuous_unitFactor _ hz (exterior_nonzero r hr hr')).prodMk (continuous_snd.comp continuous_subtype_val))

theorem point_continuous : Continuous (point r hr hr') := by
  apply Continuous.subtype_mk
  exact (((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd.fst)).subtype_mk _).prodMk continuous_snd.snd

def chart : A r hr hr' ≃ₜ R r × Boundary where
  toFun := coords r hr hr'
  invFun := point r hr hr'
  left_inv := point_coords r hr hr'
  right_inv := coords_point r hr hr'
  continuous_toFun := coords_continuous r hr hr'
  continuous_invFun := point_continuous r hr hr'

def outer (b : Boundary) : A r hr hr' := outerBoundary r hr hr' b

theorem coords_outer (b : Boundary) : coords r hr hr' (outer r hr hr' b)=(⟨1,hr'.le,le_rfl⟩,b) := by
  apply Prod.ext
  · apply Subtype.ext
    exact circleNorm b.1
  · apply Prod.ext
    · apply Subtype.ext
      change b.1.val/(‖b.1.val‖:ℂ)=b.1.val
      rw [circleNorm]; simp
    · rfl

def parameter (s : R r) : I := ⟨(s.val-r)/(1-r), (div_nonneg (sub_nonneg.mpr s.property.1) (sub_nonneg.mpr hr'.le)),(div_le_one (sub_pos.mpr hr')).mpr (sub_le_sub_right s.property.2 r)⟩
theorem parameter_continuous : Continuous (parameter r hr') := ((continuous_subtype_val.sub continuous_const).div_const _).subtype_mk _

theorem parameter_inner : parameter r hr' ⟨r,le_rfl,hr'.le⟩=⟨0,by norm_num⟩ := by apply Subtype.ext; simp [parameter]
theorem parameter_outer : parameter r hr' ⟨1,hr'.le,le_rfl⟩=⟨1,by norm_num⟩ := by apply Subtype.ext; exact div_self (sub_ne_zero.mpr hr'.ne.symm)

variable (M : I → Boundary ≃ₜ Boundary)
variable (hM : Continuous (fun q : I × Boundary => M q.1 q.2))

def cylinderMap (q : R r × Boundary) : R r × Boundary := (q.1,M (parameter r hr' q.1) q.2)

include hM in
theorem cylinderMap_continuous : Continuous (cylinderMap r hr' M) :=
  continuous_fst.prodMk (hM.comp (((parameter_continuous r hr').comp continuous_fst).prodMk continuous_snd))

theorem cylinderMap_bijective : Function.Bijective (cylinderMap r hr' M) := by
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ h
    have he : s=t := congrArg Prod.fst h
    subst t
    exact Prod.ext rfl ((M (parameter r hr' s)).injective (congrArg Prod.snd h))
  · rintro ⟨s,b⟩
    exact ⟨(s,(M (parameter r hr' s)).symm b),Prod.ext rfl ((M _).apply_symm_apply _)⟩

def cylinder : (R r × Boundary) ≃ₜ (R r × Boundary) :=
  (Equiv.ofBijective _ (cylinderMap_bijective r hr' M)).toHomeomorphOfContinuousClosed (cylinderMap_continuous r hr' M hM) (cylinderMap_continuous r hr' M hM).isClosedMap

def collar : RelativeChartMotion.Chart (X := Torus) (K := R r × Boundary) where
  map q := (point r hr hr' q).val
  continuous_map := continuous_subtype_val.comp (point_continuous r hr hr')
  injective_map := fun _ _ h => (chart r hr hr').symm.injective (Subtype.ext h)
  inside := {q | r<q.1.val}
  open_image := by
    have he : (fun q : R r × Boundary => (point r hr hr' q).val) '' {q | r<q.1.val}={x : Torus | r<‖x.1.val‖} := by
      ext x; constructor
      · rintro ⟨q,hq,rfl⟩
        change r<‖q.1.val • q.2.1.val‖
        rw [norm_smul,Real.norm_of_nonneg (hr.le.trans q.1.property.1),circleNorm,mul_one]
        exact hq
      · intro hx
        let y : A r hr hr' := ⟨x,by rw [core_removed]; exact not_lt_of_ge hx.le⟩
        exact ⟨coords r hr hr' y,hx,congrArg Subtype.val (point_coords r hr hr' y)⟩
    rw [he]
    exact isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).norm)

variable (h0 : ∀ b,M ⟨0,by norm_num⟩ b=b)

include h0 in
theorem fixed_inner (q : R r × Boundary) (hq : q∉(collar r hr hr').inside) : cylinder r hr' M hM q=q := by
  have he : q.1=⟨r,le_rfl,hr'.le⟩ := Subtype.ext (le_antisymm (le_of_not_gt hq) q.1.property.1)
  change (q.1,M (parameter r hr' q.1) q.2)=q
  rw [he,parameter_inner,h0]
  exact Prod.ext he.symm rfl

/-- Boundary isotopy extension relative to the complete smaller core tube. -/
def extend : Torus ≃ₜ Torus := RelativeChartMotion.ambient (collar r hr hr') (cylinder r hr' M hM) (fixed_inner r hr hr' M hM h0)

theorem extend_boundary (b : Boundary) : extend r hr hr' M hM h0 (fillingInclusion b)=fillingInclusion (M ⟨1,by norm_num⟩ b) := by
  have h (c : Boundary) : (collar r hr hr').map (⟨1,hr'.le,le_rfl⟩,c)=fillingInclusion c := by
    change (point r hr hr' (⟨1,hr'.le,le_rfl⟩,c)).val=fillingInclusion c
    apply Prod.ext
    · apply Subtype.ext; exact one_smul ℝ c.1.val
    · rfl
  rw [← h b,extend,RelativeChartMotion.ambient_on]
  change (collar r hr hr').map (⟨1,hr'.le,le_rfl⟩,M (parameter r hr' ⟨1,hr'.le,le_rfl⟩) b)=_
  rw [parameter_outer,h]

theorem extend_core (x : Torus) (hx : ‖x.1.val‖≤r) : extend r hr hr' M hM h0 x=x := by
  apply RelativeChartMotion.ambient_fixed
  rintro ⟨q,hq,he⟩
  have he' : ‖x.1.val‖=q.1.val := by
    rw [← he]; change ‖q.1.val • q.2.1.val‖=q.1.val
    rw [norm_smul,Real.norm_of_nonneg (hr.le.trans q.1.property.1),circleNorm,mul_one]
  exact (not_lt_of_ge (he' ▸ hx)) hq

#print axioms chart
#print axioms cylinder
#print axioms extend
#print axioms extend_boundary
#print axioms extend_core
end KnotGeometry.PolarCollar
