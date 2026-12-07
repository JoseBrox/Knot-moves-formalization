import KnotGeometry.FramedTubeRestrictionAt
import KnotGeometry.IntrinsicFraming
import KnotGeometry.RelativeChartMotion

/-! Characters on a whole core complement, rather than a cut at a
chosen tube radius. The explicit radial retraction preserves the
entire peripheral marking, and works for topological tubes. -/
noncomputable section
namespace KnotGeometry.CoreExteriorFraming
open Set FramedTubes FramingCoordinates IntrinsicFraming IntrinsicLongitude GlobalFraming
open SolidTorusExtension CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (L : FramedTubes X Unit)

def coreSet : Set X := range (fun w : Circle => L.tube () (zeroDisk,w))
abbrev Comp := ↥((coreSet L)ᶜ)

theorem core_closed : IsClosed (coreSet L) :=
  (isCompact_range ((L.continuous_tube ()).comp (continuous_const.prodMk continuous_id))).isClosed

theorem core_removed : coreSet L ⊆ L.removed := by
  rintro _ ⟨w,rfl⟩
  exact (mem_removed L _).mpr ⟨(),(zeroDisk,w),by norm_num [zeroDisk,diskOf],rfl⟩

def exteriorIn (x : Exterior L) : Comp L := ⟨x.val,fun h => x.property (core_removed L h)⟩
theorem exteriorIn_continuous : Continuous (exteriorIn L) := continuous_subtype_val.subtype_mk _

def chart : RelativeChartMotion.Chart (X := X) (K := Torus) :=
  ⟨L.tube (),L.continuous_tube (),L.injective_tube (),tubeInterior,L.interior_open ()⟩

def support : Set (Comp L) := Subtype.val ⁻¹' range (L.tube ())
def outside : Set (Comp L) := Subtype.val ⁻¹' L.removedᶜ

theorem support_closed : IsClosed (support L) :=
  (isCompact_range (L.continuous_tube ())).isClosed.preimage continuous_subtype_val

theorem outside_closed : IsClosed (outside L) := L.removed_open.isClosed_compl.preimage continuous_subtype_val

theorem cover : support L ∪ outside L=univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  by_cases hx : x.val∈L.removed
  · obtain ⟨i,t,ht,he⟩ := (mem_removed L x.val).mp hx
    cases i
    exact Or.inl ⟨t,he⟩
  · exact Or.inr hx

def coord (x : ↥(support L)) : Torus :=
  (RelativeChartMotion.chartHomeo (chart L)).symm ⟨x.val.val,x.property⟩

theorem coord_continuous : Continuous (coord L) :=
  (RelativeChartMotion.chartHomeo (chart L)).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem coord_value (x : ↥(support L)) : L.tube () (coord L x)=x.val.val :=
  congrArg Subtype.val ((RelativeChartMotion.chartHomeo (chart L)).apply_symm_apply _)

theorem coord_ne (x : ↥(support L)) : (coord L x).1.val≠0 := by
  intro h
  have he : coord L x=(zeroDisk,(coord L x).2) := Prod.ext (Subtype.ext h) rfl
  exact x.val.property ⟨(coord L x).2,by change L.tube () (zeroDisk,(coord L x).2)=x.val.val; rw [← he,coord_value]⟩

def polarBoundary (x : ↥(support L)) : Boundary := (unitFactor (coord L x).1.val (coord_ne L x),(coord L x).2)

theorem polarBoundary_continuous : Continuous (polarBoundary L) :=
  (continuous_unitFactor _ ((continuous_subtype_val.comp continuous_fst).comp (coord_continuous L)) (coord_ne L)).prodMk
    (continuous_snd.comp (coord_continuous L))

def innerRetract (x : ↥(support L)) : Exterior L := peripheral L (polarBoundary L x)

theorem innerRetract_continuous : Continuous (innerRetract L) :=
  (peripheral_continuous L).comp (polarBoundary_continuous L)

def retract (x : Comp L) : Exterior L := by
  classical
  exact if h : x∈support L then innerRetract L ⟨x,h⟩
  else ⟨x.val,fun hp => h (by
    obtain ⟨i,t,_,he⟩ := (mem_removed L _).mp hp
    cases i
    exact ⟨t,he⟩)⟩

theorem retract_inside (x : Comp L) (hx : x∈support L) : retract L x=innerRetract L ⟨x,hx⟩ := by
  simp [retract,hx]

theorem retract_outside (x : Exterior L) : retract L (exteriorIn L x)=x := by
  by_cases h : exteriorIn L x∈support L
  · rw [retract_inside L _ h]
    let p : ↥(support L) := ⟨exteriorIn L x,h⟩
    have hp : ‖(coord L p).1.val‖=1 := le_antisymm (diskNorm _) (le_of_not_gt (fun hn =>
      x.property ((mem_removed L _).mpr ⟨(),coord L p,hn,coord_value L p⟩)))
    have he : fillingInclusion (polarBoundary L p)=coord L p := by
      apply Prod.ext
      · apply Subtype.ext
        change (coord L p).1.val/(‖(coord L p).1.val‖:ℂ)=(coord L p).1.val
        rw [hp,Complex.ofReal_one,div_one]
      · rfl
    apply Subtype.ext
    change L.tube () (fillingInclusion (polarBoundary L p))=x.val
    rw [he,coord_value]
    rfl
  · unfold retract
    rw [dif_neg h]
    rfl

theorem retract_continuous : Continuous (retract L) := by
  apply RelativeChartMotion.continuous_closed_cover (support_closed L) (outside_closed L) (cover L)
  · rw [continuousOn_iff_continuous_restrict]
    have h : (support L).restrict (retract L)=innerRetract L := funext (fun x => retract_inside L x.val x.property)
    rw [h]
    exact innerRetract_continuous L
  · rw [continuousOn_iff_continuous_restrict]
    let e : ↥(outside L) → Exterior L := fun x => ⟨x.val.val,x.property⟩
    have h : (outside L).restrict (retract L)=e := by
      funext x
      exact retract_outside L (e x)
    rw [h]
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def scaledBoundary (r : ℝ) (hr : 0<r) (hr' : r<1) (b : Boundary) : Comp L :=
  ⟨L.tube () (coreMap r hr hr' (fillingInclusion b)),by
    rintro ⟨w,he⟩
    have h := congrArg (fun t : Torus => ‖t.1.val‖) (L.injective_tube () he)
    change ‖zeroDisk.val‖=‖(scaledDisk r hr hr' (asDisk b.1)).val‖ at h
    have hz : ‖zeroDisk.val‖=0 := by simp [zeroDisk,diskOf]
    rw [hz] at h
    rw [scaledDisk_norm] at h
    change (0:ℝ)=r*‖b.1.val‖ at h
    rw [circleNorm,mul_one] at h
    exact hr.ne' h.symm⟩

theorem retract_scaled (r : ℝ) (hr : 0<r) (hr' : r<1) (b : Boundary) :
    retract L (scaledBoundary L r hr hr' b)=peripheral L b := by
  let x := scaledBoundary L r hr hr' b
  have hx : x∈support L := ⟨coreMap r hr hr' (fillingInclusion b),rfl⟩
  rw [show scaledBoundary L r hr hr' b=x from rfl,retract_inside L x hx]
  have he : coord L ⟨x,hx⟩=coreMap r hr hr' (fillingInclusion b) := L.injective_tube () (coord_value L _)
  unfold innerRetract polarBoundary
  congr 1
  apply Prod.ext
  · change unitFactor (coord L ⟨x,hx⟩).1.val (coord_ne L _) =b.1
    have h : (coord L ⟨x,hx⟩).1.val=r • b.1.val := by rw [he]; rfl
    apply Subtype.ext
    change (coord L ⟨x,hx⟩).1.val/(‖(coord L ⟨x,hx⟩).1.val‖:ℂ)=b.1.val
    rw [h,norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one,Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  · change (coord L ⟨x,hx⟩).2=b.2
    rw [he]
    rfl

/-- A normalized character of the exterior extends over the entire
core complement with its old boundary values unchanged. -/
theorem whole_character (n : ℤ) (hn : HasCoefficient L n) :
    ∃ F : Comp L → Circle,Continuous F ∧ Nonempty (BoundaryCharacter (F ∘ exteriorIn L ∘ peripheral L) 1 n) := by
  obtain ⟨F,hF,⟨c⟩⟩ := hn
  refine ⟨F ∘ retract L,hF.comp (retract_continuous L),?_⟩
  have he : F ∘ retract L ∘ exteriorIn L ∘ peripheral L=F ∘ peripheral L := by
    funext b
    simp only [Function.comp_apply,retract_outside]
  change Nonempty (BoundaryCharacter ((F ∘ retract L) ∘ exteriorIn L ∘ peripheral L) 1 n)
  rw [show (F ∘ retract L) ∘ exteriorIn L ∘ peripheral L=F ∘ peripheral L from he]
  exact ⟨c⟩

theorem coefficient_push {Y : Type*} [TopologicalSpace Y] (H : X ≃ₜ Y) (n : ℤ) (hn : HasCoefficient L n) :
    HasCoefficient (L.push H) n := by
  obtain ⟨F,hF,⟨c⟩⟩ := hn
  refine ⟨F ∘ (L.pushExterior H).symm,hF.comp (L.pushExterior H).symm.continuous,?_⟩
  have he : (F ∘ (L.pushExterior H).symm) ∘ peripheral (L.push H)=F ∘ peripheral L := by
    funext b
    change F ((L.pushExterior H).symm (peripheral (L.push H) b))=F (peripheral L b)
    congr 1
    change (L.pushExterior H).symm (peripheral (L.push H) b)=peripheral L b
    apply (L.pushExterior H).injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [he]
  exact ⟨c⟩

variable [CompactSpace X]

theorem coefficient_restrict (r : ℝ) (hr : 0<r) (hr' : r<1) (n : ℤ) (hn : HasCoefficient L n) :
    HasCoefficient (FilledTubeCollar.source L r hr hr') n := by
  obtain ⟨F,hF,⟨c⟩⟩ := hn
  let M := FilledTubeCollar.source L r hr hr'
  have hcore (x : X) (hx : x∈coreSet L) : x∈M.removed := by
    obtain ⟨w,rfl⟩ := hx
    exact (mem_removed M _).mpr ⟨(),(zeroDisk,w),by norm_num [zeroDisk,diskOf],by
      change L.tube () (coreMap r hr hr' (zeroDisk,w))=L.tube () (zeroDisk,w)
      congr 1
      exact Prod.ext (Subtype.ext (by change r • (0:ℂ)=0; simp)) rfl⟩
  let e : Exterior M → Comp L := fun x => ⟨x.val,fun hx => x.property (hcore x.val hx)⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  refine ⟨F ∘ retract L ∘ e,hF.comp ((retract_continuous L).comp he),?_⟩
  have hEq : (F ∘ retract L ∘ e) ∘ peripheral M=F ∘ peripheral L := by
    funext b
    change F (retract L (e (peripheral M b)))=F (peripheral L b)
    rw [show e (peripheral M b)=scaledBoundary L r hr hr' b from rfl,retract_scaled]
  rw [hEq]
  exact ⟨c⟩

#print axioms retract_continuous
#print axioms retract_outside
#print axioms retract_scaled
#print axioms whole_character
#print axioms coefficient_push
#print axioms coefficient_restrict
end KnotGeometry.CoreExteriorFraming
