import KnotGeometry.DetourDisk

/-! A chart on the filling meridian disk carrying its right edge to the
attaching arc makes the actual detour surface domain a rectangle.
This does not assert an ambient collar or an isotopy extension. -/
noncomputable section
namespace KnotGeometry.DetourRectangle
open Set PolygonCycle DetourDisk FramedTubes
open scoped Topology

variable (w : Time → Circle) (C : Rectangle ≃ₜ Disk)
variable (hC : ∀ v : Time,C (oneTime,v)=diskEdge w v)

def leftHalf (t : Time) : Time := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def rightHalf (t : Time) : Time := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem leftHalf_continuous : Continuous leftHalf := by
  apply Continuous.subtype_mk
  change Continuous (fun t : Time => t.val/2)
  exact continuous_subtype_val.div_const 2

theorem rightHalf_continuous : Continuous rightHalf := by
  apply Continuous.subtype_mk
  change Continuous (fun t : Time => (1+t.val)/2)
  exact (continuous_const.add continuous_subtype_val).div_const 2

def bandMap (p : Rectangle) : Rectangle := (rightHalf p.1,p.2)
def diskMap (z : Disk) : Rectangle := (leftHalf (C.symm z).1,(C.symm z).2)

theorem bandMap_continuous : Continuous bandMap :=
  (rightHalf_continuous.comp continuous_fst).prodMk continuous_snd

theorem diskMap_continuous : Continuous (diskMap C) :=
  (leftHalf_continuous.comp (continuous_fst.comp C.symm.continuous)).prodMk
    (continuous_snd.comp C.symm.continuous)

include hC in
theorem maps_seam (v : Time) : bandMap (bandEdge v)=diskMap C (diskEdge w v) := by
  unfold diskMap
  rw [← hC v,C.symm_apply_apply]
  apply Prod.ext
  · apply Subtype.ext
    norm_num [bandMap,bandEdge,leftHalf,rightHalf,zeroTime,oneTime]
  · rfl

def flatten : Surface w → Rectangle :=
  Quot.lift (Sum.elim bandMap (diskMap C)) (by
    intro x y he
    cases he with
    | join v => exact maps_seam w C hC v)

theorem flatten_continuous : Continuous (flatten w C hC) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr ⟨bandMap_continuous,diskMap_continuous C⟩)

theorem bandMap_injective : Function.Injective bandMap := by
  intro p q h
  have hx := congrArg (fun z : Rectangle => z.1.val) h
  change (1+p.1.val)/2=(1+q.1.val)/2 at hx
  have hy : p.2=q.2 := by
    have hh := congrArg (fun x : Rectangle => x.2) h
    exact hh
  exact Prod.ext (Subtype.ext (by linarith)) hy

theorem diskMap_injective : Function.Injective (diskMap C) := by
  intro p q h
  have hx := congrArg (fun z : Rectangle => z.1.val) h
  change (C.symm p).1.val/2=(C.symm q).1.val/2 at hx
  have hy : (C.symm p).2=(C.symm q).2 := by
    have hh := congrArg (fun x : Rectangle => x.2) h
    exact hh
  apply C.symm.injective
  exact Prod.ext (Subtype.ext (by linarith)) hy

include hC in
theorem cross_seam (p : Rectangle) (z : Disk)
    (h : bandMap p=diskMap C z) :
    p=bandEdge p.2 ∧ z=diskEdge w p.2 := by
  have hx := congrArg (fun q : Rectangle => q.1.val) h
  change (1+p.1.val)/2=(C.symm z).1.val/2 at hx
  have hp : p.1=zeroTime := by
    apply Subtype.ext
    change p.1.val=0
    linarith [p.1.property.1,(C.symm z).1.property.2]
  have hz : (C.symm z).1=oneTime := by
    apply Subtype.ext
    change (C.symm z).1.val=1
    linarith [p.1.property.1,(C.symm z).1.property.2]
  have hy : p.2=(C.symm z).2 := by
    have hh := congrArg (fun x : Rectangle => x.2) h
    exact hh
  refine ⟨Prod.ext hp rfl,?_⟩
  apply C.symm.injective
  rw [← hC p.2,C.symm_apply_apply]
  exact Prod.ext hz hy.symm

theorem flatten_injective : Function.Injective (flatten w C hC) := by
  intro x y
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q => ?_)
  intro h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have he := bandMap_injective (show bandMap p=bandMap q from h)
      rw [he]
    | inr z =>
      obtain ⟨hp,hz⟩ := cross_seam w C hC p z h
      rw [hp,hz]
      exact Quot.sound (KnotGeometry.Seam.join p.2)
  | inr z =>
    cases q with
    | inl p =>
      obtain ⟨hp,hz⟩ := cross_seam w C hC p z h.symm
      rw [hp,hz]
      exact (Quot.sound (KnotGeometry.Seam.join p.2)).symm
    | inr z' =>
      have he := diskMap_injective C (show diskMap C z=diskMap C z' from h)
      rw [he]

theorem flatten_surjective : Function.Surjective (flatten w C hC) := by
  intro p
  by_cases hp : p.1.val≤1/2
  · let t : Time := ⟨2*p.1.val,by constructor <;> linarith [p.1.property.1]⟩
    refine ⟨Quot.mk _ (.inr (C (t,p.2))),?_⟩
    change diskMap C (C (t,p.2))=p
    unfold diskMap
    rw [C.symm_apply_apply]
    apply Prod.ext
    · apply Subtype.ext
      change 2*p.1.val/2=p.1.val
      ring
    · rfl
  · let t : Time := ⟨2*p.1.val-1,by constructor <;> linarith [p.1.property.2]⟩
    refine ⟨Quot.mk _ (.inl (t,p.2)),?_⟩
    change bandMap (t,p.2)=p
    apply Prod.ext
    · apply Subtype.ext
      change (1+(2*p.1.val-1))/2=p.1.val
      ring
    · rfl

def rectangleHomeo : Surface w ≃ₜ Rectangle :=
  (Equiv.ofBijective (flatten w C hC) ⟨flatten_injective w C hC,flatten_surjective w C hC⟩).toHomeomorphOfContinuousClosed
    (flatten_continuous w C hC) (flatten_continuous w C hC).isClosedMap

theorem rectangle_band (p : Rectangle) :
    rectangleHomeo w C hC (Quot.mk _ (.inl p))=bandMap p := rfl
theorem rectangle_disk (z : Disk) :
    rectangleHomeo w C hC (Quot.mk _ (.inr z))=diskMap C z := rfl

theorem rectangle_lower (v : Time) :
    rectangleHomeo w C hC (Quot.mk _ (.inl (oneTime,v)))=(oneTime,v) := by
  rw [rectangle_band]
  apply Prod.ext
  · apply Subtype.ext
    norm_num [bandMap,rightHalf,oneTime]
  · rfl

#print axioms maps_seam
#print axioms flatten_continuous
#print axioms cross_seam
#print axioms flatten_injective
#print axioms flatten_surjective
#print axioms rectangleHomeo
#print axioms rectangle_band
#print axioms rectangle_disk
#print axioms rectangle_lower
end KnotGeometry.DetourRectangle
