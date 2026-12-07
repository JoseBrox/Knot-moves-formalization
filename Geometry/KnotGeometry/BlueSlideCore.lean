import KnotGeometry.BlueSlideExterior

/-! Exact preimages of the three parts of the transported lower core
in the original sphere. In particular the alternate collar path
pulls back to the preferred parallel of the upper component, with
its marked open attaching arc deleted. This identifies the geometric
band sum, not merely its homology class or projected word. -/
noncomputable section
namespace KnotGeometry.BlueSlideCore
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates CoreTubeFilling
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BlueTwoStageMotion BlueSlideExterior
open BlueStagedTransport BlueFilledCollar BlueEnlargedUpper
open TwoStageDetour CompactDetourMotion ExteriorTubePullback
open BlueRoundCoordinates BlueReferenceSystem BluePreferredSystem
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (E : Admissible)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)
local notation "L" => upper E.D

abbrev scale := BlueRadialCollarChart.scale

def baseRect (p : ↥AmbientDetour.otherEdges) : DetourDisk.Rectangle :=
  (⟨p.val.1.1,p.property.1,p.property.2.1⟩,
   ⟨p.val.1.2,p.property.2.2.1,p.property.2.2.2.1⟩)

def collarPoint (p : ↥AmbientDetour.otherEdges) : BlueRadialCollarChart.Model :=
  ⟨p.val,BlueRadialCollarChart.rect_domain p.val (other_rect p.val p.property)⟩

theorem baseRect_shrink (p : ↥AmbientDetour.otherEdges) :
    BlueRadialCollarChart.toRect (collarPoint p)=
      SquareRadialScale.shrink scale BlueRadialCollarChart.scale_pos.le
        BlueRadialCollarChart.scale_lt.le (baseRect p) := by
  apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem baseRect_boundary (p : ↥AmbientDetour.otherEdges) :
    RadialDiskChart.r (baseRect p)=1 := by
  apply le_antisymm (RadialDiskChart.r_le_one _)
  change 1≤max |2*p.val.1.1-1| |2*p.val.1.2-1|
  rcases p.property.2.2.2.2.2 with h|h|h
  · calc
      (1:ℝ)=|2*p.val.1.1-1| := by rw [h]; norm_num
      _ ≤ _ := le_max_left _ _
  · calc
      (1:ℝ)=|2*p.val.1.2-1| := by rw [h]; norm_num
      _ ≤ _ := le_max_right _ _
  · calc
      (1:ℝ)=|2*p.val.1.2-1| := by rw [h]; norm_num
      _ ≤ _ := le_max_right _ _

def phase (p : ↥AmbientDetour.otherEdges) : Circle :=
  BlueMeridianChart.perimeter E.D.ρ (RadialDiskChart.direction (baseRect p))

theorem collar_coordinates (p : ↥AmbientDetour.otherEdges) :
    (BlueRadialCollarChart.coordinates E.D.ρ (collarPoint p)).val.1.val=
      scale • (phase E p).val ∧
    (BlueRadialCollarChart.coordinates E.D.ρ (collarPoint p)).val.2=(-1:Circle) := by
  constructor
  · change RadialDiskChart.diskVal (BlueMeridianChart.perimeter E.D.ρ)
      (BlueRadialCollarChart.toRect (collarPoint p))=_
    rw [baseRect_shrink]
    change (RadialDiskChart.diskChart (BlueMeridianChart.perimeter E.D.ρ)
      (SquareRadialScale.shrink scale BlueRadialCollarChart.scale_pos.le
        BlueRadialCollarChart.scale_lt.le (baseRect p))).val=_
    rw [SquareRadialScale.disk_shrink _ _ BlueRadialCollarChart.scale_pos BlueRadialCollarChart.scale_lt.le]
    change scale • (RadialDiskChart.r (baseRect p) • (phase E p).val)=_
    rw [baseRect_boundary p,one_smul]
  · change CircleNormalChart.angle p.val.2=(-1:Circle)
    rw [p.property.2.2.2.2.1,CircleNormalChart.angle_zero]

def radialSection (p : ↥AmbientDetour.otherEdges) : CoreTubeFilling.E (1/2) (by norm_num) (by norm_num) :=
  radialExterior scale (by norm_num [scale,BlueRadialCollarChart.scale])
    BlueRadialCollarChart.scale_lt.le (phase E p)

def collarExterior (p : ↥AmbientDetour.otherEdges) : Exterior L :=
  FilledCollarCoordinates.annularAt (bigUpper E.A) (1/2) (by norm_num) (by norm_num)
    (source_eq E.A) (radialSection E p)

theorem collar_surface (p : ↥AmbientDetour.otherEdges) :
    surface (second E) ⟨p.val,other_rect p.val p.property⟩=
      StagedTubeSystem.outside L (collarExterior E p) := by
  rw [second_surface]
  change (actualCollar E.A).tube () (BlueRadialCollarChart.coordinates E.D.ρ (collarPoint p)).val=_
  have he : (BlueRadialCollarChart.coordinates E.D.ρ (collarPoint p)).val=
    (angularExchange (1/2) (by norm_num) (by norm_num) (radialSection E p)).val := by
    have hc := collar_coordinates E p
    have hr := radial_coordinates scale (by norm_num [scale,BlueRadialCollarChart.scale])
      BlueRadialCollarChart.scale_lt.le (phase E p)
    apply Prod.ext
    · apply Subtype.ext
      exact hc.1.trans hr.1.symm
    · exact hc.2.trans hr.2.symm
  rw [he]
  exact actualCollar_annular E.A _

theorem collarExterior_value (p : ↥AmbientDetour.otherEdges) :
    (collarExterior E p).val=(bigUpper E.A).tube ()
      (radialDisk scale BlueRadialCollarChart.scale_pos.le BlueRadialCollarChart.scale_lt.le,phase E p) :=
  FilledCollarCoordinates.annularAt_val _ _ _ _ _ _

/-- The alternate arc excludes every interior point of the original
right side, even when the latter is reparametrized by longitude. -/
theorem phase_not_interior (p : ↥AmbientDetour.otherEdges) (v : Time)
    (hv : 0<v.val ∧ v.val<1) : phase E p≠longitude E.D v := by
  intro h
  have hp := (BlueMeridianChart.perimeter E.D.ρ).injective
    (h.trans (BlueMeridianChart.perimeter_right E.D.ρ v).symm)
  have he := congrArg Subtype.val hp
  rw [RadialDiskChart.direction_value _ (by rw [baseRect_boundary p]; norm_num),baseRect_boundary p] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change (2*p.val.1.1-1)/1=1 at hx
  change (2*p.val.1.2-1)/1=2*v.val-1 at hy
  have hh : p.val.1.1=1 := by linarith
  have hh' : p.val.1.2=v.val := by linarith
  rcases p.property.2.2.2.2.2 with h0|h0|h0 <;> linarith [hv.1,hv.2]

/-- Unchanged source exterior representatives of the first-stage
legs. -/
def bandExterior (p : ↥BlueRadialExteriorChart.rect) : Exterior L :=
  DetourDisk.bandExterior L (longitude E.D) (-1) (BlueRadialAdmissible.detourBand E)
    (BlueRadialExteriorChart.parameter E p)

theorem band_surface (p : ↥CompactDetourMotion.rect) :
    surface (first E) p=StagedTubeSystem.outside L (bandExterior E ⟨p.val,p.property⟩) := by
  rw [first_surface,BlueRadialExteriorChart.embed_band]
  rfl

variable (R : Restriction E)

def restoredLower (w : Circle) : Sphere3 := (restoredSlide E R).tube (.inl ()) (zeroDisk,w)

theorem restrict_zero (w : Circle) : coreMap R.r R.pos R.small (zeroDisk,w)=(zeroDisk,w) := by
  apply Prod.ext
  · apply Subtype.ext
    change R.r • zeroDisk.val=zeroDisk.val
    simp [zeroDisk,diskOf]
  · rfl

theorem restored_enter (w : Circle) :
    enter L (pullPoint L (reduced E R) (reduced_safe E R) (.inl ()) (zeroDisk,w))=
      (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w) := by
  rw [restored_value]
  change (Q E).tube () (coreMap R.r R.pos R.small (zeroDisk,w))=_
  rw [restrict_zero E R]
  rfl

theorem restored_outside (w : Circle) (x : Exterior L)
    (h : (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w)=StagedTubeSystem.outside L x) :
    restoredLower E R w=x.val := by
  have he := (restored_enter E R w).trans h
  have hh := StagedTubeSystem.outside_injective L he
  exact congrArg (fun q : Exterior L => q.val) hh

/-- Every point of the actual restored lower core is one of the
preferred upper parallel complement, two band legs, or unchanged
lower arc. The converse follows from the actual endpoint equality. -/
theorem restored_core_cases (w : Circle) :
    (∃ p : ↥AmbientDetour.otherEdges,
      restoredLower E R w=(collarExterior E p).val) ∨
    (∃ p : ↥BlueRadialExteriorChart.rect,
      ((BlueRadialExteriorChart.parameter E p).2=zeroTime ∨
       (BlueRadialExteriorChart.parameter E p).2=oneTime) ∧
      restoredLower E R w=(bandExterior E p).val) ∨
    (∃ v : Circle, retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)∈remainder E ∧
      restoredLower E R w=(actual E.D).tube (.inr 1) (zeroDisk,v)) := by
  have hm : (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w)∈
      (alternate (second E)∪legs (first E))∪remainder E := by
    rw [← output_lower]
    exact ⟨w,rfl⟩
  rcases hm with (h|h)|h
  · left
    rw [← TwoStageDetour.other_eq] at h
    obtain ⟨p,hp⟩ := h
    exact ⟨p,restored_outside E R w _ (hp.symm.trans (collar_surface E p))⟩
  · right; left
    rcases h with ⟨v,hv⟩|⟨v,hv⟩
    · let p := bottomPoint v
      refine ⟨⟨p.val,p.property⟩,Or.inl (Subtype.ext rfl),?_⟩
      exact restored_outside E R w _ (hv.symm.trans (band_surface E p))
    · let p := topPoint v
      refine ⟨⟨p.val,p.property⟩,Or.inr (Subtype.ext rfl),?_⟩
      exact restored_outside E R w _ (hv.symm.trans (band_surface E p))
  · right; right
    obtain ⟨v,hv⟩ := h.1
    have he := restored_outside E R w (retainedExterior E.D (.inr 1) (by decide) (zeroDisk,v)) hv.symm
    refine ⟨v,?_,he⟩
    change retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)=(output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w) at hv
    rw [hv]
    exact h

#print axioms baseRect_boundary
#print axioms collar_coordinates
#print axioms collar_surface
#print axioms collarExterior_value
#print axioms phase_not_interior
#print axioms band_surface
#print axioms restored_enter
#print axioms restored_outside
#print axioms restored_core_cases
end KnotGeometry.BlueSlideCore
