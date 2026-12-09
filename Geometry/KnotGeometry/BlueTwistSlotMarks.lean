import KnotGeometry.BluePanelBTransport

/-! Read the three full predecessor intervals of the marked twist
slots (before visits 1, 9 and 11) in the actual A, splice, and B
polygons. This identifies marked core arcs, not a product box. -/
noncomputable section
namespace KnotGeometry.BlueTwistSlotMarks
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSpliceData BlueSpliceGraphMatching MarkedPolygonParameters
open MarkedCircleSubdivision BlueExteriorEdges BlueActualSpliceComparison
open BlueSeparatedCore BlueSourceExhaustion
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

abbrev Slot := Fin 3

def slotA (i : Slot) : E panelA :=
  match i with
  | 0 => ⟨⟨0,by decide +kernel⟩,⟨32,by decide +kernel⟩⟩
  | 1 => ⟨⟨1,by decide +kernel⟩,⟨8,by decide +kernel⟩⟩
  | 2 => ⟨⟨1,by decide +kernel⟩,⟨58,by decide +kernel⟩⟩

def spliceEdge (i : Slot) : Edge (splice.get black).n :=
  match i with
  | 0 => ⟨125,by decide +kernel⟩
  | 1 => ⟨25,by decide +kernel⟩
  | 2 => ⟨75,by decide +kernel⟩

def slotSplice (i : Slot) : E splice := ⟨black,spliceEdge i⟩

def panelEdge (i : Slot) : Edge (panelB.get ⟨0,by decide⟩).n :=
  match i with
  | 0 => ⟨105,by decide +kernel⟩
  | 1 => ⟨17,by decide +kernel⟩
  | 2 => ⟨65,by decide +kernel⟩

def slotB (i : Slot) : E panelB := ⟨⟨0,by decide⟩,panelEdge i⟩

def slotMark (i : Slot) : Edge 75 :=
  match i with
  | 0 => 75
  | 1 => 14
  | 2 => 46

def slotVisit (i : Slot) : ℤ :=
  match i with
  | 0 => 1
  | 1 => 9
  | 2 => 11

theorem slot_labels (i : Slot) :
    (finish panelA (slotA i)).visit=slotVisit i ∧
    (finish splice (slotSplice i)).visit=slotVisit i ∧
    (finish panelB (slotB i)).visit=slotVisit i := by
  fin_cases i <;> decide +kernel

theorem slot_pairs (i : Slot) : pair panelA 2 (slotA i)=pair splice 1 (slotSplice i) := by
  fin_cases i <;> decide +kernel

theorem slot_outer (i : Slot) : sourceBlack (slotA i).1.val (slotA i).2.val=true := by
  fin_cases i <;> decide +kernel

def markParam (i : Slot) (t : Time) : K := ⟨⟨0,by decide⟩,sample (slotMark i) t⟩

theorem splice_param (i : Slot) (t : Time) : A (markParam i t)=sampleLink splice (slotSplice i) t := by
  change (⟨black,curve spliceBlack (sample (slotMark i) t)⟩ : Parameter splice)=⟨black,sample (spliceEdge i) t⟩
  unfold curve
  rw [PlanarMeshArcTransport.reparam_sample_of_time (times spliceBlack) _ _ (spliceEdge i) t]
  have h0 : spliceBlack.t (slotMark i).val=(spliceEdge i).val := by fin_cases i <;> decide +kernel
  have h1 : spliceBlack.t ((slotMark i).val+1)=(spliceEdge i).val+1 := by fin_cases i <;> decide +kernel
  change lerp (spliceBlack.t (slotMark i).val : ℝ) (spliceBlack.t ((slotMark i).val+1) : ℝ) t.val=((spliceEdge i).val : ℝ)+t.val
  rw [h0,h1,Nat.cast_add,Nat.cast_one]
  unfold lerp
  ring

theorem panel_param (i : Slot) (t : Time) : B (markParam i t)=sampleLink panelB (slotB i) t := by
  change (⟨⟨0,by decide⟩,curve panelBlack (sample (slotMark i) t)⟩ : Parameter panelB)=⟨⟨0,by decide⟩,sample (panelEdge i) t⟩
  unfold curve
  rw [PlanarMeshArcTransport.reparam_sample_of_time (times panelBlack) _ _ (panelEdge i) t]
  have h0 : panelBlack.t (slotMark i).val=(panelEdge i).val := by fin_cases i <;> decide +kernel
  have h1 : panelBlack.t ((slotMark i).val+1)=(panelEdge i).val+1 := by fin_cases i <;> decide +kernel
  change lerp (panelBlack.t (slotMark i).val : ℝ) (panelBlack.t ((slotMark i).val+1) : ℝ) t.val=((panelEdge i).val : ℝ)+t.val
  rw [h0,h1,Nat.cast_add,Nat.cast_one]
  unfold lerp
  ring

/-- The selected source arc is outside the support of the local
band-sum comparison, for every real parameter. -/
theorem outside_slot (i : Slot) (t : Time) : projection (linkMap panelA (sampleLink panelA (slotA i) t))∉BlueLocalMeshAmbient.boxInterior := by
  apply black_off
  refine ⟨pair panelA 2 (slotA i),?_,t,arc_source panelA (slotA i) t⟩
  exact (mem_rows panelA 2 sourceBlack _).2 ⟨slotA i,slot_outer i,rfl⟩

/-- A single ambient spatial comparison of both complete cores and
all three actual full marked intervals. -/
theorem from_marked (H : R3 ≃ₜ R3) (hH : ∀ x : K,H (linkMap splice (A x))=linkMap panelB (B x)) :
    ∃ G : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      ∀ i : Slot,∀ t : Time,G (linkMap panelA (sampleLink panelA (slotA i) t))=linkMap panelB (sampleLink panelB (slotB i) t) := by
  obtain ⟨F,hF,hb,hr⟩ := relative_comparison
  let J := F.trans halve.symm
  have jb : J '' physicalBlack=component splice black := by
    change (halve.symm ∘ F) '' physicalBlack=_
    rw [show (halve.symm ∘ F) '' physicalBlack=halve.symm '' (F '' physicalBlack) from (Set.image_image (halve.symm : R3 → R3) (F : R3 → R3) physicalBlack).symm,hb,undo_half]
  have jr : J '' original 2=component splice red := by
    change (halve.symm ∘ F) '' original 2=_
    rw [show (halve.symm ∘ F) '' original 2=halve.symm '' (F '' original 2) from (Set.image_image (halve.symm : R3 → R3) (F : R3 → R3) (original 2)).symm,hr,undo_half]
  refine ⟨J.trans H,?_,?_,?_⟩
  · change (H ∘ J) '' physicalBlack=_
    rw [show (H ∘ J) '' physicalBlack=H '' (J '' physicalBlack) from (Set.image_image (H : R3 → R3) (J : R3 → R3) physicalBlack).symm,jb,BluePanelBTransport.component_image H hH black]
  · change (H ∘ J) '' original 2=_
    rw [show (H ∘ J) '' original 2=H '' (J '' original 2) from (Set.image_image (H : R3 → R3) (J : R3 → R3) (original 2)).symm,jr,BluePanelBTransport.component_image H hH red]
  · intro i t
    have he : linkMap panelA (sampleLink panelA (slotA i) t)=halve (linkMap splice (sampleLink splice (slotSplice i) t)) := by
      rw [halve_value,← arc_target,← slot_pairs,arc_source]
    change H (halve.symm (F (linkMap panelA (sampleLink panelA (slotA i) t))))=_
    rw [hF _ (outside_slot i t),he,Homeomorph.symm_apply_apply,← splice_param, hH,panel_param]

#print axioms slot_labels
#print axioms slot_pairs
#print axioms slot_outer
#print axioms splice_param
#print axioms panel_param
#print axioms outside_slot
#print axioms from_marked
end KnotGeometry.BlueTwistSlotMarks
