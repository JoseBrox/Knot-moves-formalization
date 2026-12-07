import KnotGeometry.BlueSlideCoreUnion
import KnotGeometry.BlueFullRadialLeg

/-! Exact image of the restored band-sum core after the relative
upper-parallel transport. Both complementary original core arcs and
both *full* affine-chart legs are identified, with their actual
longitude cuts and no omitted endpoints. -/
noncomputable section
namespace KnotGeometry.BlueRecenteredCore
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BlueTwoStageMotion BlueSlideExterior BlueSlideCore
open BlueSlideCoreUnion BlueFullRadialLeg BlueUpperParallelTransport BlueEnlargedUpper
open BlueRadialBand BlueRoundCoordinates BlueStagedTransport
open TwoStageDetour
open scoped Topology
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (E : Admissible)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)

/-- The excluded upper attaching interval is open: its two endpoints
belong to the complementary arc as well as the new band legs. -/
def upperParams : Set Circle := {w | ¬ ∃ v : Time, (0<v.val ∧ v.val<1) ∧ w=longitude E.D v}

theorem phase_range : range (BlueSlideCore.phase E)=upperParams E := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩ ⟨v,hv,he⟩
    exact phase_not_interior E p v hv he
  · intro hw
    let b := (BlueMeridianChart.perimeter E.D.ρ).symm w
    let r := RadialDiskChart.fromDirection 1 (by norm_num) (by norm_num) b
    have hb := RadialDiskChart.from_r 1 (by norm_num) (by norm_num) b
    have hr : RadialDiskChart.r r=1 := hb
    have hside : r.1.val=0 ∨ r.2.val=0 ∨ r.2.val=1 := by
      by_contra hn
      push_neg at hn
      have hx : r.1.val=1 := by
        change max |2*r.1.val-1| |2*r.2.val-1|=1 at hr
        rcases max_cases |2*r.1.val-1| |2*r.2.val-1| with h|h
        · rw [h.1] at hr
          rcases abs_cases (2*r.1.val-1) with h0|h0
          · linarith [h0.1]
          · exact (hn.1 (by linarith [h0.1])).elim
        · rw [h.1] at hr
          rcases abs_cases (2*r.2.val-1) with h0|h0
          · exact (hn.2.2 (by linarith [h0.1])).elim
          · exact (hn.2.1 (by linarith [h0.1])).elim
      have hd : RadialDiskChart.direction r=b := RadialDiskChart.from_direction 1 (by norm_num) (by norm_num) b
      have he : RadialDiskChart.direction r=SquarePhaseDegree.right r.2 := by
        apply Subtype.ext
        rw [RadialDiskChart.direction_value _ (by rw [hr]; norm_num),hr]
        change ((2*r.1.val-1)/1,(2*r.2.val-1)/1)=(1,2*r.2.val-1)
        rw [hx]
        norm_num
      apply hw
      refine ⟨r.2,⟨lt_of_le_of_ne r.2.property.1 (Ne.symm hn.2.1),lt_of_le_of_ne r.2.property.2 hn.2.2⟩,?_⟩
      change w=BlueParallelBand.longitude (BlueParallelBand.topTime E.D.ρ r.2)
      rw [← BlueMeridianChart.perimeter_right,← he,hd]
      exact ((BlueMeridianChart.perimeter E.D.ρ).apply_symm_apply w).symm
    let p : ↥AmbientDetour.otherEdges := ⟨((r.1.val,r.2.val),0),
      ⟨r.1.property.1,r.1.property.2,r.2.property.1,r.2.property.2,rfl,hside⟩⟩
    refine ⟨p,?_⟩
    have he : baseRect p=r := by apply Prod.ext <;> apply Subtype.ext <;> rfl
    unfold BlueSlideCore.phase
    rw [he,show RadialDiskChart.direction r=b from RadialDiskChart.from_direction 1 (by norm_num) (by norm_num) b]
    exact (BlueMeridianChart.perimeter E.D.ρ).apply_symm_apply w

def upperPart : Set Sphere3 := (fun w : Circle => (upper E.D).tube () (zeroDisk,w)) '' upperParams E

theorem moved_upper : move E.A '' range (fun p : ↥AmbientDetour.otherEdges => (collarExterior E p).val)=upperPart E := by
  ext x
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    change move E.A (collarExterior E p).val∈upperPart E
    rw [collarExterior_value,parallel_to_core]
    exact ⟨BlueSlideCore.phase E p,by rw [← phase_range E]; exact ⟨p,rfl⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    rw [← phase_range E] at hw
    obtain ⟨p,rfl⟩ := hw
    refine ⟨_,⟨p,rfl⟩,?_⟩
    change move E.A (collarExterior E p).val=(upper E.D).tube () (zeroDisk,BlueSlideCore.phase E p)
    rw [collarExterior_value,parallel_to_core]

def lowerParams : Set Circle := (range BlueDetourArc.lowerLongitude)ᶜ

theorem lower_param_iff (w : Circle) :
    retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)∈remainder E ↔ w∈lowerParams := by
  have hm : retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)∈lowerCore E := ⟨w,rfl⟩
  simp only [remainder,Set.mem_diff,hm,true_and,lowerParams,Set.mem_compl_iff,rightSide,Set.mem_range,first_right]
  constructor
  · intro h ⟨v,hv⟩
    apply h
    exact ⟨v,by rw [hv]⟩
  · intro h ⟨v,hv⟩
    apply h
    have ht := StagedTubeSystem.outside_injective (upper E.D) hv
    have hp : (actual E.D).tube (.inr 1) (zeroDisk,BlueDetourArc.lowerLongitude v)=
        (actual E.D).tube (.inr 1) (zeroDisk,w) := congrArg (fun x : Exterior (upper E.D) => x.val) ht
    have he := (actual E.D).injective_tube (.inr 1) hp
    exact ⟨v,congrArg Prod.snd he⟩

def lowerPart : Set Sphere3 := (fun w : Circle => (actual E.D).tube (.inr 1) (zeroDisk,w)) '' lowerParams

theorem moved_remainder : move E.A '' remainderSet E=lowerPart E := by
  ext x
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rw [fixed_other E.A 1 (by decide)]
    exact ⟨w,(lower_param_iff E w).mp hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,⟨w,(lower_param_iff E w).mpr hw,rfl⟩,fixed_other E.A 1 (by decide) _⟩

/-- The complete new leg, parameterized from the original upper core
to the original lower core in physical three-space. -/
def legPart (v : Time) : Set Sphere3 := fullLeg E v '' Icc 0 finishQ

theorem modelQ_onto (q : ℝ) (hq : q∈Icc (BlueRadialExteriorChart.startQ E) finishQ) :
    ∃ t : Time, BlueRadialExteriorChart.modelQ E t.val=q := by
  have hg := BlueRadialExteriorChart.gap_pos E
  refine ⟨⟨(q-BlueRadialExteriorChart.startQ E)/(finishQ-BlueRadialExteriorChart.startQ E),
    div_nonneg (sub_nonneg.mpr hq.1) hg.le,(div_le_one hg).mpr (by linarith [hq.2])⟩,?_⟩
  unfold BlueRadialExteriorChart.modelQ
  dsimp only
  field_simp [hg.ne'] <;> ring

theorem moved_leg_at (v t : Time) :
    move E.A (bandExterior E (⟨((t.val,v.val),0),⟨t.property.1,t.property.2,v.property.1,v.property.2,rfl⟩⟩)).val=
      fullLeg E v (stretch E (BlueRadialExteriorChart.modelQ E t.val)) := by
  let p : ↥BlueRadialExteriorChart.rect := ⟨((t.val,v.val),0),⟨t.property.1,t.property.2,v.property.1,v.property.2,rfl⟩⟩
  change move E.A (BlueRadialAdmissible.physicalBand E (BlueRadialExteriorChart.parameter E p))=_
  have hq := BlueRadialExteriorChart.parameter_q E p
  have he : (BlueRadialExteriorChart.parameter E p).2=v := by apply Subtype.ext; rfl
  have h₀ : 3*E.D.ρ/2≤BlueRecenteredBand.q E (BlueRadialExteriorChart.parameter E p) := by
    change BlueRadialExteriorChart.startQ E≤qAt E.D.ρ (BlueRadialExteriorChart.parameter E p).1
    rw [hq]
    exact (BlueRadialExteriorChart.modelQ_bounds E t.val t.property).1
  rw [moved_band E _ h₀,he]
  change fullLeg E v (stretch E (qAt E.D.ρ (BlueRadialExteriorChart.parameter E p).1))=_
  rw [hq]

theorem moved_leg (v : Time) :
    move E.A '' range (fun t : Time => (bandExterior E
      ⟨((t.val,v.val),0),⟨t.property.1,t.property.2,v.property.1,v.property.2,rfl⟩⟩).val)=legPart E v := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    rw [moved_leg_at]
    have hh := BlueRadialExteriorChart.modelQ_bounds E t.val t.property
    exact ⟨_,stretch_range E _ hh.1 hh.2,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨q,hq,hqr⟩ := stretch_surjective E r hr
    obtain ⟨t,ht⟩ := modelQ_onto E q hq
    refine ⟨_,⟨t,rfl⟩,?_⟩
    rw [moved_leg_at,ht,hqr]

theorem moved_first : move E.A '' range (firstLeg E)=legPart E zeroTime := moved_leg E zeroTime

theorem moved_second : move E.A '' range (secondLeg E)=legPart E oneTime := moved_leg E oneTime

/-- The complete actual lower survivor after the boundary-relative
ambient transport, with both inclusions and exact source cuts. -/
theorem moved_core_union (R : Restriction E) :
    move E.A '' range (restoredLower E R)=
      (upperPart E ∪ (legPart E zeroTime ∪ legPart E oneTime)) ∪ lowerPart E := by
  rw [restored_core_union,Set.image_union,Set.image_union,Set.image_union,moved_upper,moved_first,moved_second,moved_remainder]

#print axioms phase_range
#print axioms lower_param_iff
#print axioms moved_upper
#print axioms moved_remainder
#print axioms modelQ_onto
#print axioms moved_leg_at
#print axioms moved_leg
#print axioms moved_core_union
end KnotGeometry.BlueRecenteredCore
