import KnotGeometry.BlueTwoStageMotion
import KnotGeometry.ExteriorTubePullback
import KnotGeometry.FramedTubeRestriction

/-! Return the actual transported framed lower tube to the original
sphere. The entire alternate meridian arc lies in the strict annular
exterior, not in the attached filling piece. Radial restriction keeps
the entire transported parametrization, and the blue and red tubes
are carried back unchanged. The resulting simultaneous surgery is
an actual framed band-sum presentation prior to cancellation. -/
noncomputable section
namespace KnotGeometry.BlueSlideExterior
open Set PolygonCycle FramedTubes FramingCoordinates CoreTubeFilling
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BlueTwoStageMotion
open BlueStagedTransport BlueFilledCollar
open TwoStageDetour CompactDetourMotion
open ExteriorTubePullback
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (E : Admissible)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)
local instance : CompactSpace (X E) := by
  letI : CompactSpace (Exterior (upper E.D)) :=
    isCompact_iff_compactSpace.mp (upper E.D).removed_open.isClosed_compl.isCompact
  exact inferInstance

local notation "L" => upper E.D

theorem original_safe (i : Keep) (t : Torus) : retainedClass E.D i.val i.property t∈safe L := by
  rintro ⟨v,hv⟩
  exact StagedTubeSystem.tube_no_seam L (rest E.D) (disjoint E.D) i t v hv.symm

theorem first_safe (p : ↥CompactDetourMotion.rect) : surface (first E) p∈safe L := by
  rw [first_surface]
  rintro ⟨v,hv⟩
  exact BlueBandChart.no_seam E.D (BlueRadialExteriorChart.lift E
    (BlueRadialExteriorChart.liftRect E ⟨p.val,p.property⟩)) v hv.symm

theorem collar_norm (p : ↥AmbientDetour.otherEdges) :
    let c : BlueRadialCollarChart.Model := ⟨p.val,
      BlueRadialCollarChart.rect_domain p.val (other_rect p.val p.property)⟩
    ‖(BlueRadialCollarChart.coordinates E.D.ρ c).val.1.val‖=BlueRadialCollarChart.scale := by
  dsimp only
  change ‖RadialDiskChart.diskVal (BlueMeridianChart.perimeter E.D.ρ)
    (BlueRadialCollarChart.toRect _)‖=_
  rw [RadialDiskChart.diskVal_norm]
  change max |2*BlueRadialCollarChart.coord p.val.1.1-1|
    |2*BlueRadialCollarChart.coord p.val.1.2-1|=BlueRadialCollarChart.scale
  have hp := p.property
  change 0≤p.val.1.1 ∧ p.val.1.1≤1 ∧ 0≤p.val.1.2 ∧ p.val.1.2≤1 ∧ p.val.2=0 ∧
    (p.val.1.1=0 ∨ p.val.1.2=0 ∨ p.val.1.2=1) at hp
  unfold BlueRadialCollarChart.coord BlueRadialCollarChart.scale
  have hx : |2*(1/2+(3/4:ℝ)*(p.val.1.1-1/2))-1|≤3/4 := by
    apply abs_le.mpr
    exact ⟨by linarith [hp.1],by linarith [hp.2.1]⟩
  have hy : |2*(1/2+(3/4:ℝ)*(p.val.1.2-1/2))-1|≤3/4 := by
    apply abs_le.mpr
    exact ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2.1]⟩
  apply le_antisymm (max_le hx hy)
  rcases hp.2.2.2.2.2 with h|h|h
  · calc
      (3/4:ℝ)=|2*(1/2+(3/4:ℝ)*(p.val.1.1-1/2))-1| := by rw [h]; norm_num [abs_of_nonneg]
      _ ≤ _ := le_max_left _ _
  · calc
      (3/4:ℝ)=|2*(1/2+(3/4:ℝ)*(p.val.1.2-1/2))-1| := by rw [h]; norm_num [abs_of_nonneg]
      _ ≤ _ := le_max_right _ _
  · calc
      (3/4:ℝ)=|2*(1/2+(3/4:ℝ)*(p.val.1.2-1/2))-1| := by rw [h]; norm_num [abs_of_nonneg]
      _ ≤ _ := le_max_right _ _

theorem alternate_safe (x : X E) (hx : x∈alternate (second E)) : x∈safe L := by
  rw [← TwoStageDetour.other_eq] at hx
  obtain ⟨p,rfl⟩ := hx
  change surface (second E) ⟨p.val,other_rect p.val p.property⟩∈safe L
  rw [second_surface]
  rintro ⟨⟨⟨⟩,t⟩,ht⟩
  let c : BlueRadialCollarChart.Model := ⟨p.val,
      BlueRadialCollarChart.rect_domain p.val (other_rect p.val p.property)⟩
  change filler L (⟨(),t⟩ : Piece Unit)=BlueRadialCollarChart.embed E.A c at ht
  unfold ExteriorTubePullback.filler at ht
  rw [← actualCollar_filler E.A t] at ht
  have h := (actualCollar E.A).injective_tube () ht
  have hn := congrArg (fun u : Torus => ‖u.1.val‖) h
  change ‖(scaledDisk (1/2) (by norm_num) (by norm_num) t.1).val‖=
      ‖(BlueRadialCollarChart.coordinates E.D.ρ c).val.1.val‖ at hn
  rw [scaledDisk_norm,collar_norm E p] at hn
  unfold BlueRadialCollarChart.scale at hn
  have hb := diskNorm t.1
  linarith

theorem lower_safe (w : Circle) :
    (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w)∈safe L := by
  have hm : (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w)∈
      (alternate (second E)∪legs (first E))∪remainder E := by
    rw [← output_lower]
    exact ⟨w,rfl⟩
  rcases hm with (h|h)|h
  · exact alternate_safe E _ h
  · rcases h with ⟨v,hv⟩|⟨v,hv⟩
    · rw [← hv]
      exact first_safe E _
    · rw [← hv]
      exact first_safe E _
  · obtain ⟨v,hv⟩ := h.1
    rw [← hv]
    exact original_safe E ⟨.inr 1,by decide⟩ _

abbrev Other := Unit ⊕ Unit

def labels : Unit ⊕ Other ≃ Keep where
  toFun i := match i with
    | .inl _ => ⟨.inr 1,by decide⟩
    | .inr (.inl _) => ⟨.inl (),by decide⟩
    | .inr (.inr _) => ⟨.inr 2,by decide⟩
  invFun i := match i.val with
    | .inl _ => .inr (.inl ())
    | .inr j => if j=1 then .inl () else .inr (.inr ())
  left_inv := by rintro (⟨⟩|(⟨⟩|⟨⟩)) <;> rfl
  right_inv := by
    rintro ⟨i,hi⟩
    cases i with
    | inl i => cases i; rfl
    | inr i => fin_cases i <;> first | exact (hi rfl).elim | rfl

def Q : FramedTubes (X E) Unit where
  tube := fun _ => (output E).tube ⟨.inr 1,by decide⟩
  continuous_tube := fun _ => (output E).continuous_tube _
  injective_tube := fun _ => (output E).injective_tube _
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => (output E).interior_open _

def M : FramedTubes (X E) Other where
  tube := fun i => (output E).tube (labels (.inr i))
  continuous_tube := fun i => (output E).continuous_tube _
  injective_tube := fun i => (output E).injective_tube _
  component_of_eq := fun h => Sum.inr.inj (labels.injective ((output E).component_of_eq h))
  interior_open := fun i => (output E).interior_open _

theorem Q_disjoint (i : Other) (t u : Torus) : (Q E).tube () t≠(M E).tube i u := by
  intro h
  have he : labels (.inl ())=labels (.inr i) := (output E).component_of_eq h
  exact Sum.noConfusion (labels.injective he)

theorem pair_eq : StagedTubeSystem.pair (Q E) (M E) (Q_disjoint E)=TubeRelabel.relabel (output E) labels := by
  apply TubeRelabel.eq_of_tubes
  funext i t
  cases i <;> rfl

theorem M_safe (i : Other) (t : Torus) : (M E).tube i t∈safe L := by
  rcases i with ⟨⟩|⟨⟩
  · change (output E).tube ⟨.inl (),by decide⟩ t∈safe L
    rw [output_blue]
    exact original_safe E ⟨.inl (),by decide⟩ t
  · change (output E).tube ⟨.inr 2,by decide⟩ t∈safe L
    rw [output_red]
    exact original_safe E ⟨.inr 2,by decide⟩ t

theorem small_lower : ∃ (r : ℝ) (hr : 0<r) (hr' : r<1),
    ∀ t : Torus,(Q E).tube () (coreMap r hr hr' t)∈safe L :=
  restrict_core ((Q E).tube ()) ((Q E).continuous_tube ()) (safe L) (safe_open L) (lower_safe E)

structure Restriction where
  r : ℝ
  pos : 0<r
  small : r<1
  inside : ∀ t : Torus,(Q E).tube () (coreMap r pos small t)∈safe L

theorem restriction_exists : Nonempty (Restriction E) := by
  obtain ⟨r,hr,hr',h⟩ := small_lower E
  exact ⟨⟨r,hr,hr',h⟩⟩

variable (R : Restriction E)

def reduced := StagedTubeSystem.pair
  (FilledTubeCollar.source (Q E) R.r R.pos R.small) (M E)
  (FramedTubeRestriction.restricted_disjoint (Q E) R.r R.pos R.small (M E) (Q_disjoint E))

theorem reduced_safe (i : Unit ⊕ Other) (t : Torus) : (reduced E R).tube i t∈safe L := by
  rcases i with ⟨⟩|i
  · exact R.inside t
  · exact M_safe E i t

def restoredSlide := pulled L (reduced E R) (reduced_safe E R)

def restoredPair := StagedTubeSystem.pair L (restoredSlide E R)
  (pulled_disjoint L (reduced E R) (reduced_safe E R))

def actualBandSumFilling : Filled (actual E.D) ≃ₜ Filled (restoredPair E R) :=
  (sourceFillingTransport E).trans
    ((TubeRelabel.filled (output E) labels).symm.trans
      ((FramedTubeRestriction.filledEq (pair_eq E).symm).trans
        ((FramedTubeRestriction.restrictWithOthers (Q E) R.r R.pos R.small (M E) (Q_disjoint E)).symm.trans
          (pullFilling L (reduced E R) (reduced_safe E R)).symm)))

theorem restored_value (i : Unit ⊕ Other) (t : Torus) :
    enter L (pullPoint L (reduced E R) (reduced_safe E R) i t)=(reduced E R).tube i t :=
  pullPoint_value L (reduced E R) (reduced_safe E R) i t

theorem retained_original (i : Keep) (t : Torus) :
    enter L ⟨(actual E.D).tube i.val t,fun ⟨u,hu⟩ =>
      retained_closed_avoid E.D i.val i.property t u hu⟩=retainedClass E.D i.val i.property t := rfl

theorem restored_blue (t : Torus) :
    (restoredSlide E R).tube (.inr (.inl ())) t=(actual E.D).tube (.inl ()) t := by
  let p : Free L := ⟨(actual E.D).tube (.inl ()) t,fun ⟨u,hu⟩ =>
    retained_closed_avoid E.D (.inl ()) (by decide) t u hu⟩
  have he : enter L (pullPoint L (reduced E R) (reduced_safe E R) (.inr (.inl ())) t)=enter L p := by
    rw [restored_value]
    change (output E).tube ⟨.inl (),by decide⟩ t=retainedClass E.D (.inl ()) (by decide) t
    exact output_blue E t
  exact congrArg Subtype.val (enter_injective L he)

theorem restored_red (t : Torus) :
    (restoredSlide E R).tube (.inr (.inr ())) t=(actual E.D).tube (.inr 2) t := by
  let p : Free L := ⟨(actual E.D).tube (.inr 2) t,fun ⟨u,hu⟩ =>
    retained_closed_avoid E.D (.inr 2) (by decide) t u hu⟩
  have he : enter L (pullPoint L (reduced E R) (reduced_safe E R) (.inr (.inr ())) t)=enter L p := by
    rw [restored_value]
    change (output E).tube ⟨.inr 2,by decide⟩ t=retainedClass E.D (.inr 2) (by decide) t
    exact output_red E t
  exact congrArg Subtype.val (enter_injective L he)

#print axioms original_safe
#print axioms collar_norm
#print axioms alternate_safe
#print axioms lower_safe
#print axioms labels
#print axioms pair_eq
#print axioms restriction_exists
#print axioms reduced_safe
#print axioms actualBandSumFilling
#print axioms restored_blue
#print axioms restored_red
end KnotGeometry.BlueSlideExterior
