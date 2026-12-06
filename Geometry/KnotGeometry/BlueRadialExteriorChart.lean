import KnotGeometry.BlueRadialAdmissible
import KnotGeometry.BlueBandChart

/-! The exterior half of the two-stage detour, in an actual open
neighborhood of the radialized band truncated at radius 3/4 in the
enlarged filling collar. Reuse the already audited open embedding of
the original exterior chart by a genuine coordinate homeomorphism.
The entire lower source core in the new chart is the vertical line;
the left side is precisely the radius 3/4 meridian arc of the collar. -/
noncomputable section
namespace KnotGeometry.BlueRadialExteriorChart
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BlueEnlargedUpper
open BlueRoundCoordinates BlueReferenceSystem BluePreferredSystem
open StraightenedRegions CollarStraightening GraphDisks
open BlueRadialBand (finishQ finish_pos qAt q_bounds q_zero q_one q_injective)
open BlueSeamAffine (physical forward forward_lower physical_upper time_marked)
open BlueParallelBand (rad rad_eq)
open scoped Topology
set_option maxHeartbeats 6000000

variable (E : Admissible)

def startQ : ℝ := 3*E.D.ρ/2

theorem start_gt : E.D.ρ<startQ E := by unfold startQ; linarith [E.D.positive]
theorem start_lt : startQ E<finishQ := by unfold startQ; linarith [E.small,finish_pos]
theorem gap_pos : 0<finishQ-startQ E := sub_pos.mpr (start_lt E)

def modelQ (x : ℝ) : ℝ := startQ E+(finishQ-startQ E)*x

def affine : Space ≃ₜ R3 where
  toFun := fun p => (modelQ E p.1.1,p.1.2,p.2)
  invFun := fun q => (((q.1-startQ E)/(finishQ-startQ E),q.2.1),q.2.2)
  left_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    change (((startQ E+(finishQ-startQ E)*x-startQ E)/(finishQ-startQ E),y),z)=((x,y),z)
    apply Prod.ext
    · apply Prod.ext
      · field_simp [(gap_pos E).ne'] <;> ring
      · rfl
    · rfl
  right_inv := by
    rintro ⟨q,v,w⟩
    apply Prod.ext
    · change startQ E+(finishQ-startQ E)*((q-startQ E)/(finishQ-startQ E))=q
      field_simp [(gap_pos E).ne'] <;> ring
    · rfl
  continuous_toFun := by unfold modelQ; fun_prop
  continuous_invFun := by fun_prop

def chart : Space ≃ₜ R3 := (affine E).trans (physical E.D.ρ E.D.positive)

def oldCoordinates : Space ≃ₜ R3 :=
  (chart E).trans (BlueBandChart.physical E.D.ρ).symm

theorem old_physical (p : Space) :
    BlueBandChart.physical E.D.ρ (oldCoordinates E p)=chart E p :=
  (BlueBandChart.physical E.D.ρ).apply_symm_apply _

theorem new_flat (p : Space) :
    chartA (chart E p)=ax (forward E.D.ρ (modelQ E p.1.1,p.1.2,p.2)) :=
  chartA.apply_symm_apply _

theorem new_y (p : Space) : (chartA (chart E p)).2.1=200-modelQ E p.1.1 := by
  rw [new_flat]
  rfl

theorem old_q (p : Space) :
    (oldCoordinates E p).1=(modelQ E p.1.1-rad E.D.ρ)/(finishQ-rad E.D.ρ) := by
  have he := congrArg (fun x : R3 => (chartA x).2.1) (old_physical E p)
  rw [BlueBandChart.physical_flat,new_y] at he
  change mix (200-rad E.D.ρ) (2200/23) (oldCoordinates E p).1=200-modelQ E p.1.1 at he
  have hn : finishQ-rad E.D.ρ≠0 := by linarith [finish_pos,(BlueParallelBand.rad_bounds E.D.ρ).2]
  apply (eq_div_iff hn).mpr
  unfold mix at he
  unfold finishQ
  linear_combination -he

def domain : Set Space := (oldCoordinates E) ⁻¹' (BlueBandChart.domain E.D)
theorem domain_open : IsOpen (domain E) :=
  (BlueBandChart.domain_open E.D).preimage (oldCoordinates E).continuous

abbrev Model := ↥(domain E)

def lift : Model E ≃ₜ BlueBandChart.Domain E.D where
  toFun := fun p => ⟨oldCoordinates E p.val,p.property⟩
  invFun := fun p => ⟨(oldCoordinates E).symm p.val,by
    change oldCoordinates E ((oldCoordinates E).symm p.val)∈BlueBandChart.domain E.D
    rw [Homeomorph.apply_symm_apply]
    exact p.property⟩
  left_inv := fun p => Subtype.ext ((oldCoordinates E).symm_apply_apply _)
  right_inv := fun p => Subtype.ext ((oldCoordinates E).apply_symm_apply _)
  continuous_toFun := ((oldCoordinates E).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((oldCoordinates E).symm.continuous.comp continuous_subtype_val).subtype_mk _

def embed (p : Model E) : Filled (upper E.D) := BlueBandChart.fillMap E.D (lift E p)

theorem embed_openEmbedding : Topology.IsOpenEmbedding (embed E) := by
  have h := BlueBandChart.fillMap_openEmbedding E.D
  exact .of_continuous_injective_isOpenMap (h.continuous.comp (lift E).continuous)
    (h.injective.comp (lift E).injective) (h.isOpenMap.comp (lift E).isOpenMap)

theorem modelQ_bounds (x : ℝ) (hx : 0≤x ∧ x≤1) :
    startQ E≤modelQ E x ∧ modelQ E x≤finishQ := by
  unfold modelQ
  have h0 := mul_nonneg (gap_pos E).le hx.1
  have h1 := mul_le_mul_of_nonneg_left hx.2 (gap_pos E).le
  constructor <;> linarith

def rect : Set Space := {p | 0≤p.1.1 ∧ p.1.1≤1 ∧ 0≤p.1.2 ∧ p.1.2≤1 ∧ p.2=0}

def parameter (p : ↥rect) : BlueActualDetour.Rect := by
  let q := modelQ E p.val.1.1
  have hq := modelQ_bounds E p.val.1.1 ⟨p.property.1,p.property.2.1⟩
  have hg : 0<finishQ-E.D.ρ := by linarith [start_lt E,start_gt E]
  refine (⟨(q-E.D.ρ)/(finishQ-E.D.ρ),?_,?_⟩,
    ⟨p.val.1.2,p.property.2.2.1,p.property.2.2.2.1⟩)
  · exact div_nonneg (by dsimp [q]; linarith [hq.1,start_gt E]) hg.le
  · exact (div_le_one hg).mpr (by dsimp [q]; linarith [hq.2])

theorem parameter_q (p : ↥rect) :
    qAt E.D.ρ (parameter E p).1=modelQ E p.val.1.1 := by
  have hn : finishQ-E.D.ρ≠0 := by linarith [start_lt E,start_gt E]
  unfold qAt mix
  rw [rad_eq _ ⟨E.D.positive.le,E.D.small⟩]
  change (1-(modelQ E p.val.1.1-E.D.ρ)/(finishQ-E.D.ρ))*E.D.ρ+
    ((modelQ E p.val.1.1-E.D.ρ)/(finishQ-E.D.ρ))*finishQ=modelQ E p.val.1.1
  field_simp [hn] <;> ring

theorem parameter_pos (p : ↥rect) : 0<(parameter E p).1.val := by
  change 0<(modelQ E p.val.1.1-E.D.ρ)/(finishQ-E.D.ρ)
  have hq := (modelQ_bounds E p.val.1.1 ⟨p.property.1,p.property.2.1⟩).1
  exact div_pos (by linarith [start_gt E]) (by linarith [start_gt E,start_lt E])

theorem chart_band (p : ↥rect) :
    chart E p.val=BlueRadialBand.band E.D.ρ (parameter E p) := by
  rw [BlueRadialBand.physical_value _ E.D.positive,parameter_q]
  change physical E.D.ρ E.D.positive (modelQ E p.val.1.1,p.val.1.2,p.val.2)=
    physical E.D.ρ E.D.positive (modelQ E p.val.1.1,p.val.1.2,0)
  rw [p.property.2.2.2.2]

theorem rect_in_domain (p : ↥rect) : p.val∈domain E := by
  change oldCoordinates E p.val∈BlueBandChart.domain E.D
  refine ⟨?_,?_,?_⟩
  · rw [old_q,rad_eq _ ⟨E.D.positive.le,E.D.small⟩]
    have hq := (modelQ_bounds E p.val.1.1 ⟨p.property.1,p.property.2.1⟩).1
    exact div_pos (by linarith [start_gt E]) (by linarith [start_gt E,start_lt E])
  · have he : BlueBandChart.flat E.D.ρ (oldCoordinates E p.val)=
      BlueRadialBand.flat E.D.ρ (parameter E p) := by
      rw [← BlueBandChart.physical_flat,old_physical,chart_band,BlueRadialBand.flat_value]
    rw [he]
    have hi := BlueRadialBand.flat_inner E.D.ρ (parameter E p)
    have hh := BlueRadialBand.h_inside E.D.ρ (qAt E.D.ρ (parameter E p).1)
      (parameter E p).2 (q_bounds E.D.ρ (parameter E p).1).1
    rw [← BlueRadialBand.flat_z] at hh
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hh.1,hh.2⟩
  · have he : BlueBandChart.spherical E.D.ρ (oldCoordinates E p.val)=
        BlueRadialAdmissible.physicalBand E (parameter E p) := by
      change blueSphere (BlueBandChart.physical E.D.ρ (oldCoordinates E p.val))=_
      rw [old_physical,chart_band]
      rfl
    rw [he]
    rintro (⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩)
    · have h := congrArg Subtype.val (BlueRadialAdmissible.upper_exact E (parameter E p) t ht.symm).1
      change (parameter E p).1.val=0 at h
      linarith [parameter_pos E p]
    · exact BlueRadialAdmissible.band_avoids_blue E _ _ ht.symm
    · exact BlueRadialAdmissible.band_avoids_red E _ _ ht.symm

def liftRect (p : ↥rect) : Model E := ⟨p.val,rect_in_domain E p⟩

theorem embed_band (p : ↥rect) :
    embed E (liftRect E p)=
      DetourDisk.outsideClass (upper E.D) (longitude E.D) (-1)
        (BlueRadialAdmissible.detourBand E) (parameter E p) := by
  apply congrArg (fun x : Exterior (upper E.D) =>
    Quot.mk (Seam (upper E.D).surgeryAttach pieceInclusion) (.inl x))
  apply Subtype.ext
  change blueSphere (BlueBandChart.physical E.D.ρ (oldCoordinates E p.val))=
    blueSphere (BlueRadialBand.band E.D.ρ (parameter E p))
  rw [old_physical,chart_band]

theorem source_line (p : Model E) (h : chart E p.val∈other Figure2Realizations.panelA 2) :
    p.val.1.1=1 ∧ p.val.2=0 := by
  have hp : (oldCoordinates E p.val).1=1 ∧ (oldCoordinates E p.val).2.2=0 := by
    apply (BlueBandChart.source_line E.D (oldCoordinates E p.val) (lift E p).property).mp
    rw [old_physical]
    exact h
  have he := congrArg (fun x : R3 => chartA x) (old_physical E p.val)
  rw [BlueBandChart.physical_flat,new_flat] at he
  have hy := congrArg (fun x : R3 => x.2.1) he
  change mix (200-rad E.D.ρ) (2200/23) (oldCoordinates E p.val).1=
    200-modelQ E p.val.1.1 at hy
  rw [hp.1] at hy
  simp [mix] at hy
  have hq : modelQ E p.val.1.1=finishQ := by unfold finishQ; linarith
  have hx : p.val.1.1=1 := by
    unfold modelQ at hq
    have hh : (finishQ-startQ E)*(p.val.1.1-1)=0 := by linear_combination hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (gap_pos E).ne')
  rw [hq,forward_lower _ _ _ _ finish_pos.le] at he
  have ha : ax (30-p.val.2,200-finishQ,(p.val.1.2-1/2)/10)=
    (30-p.val.2,200-finishQ,(p.val.1.2-1/2)/10) := by
    unfold ax
    apply xStraight_fixed _ _ _ _ _ _ _ _ _ (by norm_num)
    exact Or.inr (Or.inr (Or.inl (by norm_num [finishQ])))
  rw [ha] at he
  have hz := congrArg Prod.fst he
  change mix (BlueBandChart.topX E.D.ρ (oldCoordinates E p.val).2.1) 30
    (oldCoordinates E p.val).1+(oldCoordinates E p.val).2.2=30-p.val.2 at hz
  rw [hp.1,hp.2] at hz
  simp [mix] at hz
  exact ⟨hx,by linarith⟩

def rightPoint (v : Time) : ↥rect :=
  ⟨((1,v.val),0),⟨by norm_num,by norm_num,v.property.1,v.property.2,rfl⟩⟩

theorem right_parameter (v : Time) : parameter E (rightPoint v)=(oneTime,v) := by
  apply Prod.ext
  · apply q_injective E.D.ρ
    rw [parameter_q,q_one]
    change modelQ E 1=finishQ
    unfold modelQ
    ring
  · rfl

theorem right_value (v : Time) :
    embed E (liftRect E (rightPoint v))=
      retainedClass E.D (.inr 1) (by decide) (zeroDisk,BlueDetourArc.lowerLongitude v) := by
  rw [embed_band,right_parameter]
  apply congrArg (fun x : Exterior (upper E.D) =>
    Quot.mk (Seam (upper E.D).surgeryAttach pieceInclusion) (.inl x))
  apply Subtype.ext
  change BlueRadialAdmissible.physicalBand E (oneTime,v)=_
  unfold BlueRadialAdmissible.physicalBand
  rw [BlueRadialBand.lower_side]
  exact BlueDetourArc.lower_band_value E.D v

/-- On the overlap with the actual enlarged collar, each point of the
central band is exactly the radial meridian section, not just an
isotopic arc. -/
theorem annular_band (p : ↥rect) (h : modelQ E p.val.1.1≤2*E.D.ρ) :
    let a := modelQ E p.val.1.1/(2*E.D.ρ)
    ∃ (ha : 1/2≤a) (ha' : a≤1),
      embed E (liftRect E p)=
        (BlueFilledCollar.actualCollar E.A).tube ()
          (CoreTubeFilling.angularExchange (1/2) (by norm_num) (by norm_num)
            (BlueFilledCollar.radialExterior a ha ha'
              (longitude E.D (parameter E p).2))).val := by
  let q := modelQ E p.val.1.1
  let a := q/(2*E.D.ρ)
  have hq := (modelQ_bounds E p.val.1.1 ⟨p.property.1,p.property.2.1⟩).1
  have h2 : 0<2*E.D.ρ := by positivity
  have ha : 1/2≤a := (le_div_iff₀ h2).mpr (by dsimp [a,q]; linarith [hq,start_gt E])
  have ha' : a≤1 := (div_le_one h2).mpr h
  refine ⟨ha,ha',?_⟩
  rw [embed_band,BlueFilledCollar.actualCollar_annular]
  apply congrArg (fun x : Exterior (upper E.D) =>
    Quot.mk (Seam (upper E.D).surgeryAttach pieceInclusion) (.inl x))
  apply Subtype.ext
  rw [FilledCollarCoordinates.annularAt_val]
  change BlueRadialAdmissible.physicalBand E (parameter E p)=
    (bigUpper E.A).tube () (BlueFilledCollar.radialDisk a (by linarith) ha',
      longitude E.D (parameter E p).2)
  rw [BlueFilledCollar.physical_radial]
  unfold BlueRadialAdmissible.physicalBand
  rw [BlueRadialBand.physical_value _ E.D.positive,parameter_q]
  have htime := BlueParallelBand.timeValue_bounds E.D.ρ (parameter E p).2
  have ht : 0≤BlueSeamAffine.time E.D.ρ (parameter E p).2.val ∧
      BlueSeamAffine.time E.D.ρ (parameter E p).2.val≤1 := by
    rw [time_marked]
    exact ⟨htime.1.le,htime.2.le⟩
  rw [physical_upper _ E.D.positive _ _ _ (by linarith [hq,start_gt E])
    (by linarith [E.small]) ht,time_marked]
  apply congrArg blueSphere
  have he : 2*E.D.ρ*a=q := by dsimp [a]; field_simp [h2.ne'] <;> ring
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change 200-q=200-2*E.D.ρ*a
      rw [he]
    · ring

#print axioms affine
#print axioms old_q
#print axioms embed_openEmbedding
#print axioms rect_in_domain
#print axioms embed_band
#print axioms source_line
#print axioms right_value
#print axioms annular_band
end KnotGeometry.BlueRadialExteriorChart
