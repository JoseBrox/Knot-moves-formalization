import KnotGeometry.BlueBandSphereComparison
import KnotGeometry.BlueBandHeightNormalization

/-! A fixed, radius-independent geometric representative of the actual
band-sum core. The two cuts and the two straight legs are specified
in the straightened graph-disk chart, not by their crossing words. -/
noncomputable section
namespace KnotGeometry.BlueStandardBandCore
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueRecenteredCore BlueSlideCore
open BlueSlideExterior BlueRoundCoordinates BlueFullRadialLeg BlueBandSphereComparison
open BlueReferenceSystem BluePreferredSystem Figure2Realizations StraightenedRegions
open BlueSeamAffine BlueRadialBand BlueBandHeightNormalization SphereAmbientExtension
open GraphDisks PanelDisks MarkedDiskCollars SourcePassages CollarStraightening
open CoreTubeFilling BlueEnlargedUpper BlueFilledCollar
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- The three original retained curves in the straightened chart. -/
def trace (i : Fin 3) : Set R3 := range (fun w : Circle => chartA (LinkReferenceTubes.core idx i w))

theorem trace_retained (i : Fin 3) : trace i ⊆ transportedA := by
  rintro p ⟨w,rfl⟩
  exact ⟨_,⟨⟨idx i,(domainHomeo (P i).n).symm w⟩,idx_not_blue i,rfl⟩,rfl⟩

theorem trace_distinct (i j : Fin 3) (p : R3) (hi : p∈trace i) (hj : p∈trace j) : i=j := by
  obtain ⟨w,hw⟩ := hi
  obtain ⟨v,hv⟩ := hj
  exact LinkReferenceTubes.core_distinct idx idx_injective panelA_realized.good i j w v
    (chartA.injective (hw.trans hv.symm))

theorem upper_passage : vertical 30 200 ⊆ trace 0 := by
  rintro p ⟨s,hs,hs',rfl⟩
  let t : Time := ⟨paramA0 s,by constructor <;> unfold paramA0 <;> linarith⟩
  refine ⟨BlueParallelBand.longitude t,?_⟩
  change chartA (polygonMap (P 0) ((domainHomeo (P 0).n).symm ((domainHomeo (P 0).n) (sample BlueParallelBand.edge t))))=_
  rw [Homeomorph.symm_apply_apply]
  change chartA (linkMap panelA (sampleLink panelA edgeA0 t))=_
  exact A0_straight s hs hs'

theorem normalize_off_passage (ρ : ℝ) (p : R3) (hp : p∈transportedA) (hn : p∉vertical 30 200) : normalize ρ p=p := by
  rcases p with ⟨x,y,z⟩
  by_cases hb : (x,y,z)∈box gridA
  · have hm : (x,y,z)∈markedA := by rw [← A_exact_region]; exact ⟨hp,hb⟩
    rcases hm with hm|hm
    · exact (hn hm).elim
    · obtain ⟨s,_,_,he⟩ := hm
      have hy : y=2200/23 := congrArg (fun p : R3 => p.2.1) he
      exact normalize_fixed ρ x y z (Or.inr (Or.inr (Or.inl (by linarith))))
  · apply normalize_fixed
    by_contra hn'
    push_neg at hn'
    apply hb
    refine ⟨?_,?_⟩
    · change 20≤x ∧ x≤40 ∧ 80≤y ∧ y≤210
      exact ⟨hn'.1.le,hn'.2.1.le,by linarith [hn'.2.2.1],hn'.2.2.2.1.le⟩
    · change -(↑MarkedDiskCollars.width : ℝ) ≤ z ∧ z ≤ (↑MarkedDiskCollars.width : ℝ)
      constructor <;> norm_num [MarkedDiskCollars.width] <;> linarith [hn'.2.2.2.2.1,hn'.2.2.2.2.2]

theorem normalize_vertical (ρ : ℝ) : normalize ρ '' vertical 30 200=vertical 30 200 := by
  ext p
  have hm := (normHeight_strict ρ (30,200)).monotone
  have h₀ := normHeight_off ρ (30,200) (-(1/10)) (Or.inl (by norm_num))
  have h₁ := normHeight_off ρ (30,200) (1/10) (Or.inr le_rfl)
  constructor
  · rintro ⟨_,⟨z,hz,hz',rfl⟩,rfl⟩
    rw [normalize_value]
    exact ⟨_,by simpa only [h₀] using hm hz,by simpa only [h₁] using hm hz',rfl⟩
  · rintro ⟨z,hz,hz',rfl⟩
    obtain ⟨⟨x,y,s⟩,he⟩ := (BlueBandHeightNormalization.normalize ρ).surjective (30,200,z)
    rw [normalize_value] at he
    have hx : x=30 := congrArg Prod.fst he
    have hy : y=200 := congrArg (fun p : R3 => p.2.1) he
    subst x; subst y
    have hh : normHeight ρ (30,200) s=z := congrArg (fun p : R3 => p.2.2) he
    have hs : -(1/10:ℝ)≤s := by
      by_contra hn
      have hc := normHeight_strict ρ (30,200) (lt_of_not_ge hn)
      rw [h₀,hh] at hc
      linarith
    have hs' : s≤1/10 := by
      by_contra hn
      have hc := normHeight_strict ρ (30,200) (lt_of_not_ge hn)
      rw [h₁,hh] at hc
      linarith
    exact ⟨(30,200,s),⟨s,hs,hs',rfl⟩,by rw [normalize_value,hh]⟩

theorem normalize_trace (ρ : ℝ) (i : Fin 3) : normalize ρ '' trace i=trace i := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    by_cases h : q∈vertical 30 200
    · have he := trace_distinct i 0 q hq (upper_passage h)
      rw [he]
      apply upper_passage
      rw [← normalize_vertical ρ]
      exact ⟨q,h,rfl⟩
    · rwa [normalize_off_passage ρ q (trace_retained i hq) h]
  · intro hp
    by_cases h : p∈vertical 30 200
    · have he := trace_distinct i 0 p hp (upper_passage h)
      rw [← normalize_vertical ρ] at h
      obtain ⟨q,hq,hqp⟩ := h
      exact ⟨q,he ▸ upper_passage hq,hqp⟩
    · exact ⟨p,hp,normalize_off_passage ρ p (trace_retained i hp) h⟩

def interiorTime : Set Time := {v | 0<v.val ∧ v.val<1}
def cut (y : ℝ) (s : Set Time) : Set R3 := (fun v => (30,y,BlueSourceBand.height v)) '' s

def rawUpperCut (ρ : ℝ) : Set R3 := (fun v : Time => (30,200,hValue ρ 0 v.val 0)) '' interiorTime

theorem normalize_upperCut (ρ : ℝ) : normalize ρ '' rawUpperCut ρ=cut 200 interiorTime := by
  unfold rawUpperCut cut
  rw [Set.image_image]
  apply congrArg (fun f : Time → R3 => f '' interiorTime)
  funext v
  simpa only [sub_zero] using normalize_band ρ 0 v le_rfl (by linarith [finish_pos])

theorem normalize_lowerCut (ρ : ℝ) : normalize ρ '' cut (2200/23) univ=cut (2200/23) univ := by
  unfold cut
  rw [Set.image_image]
  apply congrArg (fun f : Time → R3 => f '' univ)
  funext v
  exact normalize_fixed ρ 30 (2200/23) (BlueSourceBand.height v) (Or.inr (Or.inr (Or.inl (by norm_num))))

variable (E : Admissible)

theorem upper_chart_cut (v : Time) : chartA (LinkReferenceTubes.core idx 0 (longitude E.D v))=
    (30,200,hValue E.D.ρ 0 v.val 0) := by
  have h := fullLeg_radial E v 0 (by norm_num) (by norm_num)
  have hz : radialDisk 0 (by norm_num) (by norm_num)=zeroDisk := by apply Subtype.ext; simp [radialDisk,zeroDisk,diskOf]
  rw [hz,mul_zero] at h
  have hb := small_big E.A 0 (zeroDisk,longitude E.D v)
  change (upper E.D).tube () (zeroDisk,longitude E.D v)=(bigUpper E.A).tube () (halfMap (zeroDisk,longitude E.D v)) at hb
  have hh : halfMap (zeroDisk,longitude E.D v)=(zeroDisk,longitude E.D v) := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    simp [halfMap,coreMap,scaledDisk,zeroDisk,diskOf]
  rw [hh,h] at hb
  have he := planeMove_leg E v 0 ⟨le_rfl,by linarith [finish_pos]⟩
  rw [← hb] at he
  change planeMove E ((actual E.D).tube (.inr 0) (zeroDisk,longitude E.D v))=_ at he
  rw [planeMove_core,actual_core] at he
  change flatSphere (chartA (LinkReferenceTubes.core idx 0 (longitude E.D v)))=flatSphere (30,200-0,hValue E.D.ρ 0 v.val 0) at he
  have he' := PolygonSphereCharacter.embed_injective blueRounded he
  simpa only [sub_zero] using he'

theorem lower_chart_cut (v : Time) : chartA (LinkReferenceTubes.core idx 1 (BlueDetourArc.lowerLongitude v))=
    (30,2200/23,BlueSourceBand.height v) := by
  unfold BlueDetourArc.lowerLongitude LinkReferenceTubes.core
  rw [Homeomorph.symm_apply_apply]
  change chartA (linkMap panelA (sampleLink panelA edgeA1 (BlueSourceBand.lowerTime v)))=_
  exact A1_straight _ (BlueSourceBand.height_bounds v).1.le (BlueSourceBand.height_bounds v).2.le

#print axioms upper_passage
#print axioms normalize_vertical
#print axioms normalize_trace
#print axioms normalize_upperCut
#print axioms normalize_lowerCut
#print axioms upper_chart_cut
#print axioms lower_chart_cut
end KnotGeometry.BlueStandardBandCore
