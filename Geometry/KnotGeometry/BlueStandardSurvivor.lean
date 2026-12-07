import KnotGeometry.BlueStandardBandCore

/-! Assemble a fixed geometric representative of the actual survivor,
independent of the positive source tube radius and all framing
normalization choices. This still requires comparison with the
independently checked polygonal splice. -/
noncomputable section
namespace KnotGeometry.BlueStandardSurvivor
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BlueRadialAdmissible BlueRecenteredCore BlueSlideCore
open BlueSlideExterior BlueRoundCoordinates BlueFullRadialLeg BlueBandSphereComparison
open BlueReferenceSystem BluePreferredSystem Figure2Realizations StraightenedRegions
open BlueSeamAffine BlueRadialBand BlueBandHeightNormalization SphereAmbientExtension
open BlueStandardBandCore
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

abbrev traceParam (i : Fin 3) (w : Circle) : R3 := chartA (LinkReferenceTubes.core idx i w)

theorem traceParam_injective (i : Fin 3) : Function.Injective (traceParam i) := by
  intro w v h
  apply (domainHomeo (P i).n).symm.injective
  exact LinkReferenceTubes.polygon_injective idx panelA_realized.good i (chartA.injective h)

variable (E : Admissible)

theorem upper_cut_image : traceParam 0 '' (upperParams E)ᶜ=rawUpperCut E.D.ρ := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ¬ (¬ ∃ v : Time, (0<v.val ∧ v.val<1) ∧ w=longitude E.D v) at hw
    obtain ⟨v,hv,rfl⟩ := Classical.not_not.mp hw
    exact ⟨v,hv,(upper_chart_cut E v).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨longitude E.D v,fun h => h ⟨v,hv,rfl⟩,upper_chart_cut E v⟩

theorem lower_cut_image : traceParam 1 '' lowerParamsᶜ=cut (2200/23) univ := by
  ext p
  constructor
  · rintro ⟨w,hw,rfl⟩
    change w∉(range BlueDetourArc.lowerLongitude)ᶜ at hw
    obtain ⟨v,rfl⟩ := Classical.not_not.mp hw
    exact ⟨v,mem_univ _,(lower_chart_cut v).symm⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨BlueDetourArc.lowerLongitude v,fun h => h ⟨v,rfl⟩,lower_chart_cut v⟩

theorem upper_chart : upperPart E=flatSphere '' (trace 0 \ rawUpperCut E.D.ρ) := by
  have h : (fun w : Circle => (upper E.D).tube () (zeroDisk,w))=flatSphere ∘ traceParam 0 := by
    funext w
    exact actual_core E 0 w
  unfold upperPart
  rw [h,← upper_cut_image E]
  have he : traceParam 0 '' upperParams E=trace 0 \ traceParam 0 '' (upperParams E)ᶜ := by
    rw [Set.image_compl_eq_range_diff_image (traceParam_injective 0)]
    change traceParam 0 '' upperParams E=range (traceParam 0) \ (range (traceParam 0) \ traceParam 0 '' upperParams E)
    exact (Set.diff_diff_cancel_left (image_subset_range _ _)).symm
  rw [← he]
  exact (Set.image_image flatSphere (traceParam 0) (upperParams E)).symm

theorem lower_chart : lowerPart E=flatSphere '' (trace 1 \ cut (2200/23) univ) := by
  have h : (fun w : Circle => (actual E.D).tube (.inr 1) (zeroDisk,w))=flatSphere ∘ traceParam 1 := by
    funext w
    exact actual_core E 1 w
  unfold lowerPart
  rw [h,← lower_cut_image]
  have he : traceParam 1 '' lowerParams=trace 1 \ traceParam 1 '' lowerParamsᶜ := by
    rw [Set.image_compl_eq_range_diff_image (traceParam_injective 1)]
    change traceParam 1 '' lowerParams=range (traceParam 1) \ (range (traceParam 1) \ traceParam 1 '' lowerParams)
    exact (Set.diff_diff_cancel_left (image_subset_range _ _)).symm
  rw [← he]
  exact (Set.image_image flatSphere (traceParam 1) lowerParams).symm

def standardLeg (v : Time) : Set R3 := (fun q : ℝ => (30,200-q,BlueSourceBand.height v)) '' Icc 0 finishQ

def standardBlack : Set R3 := (trace 0 \ cut 200 interiorTime) ∪
  (standardLeg zeroTime ∪ standardLeg oneTime) ∪ (trace 1 \ cut (2200/23) univ)

def normSphere : Sphere3 ≃ₜ Sphere3 := extend blueRounded blueRounded (normalize E.D.ρ)

theorem normSphere_value (p : R3) : normSphere E (flatSphere p)=flatSphere (normalize E.D.ρ p) := extend_finite _ _ _ p

theorem normSphere_image (s : Set R3) : normSphere E '' (flatSphere '' s)=flatSphere '' (normalize E.D.ρ '' s) := extend_range _ _ _ s

theorem norm_upper : normSphere E '' upperPart E=flatSphere '' (trace 0 \ cut 200 interiorTime) := by
  rw [upper_chart,normSphere_image,Set.image_diff (BlueBandHeightNormalization.normalize E.D.ρ).injective,normalize_trace,normalize_upperCut]

theorem norm_lower : normSphere E '' lowerPart E=flatSphere '' (trace 1 \ cut (2200/23) univ) := by
  rw [lower_chart,normSphere_image,Set.image_diff (BlueBandHeightNormalization.normalize E.D.ρ).injective,normalize_trace,normalize_lowerCut]

theorem norm_leg (v : Time) : normSphere E '' (planarLeg E v '' Icc 0 finishQ)=flatSphere '' standardLeg v := by
  unfold standardLeg
  rw [Set.image_image,Set.image_image]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q,hq,?_⟩
    change flatSphere (30,200-q,BlueSourceBand.height v)=normSphere E (flatSphere (30,200-q,hValue E.D.ρ q v.val 0))
    rw [normSphere_value,normalize_band _ _ _ hq.1 hq.2]
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q,hq,?_⟩
    change normSphere E (flatSphere (30,200-q,hValue E.D.ρ q v.val 0))=flatSphere (30,200-q,BlueSourceBand.height v)
    rw [normSphere_value,normalize_band _ _ _ hq.1 hq.2]

def standardMotion : Sphere3 ≃ₜ Sphere3 := (ambient E).trans (normSphere E)

/-- The actual restored band-sum survivor is ambient homeomorphic to
one fixed explicitly cut and rejoined pair of original curves. -/
theorem standard_core (R : Restriction E) :
    standardMotion E '' range (restoredLower E R)=flatSphere '' standardBlack := by
  change (normSphere E ∘ ambient E) '' range (restoredLower E R)=_
  rw [show (normSphere E ∘ ambient E) '' range (restoredLower E R)=normSphere E '' (ambient E '' range (restoredLower E R)) from
    (Set.image_image (normSphere E) (ambient E) (range (restoredLower E R))).symm]
  rw [planar_core,Set.image_union,Set.image_union,Set.image_union,norm_upper,norm_lower,norm_leg,norm_leg]
  unfold standardBlack
  rw [Set.image_union,Set.image_union,Set.image_union]

theorem standard_red (R : Restriction E) (w : Circle) :
    standardMotion E ((restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w))=(actual E.D).tube (.inr 2) (zeroDisk,w) := by
  change normSphere E (ambient E ((restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w)))=_
  rw [red_core_fixed,actual_core]
  change normSphere E (flatSphere (traceParam 2 w))=flatSphere (traceParam 2 w)
  rw [normSphere_value,normalize_off_passage E.D.ρ _ (trace_retained 2 ⟨w,rfl⟩)]
  intro hp
  have he := trace_distinct 2 0 (traceParam 2 w) ⟨w,rfl⟩ (upper_passage hp)
  exact (by decide : (2:Fin 3)≠0) he

#print axioms upper_cut_image
#print axioms lower_cut_image
#print axioms upper_chart
#print axioms lower_chart
#print axioms norm_upper
#print axioms norm_lower
#print axioms norm_leg
#print axioms standard_core
#print axioms standard_red
end KnotGeometry.BlueStandardSurvivor
