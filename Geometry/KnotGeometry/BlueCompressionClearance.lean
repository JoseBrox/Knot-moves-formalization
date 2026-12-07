import KnotGeometry.BlueDiskNeighborhood

/-! Isolate a genuine neighborhood of the blue disk in the restored
band-sum source, retaining the entire lower and red framed tubes and
all upper-core points outside the marked transverse interval. -/
noncomputable section
namespace KnotGeometry.BlueCompressionClearance
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open GraphDisks PanelDisks Figure2Realizations
open BlueActualDetour BlueRadialAdmissible BlueSlideExterior BlueSlideDisk BlueDiskNeighborhood
open BlueRoundCoordinates StereographicExterior SourcePassages StraightenedRegions CollarStraightening
open scoped Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

abbrev P := BlueReferenceSystem.P 0

def badTimes (j : Edge P.n) : Set Time :=
  {t | j≠BlueParallelBand.edge ∨ t.val≤19/40 ∨ 21/40≤t.val}

theorem badTimes_closed (j : Edge P.n) : IsClosed (badTimes j) := by
  by_cases h : j=BlueParallelBand.edge
  · have he : badTimes j={t : Time | t.val≤19/40}∪{t : Time | 21/40≤t.val} := by ext t; simp [badTimes,h]
    rw [he]
    exact (isClosed_le continuous_subtype_val continuous_const).union (isClosed_le continuous_const continuous_subtype_val)
  · have he : badTimes j=univ := by ext t; simp [badTimes,h]
    rw [he]; exact isClosed_univ

def upperBad : Set Sphere3 := ⋃ j : Edge P.n, (fun t => blueSphere (polygonMap P (sample j t))) '' badTimes j

theorem upperBad_compact : IsCompact upperBad := by
  apply isCompact_iUnion
  intro j
  exact ((badTimes_closed j).isCompact).image (blueSphere_continuous.comp (continuous_segment (P.at j) (P.at (next j))))

theorem upperBad_avoids (x : Sphere3) (hx : x∈upperBad) : x∉blueDisk := by
  obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
  intro h
  obtain ⟨hj,he⟩ := upper_sample_disk j t ((in_blueDisk _).mp h)
  subst j
  rcases ht with h|h|h
  · exact h rfl
  · linarith
  · linarith

theorem upper_good (E : Admissible) (R : Restriction E) (C : ClearSystem E R) (w : Circle)
    (h : C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)∉upperBad) :
    ∃ s : ℝ,C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)=sphereEmbed (blueDiskPoint 0,s) := by
  rw [C.upper_exact,upper_core_value] at h ⊢
  obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo P.n).symm w)
  rw [ht] at h ⊢
  have hn : t∉badTimes j := fun hb => h (mem_iUnion.mpr ⟨j,t,hb,rfl⟩)
  have hj : j=BlueParallelBand.edge := by by_contra hb; exact hn (Or.inl hb)
  have h₀ : 19/40<t.val := lt_of_not_ge (fun hh => hn (Or.inr (Or.inl hh)))
  have h₁ : t.val<21/40 := lt_of_not_ge (fun hh => hn (Or.inr (Or.inr hh)))
  subst j
  let s := 4*(t.val-1/2)
  have hs : -(1/10:ℝ)≤s := by dsimp [s]; linarith
  have hs' : s≤1/10 := by dsimp [s]; linarith
  have hparam : paramA0 s=t.val := by unfold paramA0 s; ring
  have hc : chartA (polygonMap P (sample BlueParallelBand.edge t))=(30,200,s) := by
    change straightA (flatten gridA (atR (start panelA edgeA0) (finish panelA edgeA0) t.val))=_
    rw [← hparam]
    exact A0_straight s hs hs'
  refine ⟨10*s,?_⟩
  unfold blueSphere blueChart
  change sphereEmbed (blueRounded (chartA (polygonMap P (sample BlueParallelBand.edge t))))=_
  rw [hc]
  rfl

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

def protectedSet : Set Sphere3 :=
  (range (C.L.tube lowerIndex)∪range (C.L.tube BlueDiskNeighborhood.redIndex))∪upperBad

theorem protected_compact : IsCompact (protectedSet C) :=
  ((isCompact_range (C.L.continuous_tube lowerIndex)).union
    (isCompact_range (C.L.continuous_tube BlueDiskNeighborhood.redIndex))).union upperBad_compact

theorem protected_avoids (x : Sphere3) (hx : x∈protectedSet C) : x∉blueDisk := by
  rcases hx with (⟨t,rfl⟩|⟨t,rfl⟩)|h
  · exact C.lower_clear t
  · exact C.red_clear t
  · exact upperBad_avoids x h

theorem disk_image (z : Disk) : sphereEmbed (z.val,0)∈blueDisk := by
  let p := blueChart.symm (z.val,0)
  have hp : onDisk gridA p := by
    apply (blue_actual_disk p).mp
    rw [show blueChart p=(z.val,0) from blueChart.apply_symm_apply _]
    exact ⟨diskNorm z,rfl⟩
  have he : blueSphere p=sphereEmbed (z.val,0) := congrArg sphereEmbed (blueChart.apply_symm_apply _)
  rw [← he]
  exact (in_blueDisk p).mpr hp

theorem open_support : IsOpen (protectedSet C)ᶜ := (protected_compact C).isClosed.isOpen_compl

theorem disk_support (z : Disk) : sphereEmbed (z.val,0)∈(protectedSet C)ᶜ := by
  intro h
  exact protected_avoids C _ h (disk_image z)

#print axioms upperBad_compact
#print axioms upperBad_avoids
#print axioms upper_good
#print axioms protected_compact
#print axioms protected_avoids
#print axioms disk_image
#print axioms open_support
#print axioms disk_support
end KnotGeometry.BlueCompressionClearance
