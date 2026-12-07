import KnotGeometry.BlueDiskCompression
import KnotGeometry.ProtectedCompressionAmbient

/-! Compress the source blue disk into an arbitrarily small neighborhood
while fixing an open neighborhood of the entire upper core and of both
retained framed tubes. The open fixed set permits honest radial
restriction of the upper tube before transport. -/
noncomputable section
namespace KnotGeometry.BlueProtectedCompression
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle PolygonRealization
open BlueRoundCoordinates BlueSlideDisk BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood
open GraphDisks PanelDisks Figure2Realizations
open BlueCompressionClearance DiskPointTransport
open MeridianCompressionCylinder MeridianCompressionAmbient ProtectedCompressionAmbient
open SourcePassages StraightenedRegions CollarStraightening
open scoped Topology
set_option maxHeartbeats 1500000

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

theorem disk_rep (x : Sphere3) (hx : x∈blueDisk) : ∃ z : Disk,x=sphereEmbed (z.val,0) := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hr := (blue_actual_disk p).mpr ((graph_range gridA p).mp hp)
  refine ⟨diskOf (blueChart p).1 hr.1,?_⟩
  unfold blueSphere
  congr 1
  exact Prod.ext rfl hr.2

theorem puncture_value :
    C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,BlueParallelBand.longitude middleTime)=
      sphereEmbed (blueDiskPoint 0,0) := by
  rw [C.upper_exact,upper_core_value]
  unfold BlueParallelBand.longitude
  rw [Homeomorph.symm_apply_apply]
  have he : chartA (polygonMap (BlueReferenceSystem.P 0) (sample BlueParallelBand.edge middleTime))=(30,200,0) := by
    change straightA (flatten gridA (atR (start panelA edgeA0) (finish panelA edgeA0) middleTime.val))=_
    rw [show middleTime.val=paramA0 0 by norm_num [middleTime,paramA0]]
    exact A0_straight 0 (by norm_num) (by norm_num)
  unfold blueSphere blueChart
  change sphereEmbed (blueRounded (chartA (polygonMap (BlueReferenceSystem.P 0) (sample BlueParallelBand.edge middleTime))))=_
  rw [he]
  congr 1
  apply Prod.ext
  · rfl
  · rw [blueRounded_height]
    norm_num

theorem blue_core_disk (w : Circle) : C.L.tube BlueDiskNeighborhood.blueIndex (zeroDisk,w)∈blueDisk := by
  rw [C.blue_exact]
  change (BlueActualDetour.actual E.D).tube (.inl ()) (zeroDisk,w)∈blueDisk
  unfold BlueActualDetour.actual
  rw [BluePreferredSystem.normalized_core]
  change (SphericalRedTube.productTube E.D.R).tube () (zeroDisk,w)∈blueDisk
  have he := blueTube_core E.D.R w
  have h : (SphericalRedTube.productTube E.D.R).tube () (zeroDisk,w)∈{p : Sphere3 | p.val.2=0} := by
    change ((SphericalRedTube.productTube E.D.R).tube () (zeroDisk,w)).val.2=0
    rw [he]
  rw [← coordinate_core_image] at h
  obtain ⟨p,hp,hp'⟩ := h
  change ‖p.1‖=1 ∧ p.2=0 at hp
  rw [← hp']
  have hh : sphereEmbed p=sphereEmbed (p.1,0) := congrArg sphereEmbed (Prod.ext rfl hp.2)
  rw [hh]
  exact disk_image (diskOf _ hp.1.le)

/-- The entire moving set is contained in the specified chart annulus.
The complement of that compact set contains all retained tubes and the
upper core. -/
theorem annulus_avoids (F : ℂ ≃ₜ ℂ) (e : ℝ) (he : 0<e) (c : ℝ) (hc : 0<c)
    (hf : F.symm 0=blueDiskPoint 0) (hfit : ∀ p : K,placed F e p∈(protectedSet C)ᶜ) :
    (∀ t : Torus,C.L.tube lowerIndex t∉annulus F e c) ∧
    (∀ t : Torus,C.L.tube BlueDiskNeighborhood.redIndex t∉annulus F e c) ∧
    (∀ w : Circle,C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)∉annulus F e c) := by
  have havoid (x : Sphere3) (hx : x∈protectedSet C) : x∉annulus F e c := by
    rintro ⟨p,_,rfl⟩
    exact hfit p hx
  refine ⟨fun t => havoid _ (Or.inl (Or.inl (mem_range_self t))),
    fun t => havoid _ (Or.inl (Or.inr (mem_range_self t))),?_⟩
  intro w
  by_cases hw : C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)∈upperBad
  · exact havoid _ (Or.inr hw)
  · obtain ⟨s,hs⟩ := upper_good E R C w hw
    rw [hs,← hf]
    exact axis_off F e he c hc s

theorem relative_open_fixed {V : Set Sphere3} (hV : IsOpen V)
    (hp : sphereEmbed (blueDiskPoint 0,0)∈V) :
    ∃ (H : Sphere3 ≃ₜ Sphere3) (U : Set Sphere3), IsOpen U ∧
      (∀ t : Torus,C.L.tube lowerIndex t∈U) ∧
      (∀ t : Torus,C.L.tube BlueDiskNeighborhood.redIndex t∈U) ∧
      (∀ w : Circle,C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)∈U) ∧
      (∀ x∈U,H x=x) ∧ H '' blueDisk⊆V := by
  obtain ⟨F,hF,_,hF0⟩ := point_avoid ∅ finite_empty (blueDiskPoint 0) 0 (blue_diskPoint_inner 0) (by simp) (by simp) (by simp)
  have hf : F.symm 0=blueDiskPoint 0 := (F.symm_apply_eq).mpr hF0.symm
  obtain ⟨e,he,hfit⟩ := chart_fits F hF (open_support C) (disk_support C)
  have hcont : Continuous (fun z : ℂ => sphereEmbed (F.symm z,0)) := sphereEmbed_continuous.comp (F.symm.continuous.prodMk continuous_const)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (hV.preimage hcont) 0 (by simpa only [mem_preimage,hf] using hp)
  let a := min (d/4) (1/2)
  let c := min (baseRadius e/2) (d/(4*(1+e)))
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  have ha' : a≤1 := (min_le_right _ _).trans (by norm_num)
  have hc : 0<c := lt_min (by have := base_pos e he; positivity) (by positivity)
  have hc' : c<baseRadius e := (min_le_left _ _).trans_lt (by linarith [base_pos e he])
  let H := ProtectedCompressionAmbient.H F e he a c ha ha' hc hc'
  obtain ⟨hl,hr,hu⟩ := annulus_avoids C F e he c hc hf hfit
  refine ⟨H,(annulus F e c)ᶜ,(annulus_closed F e c).isOpen_compl,hl,hr,hu,?_,?_⟩
  · intro x hx
    exact H_fixed F e he a c ha ha' hc hc' x hx
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := disk_rep x hx
    let q := diskOf (F z.val) (disk_preserved hF z)
    have heq : F.symm q.val=z.val := F.symm_apply_apply _
    rw [← heq]
    obtain ⟨q',hq',h⟩ := H_disk_bound F e he a c ha ha' hc hc' q
    change H (sphereEmbed (F.symm q.val,0))=sphereEmbed (F.symm q',0) at h
    rw [h]
    apply hball
    change dist q' 0<d
    rw [dist_zero_right]
    have hpos : 0<1+e := by linarith
    have hb : (1+e)*c≤d/4 := by
      have hh := (le_div_iff₀ (show 0<4*(1+e) by positivity)).mp (min_le_right (baseRadius e/2) (d/(4*(1+e))))
      change c*(4*(1+e))≤d at hh
      linarith
    exact hq'.trans_lt (by linarith [min_le_left (d/4) (1/2)])

#print axioms disk_rep
#print axioms puncture_value
#print axioms blue_core_disk
#print axioms annulus_avoids
#print axioms relative_open_fixed
end KnotGeometry.BlueProtectedCompression
