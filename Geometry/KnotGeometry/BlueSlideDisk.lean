import KnotGeometry.BlueSlideCore

/-! The meridian disk of the blue component after the actual framed
band sum. A sufficiently small common source radius ensures that the
restored lower core misses the entire disk, not just its marked slab.
The upper core has its original single transverse passage, and the red
core misses the disk. Tube restriction and meridian-pair comparison
are subsequent obligations. -/
noncomputable section
namespace KnotGeometry.BlueSlideDisk
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open GraphDisks PanelDisks Figure2Realizations StraightenedRegions CollarStraightening
open BlueActualDetour BlueRadialAdmissible BlueTwoStageMotion BlueSlideExterior BlueSlideCore
open BlueRoundCoordinates BlueReferenceSystem BluePreferredSystem BlueEnlargedUpper
open BlueFilledCollar TwoStageDetour
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

local instance : CompactSpace (DiskDomain gridA) := by
  apply isCompact_iff_compactSpace.mp
  have he : {p : R2 | (gridA.xmin:ℝ)≤p.1 ∧ p.1≤(gridA.xmax:ℝ) ∧
      (gridA.ymin:ℝ)≤p.2 ∧ p.2≤(gridA.ymax:ℝ)} =
      Icc (gridA.xmin:ℝ) (gridA.xmax:ℝ) ×ˢ Icc (gridA.ymin:ℝ) (gridA.ymax:ℝ) := by
    ext p
    simp only [mem_setOf_eq,mem_prod,mem_Icc]
    tauto
  change IsCompact ({p : R2 | (gridA.xmin:ℝ)≤p.1 ∧ p.1≤(gridA.xmax:ℝ) ∧
      (gridA.ymin:ℝ)≤p.2 ∧ p.2≤(gridA.ymax:ℝ)})
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

def physicalDisk : Set R3 := range (graph gridA)
def blueDisk : Set Sphere3 := blueSphere '' physicalDisk

theorem physicalDisk_compact : IsCompact physicalDisk := by
  apply isCompact_range
  exact continuous_subtype_val.comp (graphHomeo gridA).continuous

theorem blueDisk_compact : IsCompact blueDisk := physicalDisk_compact.image blueSphere_continuous

theorem in_blueDisk (p : R3) : blueSphere p∈blueDisk ↔ onDisk gridA p := by
  constructor
  · rintro ⟨q,hq,h⟩
    rw [blueSphere_injective h] at hq
    exact (graph_range gridA p).mp hq
  · intro h
    exact ⟨p,(graph_range gridA p).mpr h,rfl⟩

theorem upper_sample_disk (j : Edge (BlueReferenceSystem.P 0).n) (t : Time)
    (h : onDisk gridA (polygonMap (BlueReferenceSystem.P 0) (sample j t))) :
    j=BlueParallelBand.edge ∧ t.val=1/2 := by
  have hh := (panelA_intersections ⟨idx 0,j⟩ (idx_not_blue 0) t).mp h
  change ∃ r∈expectedA 0 j.val,t.val=(r:ℝ) at hh
  by_cases hj : j.val=44
  · have he : j=BlueParallelBand.edge := Fin.ext hj
    subst j
    norm_num [expectedA,BlueParallelBand.edge] at hh
    exact ⟨rfl,hh⟩
  · simp [expectedA,hj] at hh

theorem lower_sample_disk (j : Edge (BlueReferenceSystem.P 1).n) (t : Time)
    (h : onDisk gridA (polygonMap (BlueReferenceSystem.P 1) (sample j t))) :
    j=BlueBandAvoidance.lowerEdge ∧ t.val=10/23 := by
  have hh := (panelA_intersections ⟨idx 1,j⟩ (idx_not_blue 1) t).mp h
  change ∃ r∈expectedA 1 j.val,t.val=(r:ℝ) at hh
  by_cases hj : j.val=69
  · have he : j=BlueBandAvoidance.lowerEdge := Fin.ext hj
    subst j
    norm_num [expectedA,BlueBandAvoidance.lowerEdge] at hh
    exact ⟨rfl,hh⟩
  · simp [expectedA,hj] at hh

theorem red_sample_avoid (j : Edge (BlueReferenceSystem.P 2).n) (t : Time) :
    ¬onDisk gridA (polygonMap (BlueReferenceSystem.P 2) (sample j t)) := by
  intro h
  have hh := (panelA_intersections ⟨idx 2,j⟩ (idx_not_blue 2) t).mp h
  change ∃ r∈expectedA 3 j.val,t.val=(r:ℝ) at hh
  simp [expectedA] at hh

theorem upper_nonmarked_disk_bound (j : Edge (BlueReferenceSystem.P 0).n)
    (hj : j≠BlueParallelBand.edge) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ z t,
      ¬onDisk gridA (MiterTube.spatial (frames 0) (2*ρ) z (sample j t)) := by
  let F := doubleEval (frames 0) j
  have hf : Continuous F := doubleEval_continuous _ _
  let B := F ⁻¹' physicalDisk
  have hB : IsClosed B := physicalDisk_compact.isClosed.preimage hf
  have h0 (p : Disk × Time) : (0,p)∉B := by
    intro h
    change MiterTube.spatial (frames 0) (2*0) p.1 (sample j p.2)∈physicalDisk at h
    rw [mul_zero,MiterTube.spatial_zero] at h
    exact hj (upper_sample_disk j p.2 ((graph_range _ _).mp h)).1
  obtain ⟨e,he,h⟩ := MiterTube.small_parameter B hB h0
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr z t hz
  have ha : |ρ|<e := by rw [abs_of_pos hp]; linarith
  exact h ρ ha (z,t) ((graph_range _ _).mpr hz)

theorem disk_bound : ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
    ∀ j : Edge (BlueReferenceSystem.P 0).n,j≠BlueParallelBand.edge → ∀ z t,
      ¬onDisk gridA (MiterTube.spatial (frames 0) (2*ρ) z (sample j t)) := by
  classical
  have h (j : Edge (BlueReferenceSystem.P 0).n) :
      ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → j≠BlueParallelBand.edge → ∀ z t,
        ¬onDisk gridA (MiterTube.spatial (frames 0) (2*ρ) z (sample j t)) := by
    by_cases hj : j=BlueParallelBand.edge
    · exact ⟨1,by norm_num,fun _ _ _ hn => (hn hj).elim⟩
    · obtain ⟨e,he,h⟩ := upper_nonmarked_disk_bound j hj
      exact ⟨e,he,fun ρ hp hr _ => h ρ hp hr⟩
  choose e he hh using h
  obtain ⟨d,hd,h⟩ := LinkReferenceTubes.finite_radius e he
  exact ⟨d,hd,fun ρ hp hr j hj => hh j ρ hp (hr.trans (h j)) hj⟩

theorem admissible_at (δ : ℝ) (hδ : 0<δ) : ∃ E : Admissible,E.D.ρ≤δ := by
  obtain ⟨R,hR,hOld,hNew⟩ := cap_choice
  obtain ⟨e,he,he',h⟩ := all_bounds
  obtain ⟨b,hb,hbnd⟩ := radial_cap_bound R hNew
  let d := min δ (min e b)
  obtain ⟨A,hA,hsmall⟩ := enlarged_at R hR hOld d (lt_min hδ (lt_min he hb))
  have heA : A.D.ρ≤e := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbA : A.D.ρ≤b := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hu,hv,hr⟩ := h A.D.ρ A.D.positive heA
  have hc (p : BlueActualDetour.Rect) : ‖(blueSphere (BlueRadialBand.band A.D.ρ p)).val.1‖<A.D.R.r := by
    rw [hA]
    exact hbnd A.D.ρ A.D.positive hbA p
  exact ⟨⟨A,heA.trans he',hc,hu,hv,hr⟩,hsmall.trans (min_le_left _ _)⟩

theorem band_height_bound (ρ q : ℝ) (v : Time) (hq : BlueParallelBand.rad ρ≤q) :
    BlueSourceBand.height v≤BlueSeamAffine.hValue ρ q v.val 0 ∧
    BlueSeamAffine.hValue ρ q v.val 0≤BlueSourceBand.height v+1/60 := by
  rw [BlueRadialBand.planar_h]
  by_cases h : 2≤q
  · rw [BlueSeamAffine.weight_lower _ h]
    simp [mix]
  have ht := BlueParallelBand.timeValue_bounds ρ v
  have hq2 : q-BlueParallelBand.rad ρ≤2 := by linarith [(BlueParallelBand.rad_bounds ρ).1]
  have hp : 0≤(q-BlueParallelBand.rad ρ)*(1-BlueParallelBand.timeValue ρ v) :=
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr ht.2.le)
  have hp' : (q-BlueParallelBand.rad ρ)*(1-BlueParallelBand.timeValue ρ v)≤2 := calc
    _ ≤ 2*(1-BlueParallelBand.timeValue ρ v) := mul_le_mul_of_nonneg_right hq2 (sub_nonneg.mpr ht.2.le)
    _ ≤ 2 := by linarith [ht.1]
  rw [BlueRadialBand.base_height,BlueSeamAffine.time_marked]
  obtain ⟨hw,hw'⟩ := BlueSeamAffine.weight_bounds q
  exact ⟨mix_ge le_rfl (by linarith) hw hw',mix_le (by linarith) (by linarith) hw hw'⟩

theorem chart_diff (p : R3) : (chartA p).2.2=gridA.diffR p := by
  change (straightA (flatten gridA p)).2.2=gridA.diffR p
  rw [A_height]
  rfl

theorem leg_avoid (ρ : ℝ) (p : BlueActualDetour.Rect)
    (hv : p.2=zeroTime ∨ p.2=oneTime) :
    ¬onDisk gridA (BlueRadialBand.band ρ p) := by
  intro h
  have he := chart_diff (BlueRadialBand.band ρ p)
  rw [BlueRadialBand.flat_value,BlueRadialBand.flat_z,h.2] at he
  have hb := band_height_bound ρ (BlueRadialBand.qAt ρ p.1) p.2 (BlueRadialBand.q_bounds ρ p.1).1
  rw [he] at hb
  rcases hv with hv|hv
  · rw [hv] at hb
    norm_num [BlueSourceBand.height,zeroTime] at hb
  · rw [hv] at hb
    norm_num [BlueSourceBand.height,oneTime] at hb

variable (E : Admissible)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)

theorem big_edge_fixed (z : Disk) (t : Time) :
    (bigUpper E.A).tube () (z,BlueParallelBand.longitude t)=
      blueSphere (MiterTube.spatial (frames 0) (2*E.D.ρ) z (sample BlueParallelBand.edge t)) := by
  change (normalized (system E.D.R E.A.big E.A.cap_big) E.D.n).tube (.inr 0) _=_
  rw [BlueParallelBand.longitude_value,normalized_fixed _ _ _ _
    (BlueParallelBand.longitudeArc_bounds t).1 (Or.inl (BlueParallelBand.longitudeArc_bounds t).2)]
  rw [← BlueParallelBand.longitude_value]
  change blueSphere (E.A.big.tube 0 (z,BlueParallelBand.longitude t))=_
  rw [E.A.reference_big]
  unfold MiterTube.tube BlueParallelBand.longitude
  rw [Homeomorph.symm_apply_apply]

/-- The unique disk intersection of the marked-edge parallel lies
strictly within the deleted longitude interval, for the radius 3ρ/2. -/
theorem parallel_root (t : Time)
    (h : onDisk gridA (20+20*t.val,200-3*E.D.ρ/2,-1+2*t.val)) :
    ∃ v : Time, (0<v.val ∧ v.val<1) ∧ BlueParallelBand.topTime E.D.ρ v=t := by
  let ρ := E.D.ρ
  have hρ : 0<ρ := E.D.positive
  have hsmall : ρ≤1/4 := E.small
  have hr : 0≤3*ρ/2 ∧ 3*ρ/2≤1 := ⟨by linarith,by linarith⟩
  have he := h.2
  change -1+2*t.val-heightR gridA.terms (20+20*t.val,200-3*ρ/2)=0 at he
  rw [BlueParallelBand.graph_value _ _ t.property hr] at he
  let a := (4-ρ/120)*t.val-2+ρ/120
  have ha : a=-(ρ/2)*(1-t.val)/120 := by dsimp [a]; linear_combination he
  have hb : 0≤ρ/2*(1-t.val) := mul_nonneg (by positivity) (sub_nonneg.mpr t.property.2)
  have hb' : ρ/2*(1-t.val)≤1/8 := calc
    _ ≤ ρ/2*1 := mul_le_mul_of_nonneg_left (by linarith [t.property.1]) (by positivity)
    _ ≤ _ := by linarith
  have hv : 0<10*a+1/2 ∧ 10*a+1/2<1 := by
    constructor <;> nlinarith [ha,hb,hb']
  let v : Time := ⟨10*a+1/2,hv.1.le,hv.2.le⟩
  refine ⟨v,hv,?_⟩
  apply Subtype.ext
  change BlueParallelBand.timeValue ρ v=t.val
  unfold BlueParallelBand.timeValue BlueSourceBand.height
  rw [BlueParallelBand.rad_eq ρ ⟨hρ.le,by linarith⟩]
  change (((10*a+1/2)-1/2)/10+2-ρ/120)/(4-ρ/120)=t.val
  apply (div_eq_iff (by linarith : 4-ρ/120≠0)).mpr
  dsimp [a]
  ring

theorem collar_disk_avoid (H : ∀ j : Edge (BlueReferenceSystem.P 0).n,j≠BlueParallelBand.edge → ∀ z t,
      ¬onDisk gridA (MiterTube.spatial (frames 0) (2*E.D.ρ) z (sample j t)))
    (p : ↥AmbientDetour.otherEdges) : (collarExterior E p).val∉blueDisk := by
  intro h
  rw [collarExterior_value] at h
  let z := radialDisk scale BlueRadialCollarChart.scale_pos.le BlueRadialCollarChart.scale_lt.le
  let w := BlueSlideCore.phase E p
  let t' := adjust (E.D.n (.inr 0)) (z,w)
  have hw : t'.2=w := rfl
  obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo (BlueReferenceSystem.P 0).n).symm w)
  by_cases hj : j=BlueParallelBand.edge
  · subst j
    have hl : w=BlueParallelBand.longitude t := by
      rw [← (domainHomeo (BlueReferenceSystem.P 0).n).apply_symm_apply w,ht]
      rfl
    change (bigUpper E.A).tube () (z,w)∈blueDisk at h
    rw [hl,big_edge_fixed E,show frames 0=BlueParallelBand.frames from rfl,BlueParallelBand.section_coords] at h
    have hz : z.val=scale • (-1:ℂ) := rfl
    rw [hz] at h
    have hh := (in_blueDisk _).mp h
    have he : (20+20*t.val,200+2*E.D.ρ*(scale • (-1:ℂ)).re,
        -1+2*t.val+2*E.D.ρ*(scale • (-1:ℂ)).im) =
        ((20+20*t.val,200-3*E.D.ρ/2,-1+2*t.val):R3) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> simp [Complex.smul_re,Complex.smul_im,scale,BlueRadialCollarChart.scale] <;> ring
    rw [he] at hh
    obtain ⟨v,hv,hv'⟩ := parallel_root E t hh
    exact phase_not_interior E p v hv (hl.trans (congrArg BlueParallelBand.longitude hv').symm)
  · have he : (bigUpper E.A).tube () (z,w)=blueSphere (MiterTube.spatial (frames 0) (2*E.D.ρ) t'.1 (sample j t)) := by
      change blueSphere (E.A.big.tube 0 t')=_
      rw [E.A.reference_big]
      unfold MiterTube.tube
      rw [hw,ht]
    change (bigUpper E.A).tube () (z,w)∈blueDisk at h
    rw [he] at h
    exact H j hj _ _ ((in_blueDisk _).mp h)

def middleTime : Time := ⟨1/2,by norm_num⟩

theorem lower_remainder_avoid (w : Circle)
    (h : retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)∈remainder E) :
    (actual E.D).tube (.inr 1) (zeroDisk,w)∉blueDisk := by
  intro hd
  rw [lower_core_value] at hd
  have hh := (in_blueDisk _).mp hd
  obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo (BlueReferenceSystem.P 1).n).symm w)
  rw [ht] at hh
  obtain ⟨hj,hv⟩ := lower_sample_disk j t hh
  subst j
  have he : t=BlueSourceBand.lowerTime middleTime := by
    apply Subtype.ext
    rw [hv]
    norm_num [BlueSourceBand.lowerTime,SourcePassages.paramA1,BlueSourceBand.height,middleTime]
  have hw : w=BlueDetourArc.lowerLongitude middleTime := by
    unfold BlueDetourArc.lowerLongitude
    rw [← he,← ht,Homeomorph.apply_symm_apply]
  apply h.2
  exact ⟨middleTime,(first_right E middleTime).trans (congrArg
    (fun v => retainedClass E.D (.inr 1) (by decide) (zeroDisk,v)) hw.symm)⟩

theorem red_core_avoid (w : Circle) : (actual E.D).tube (.inr 2) (zeroDisk,w)∉blueDisk := by
  intro h
  unfold actual at h
  rw [normalized_core] at h
  change blueSphere (E.D.Q.tube 2 (zeroDisk,w))∈blueDisk at h
  rw [E.D.reference,MiterTube.tube_core] at h
  have hh := (in_blueDisk _).mp h
  obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo (BlueReferenceSystem.P 2).n).symm w)
  rw [ht] at hh
  exact red_sample_avoid j t hh

variable (R : Restriction E)

theorem restored_lower_avoid (H : ∀ j : Edge (BlueReferenceSystem.P 0).n,j≠BlueParallelBand.edge → ∀ z t,
      ¬onDisk gridA (MiterTube.spatial (frames 0) (2*E.D.ρ) z (sample j t)))
    (w : Circle) : restoredLower E R w∉blueDisk := by
  rcases restored_core_cases E R w with ⟨p,hp⟩|⟨p,hv,hp⟩|⟨v,hv,hp⟩
  · rw [hp]
    exact collar_disk_avoid E H p
  · rw [hp]
    change blueSphere (BlueRadialBand.band E.D.ρ (BlueRadialExteriorChart.parameter E p))∉blueDisk
    exact fun h => leg_avoid E.D.ρ _ hv ((in_blueDisk _).mp h)
  · rw [hp]
    exact lower_remainder_avoid E v hv

theorem restored_red_avoid (w : Circle) :
    (restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w)∉blueDisk := by
  rw [restored_red]
  exact red_core_avoid E w

theorem disk_clear_exists : ∃ (E : Admissible) (R : Restriction E),
    (∀ w,restoredLower E R w∉blueDisk) ∧
    (∀ w,(restoredSlide E R).tube (.inr (.inr ())) (zeroDisk,w)∉blueDisk) := by
  obtain ⟨e,he,h⟩ := disk_bound
  obtain ⟨E,hE⟩ := admissible_at e he
  obtain ⟨R⟩ := restriction_exists E
  exact ⟨E,R,restored_lower_avoid E R (h E.D.ρ E.D.positive hE),restored_red_avoid E R⟩

#print axioms physicalDisk_compact
#print axioms in_blueDisk
#print axioms upper_sample_disk
#print axioms lower_sample_disk
#print axioms red_sample_avoid
#print axioms upper_nonmarked_disk_bound
#print axioms disk_bound
#print axioms admissible_at
#print axioms band_height_bound
#print axioms leg_avoid
#print axioms big_edge_fixed
#print axioms parallel_root
#print axioms collar_disk_avoid
#print axioms lower_remainder_avoid
#print axioms red_core_avoid
#print axioms restored_lower_avoid
#print axioms restored_red_avoid
#print axioms disk_clear_exists
end KnotGeometry.BlueSlideDisk
