import KnotGeometry.BlueCompressionClearance
import KnotGeometry.MeridianCompressionAmbient

/-! Relative compression of the actual blue meridian disk toward its
unique upper puncture, preserving the full retained tubes and the
upper core pointwise. This does not yet compare the surgery framings. -/
noncomputable section
namespace KnotGeometry.BlueDiskCompression
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueRoundCoordinates BlueSlideDisk BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood
open GraphDisks PanelDisks
open BlueCompressionClearance MeridianCompressionAmbient DiskPointTransport
open scoped Topology
set_option maxHeartbeats 1000000

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

theorem relative_compression {V : Set Sphere3} (hV : IsOpen V)
    (hp : sphereEmbed (blueDiskPoint 0,0)∈V) :
    ∃ H : Sphere3 ≃ₜ Sphere3,
      (∀ t, H (C.L.tube lowerIndex t)=C.L.tube lowerIndex t) ∧
      (∀ t, H (C.L.tube BlueDiskNeighborhood.redIndex t)=C.L.tube BlueDiskNeighborhood.redIndex t) ∧
      (∀ w, H (C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w))=C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)) ∧
      H '' blueDisk ⊆ V := by
  obtain ⟨F,hF,_,hF0⟩ := point_avoid ∅ finite_empty (blueDiskPoint 0) 0 (blue_diskPoint_inner 0) (by simp) (by simp) (by simp)
  have hf : F.symm 0=blueDiskPoint 0 := (F.symm_apply_eq).mpr hF0.symm
  obtain ⟨e,he,hfit⟩ := chart_fits F hF (open_support C) (disk_support C)
  have hcont : Continuous (fun z : ℂ => sphereEmbed (F.symm z,0)) := sphereEmbed_continuous.comp (F.symm.continuous.prodMk continuous_const)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (hV.preimage hcont) 0 (by simpa only [mem_preimage,hf] using hp)
  let a := min (d/2) 1
  have ha : 0<a := lt_min (by positivity) zero_lt_one
  have ha' : a≤1 := min_le_right _ _
  let H := compress F e he a ha ha'
  have hfixed (x : Sphere3) (hx : x∈protectedSet C) : H x=x := compress_fixed F e he a ha ha' (U := (protectedSet C)ᶜ) hfit x (by simpa using hx)
  refine ⟨H,fun t => hfixed _ (Or.inl (Or.inl (mem_range_self t))),fun t => hfixed _ (Or.inl (Or.inr (mem_range_self t))),?_,?_⟩
  · intro w
    by_cases hw : C.L.tube BlueDiskNeighborhood.upperIndex (zeroDisk,w)∈upperBad
    · exact hfixed _ (Or.inr hw)
    · obtain ⟨s,hs⟩ := upper_good E R C w hw
      rw [hs,← hf]
      exact compress_axis F e he a ha ha' s
  · intro y hy
    obtain ⟨x,hx,heq⟩ := hy
    obtain ⟨p,hp',heq'⟩ := hx
    rw [← heq,← heq']
    have hr := (blue_actual_disk p).mpr ((graph_range gridA p).mp hp')
    have hnorm : ‖(blueChart p).1‖≤1 := hr.1
    have hz : (blueChart p).2=0 := hr.2
    let z := diskOf (F (blueChart p).1) (disk_preserved hF (diskOf _ hnorm))
    have hx : blueSphere p=sphereEmbed (F.symm z.val,0) := by
      change sphereEmbed (blueChart p)=sphereEmbed (F.symm (F (blueChart p).1),0)
      rw [F.symm_apply_apply,← hz]
    rw [hx,show H=compress F e he a ha ha' from rfl,compress_disk]
    apply hball
    change dist (a • z.val) 0<d
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (diskNorm z)).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))

#print axioms relative_compression
end KnotGeometry.BlueDiskCompression
