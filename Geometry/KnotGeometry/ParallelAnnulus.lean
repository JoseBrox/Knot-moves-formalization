import KnotGeometry.CoreTubeFilling
import KnotGeometry.DiskPointTransport

/-! The strict annulus hypothesis in the core/meridian cancellation
is realizable for every core radius. Choose a boundary-fixed disk
homeomorphism moving a point of the annulus to zero, and use
continuity of its inverse to put an entire small parallel tube in
the annulus. This is a geometric existence statement, not a
finite sample of parallel core points. -/
noncomputable section
namespace KnotGeometry.ParallelAnnulus
open Set Metric Filter
open scoped Topology
open CoreTubeFilling DiskPointTransport FramingCoordinates

theorem parallel_core (s : ℝ) (hs : 0<s) (hs' : s<1)
    (H : Disk ≃ₜ Disk) (w : Circle) :
    (parallelTube s hs hs' H).tube () (zeroDisk,w)=(H.symm zeroDisk,w) := by
  change (H.symm (scaledDisk s hs hs' zeroDisk),w)=(H.symm zeroDisk,w)
  have he : scaledDisk s hs hs' zeroDisk=zeroDisk := by
    apply Subtype.ext
    change s • (0:ℂ)=0
    simp
  rw [he]

theorem annulus_exists (r : ℝ) (hr : 0<r) (hr' : r<1) :
    ∃ (s : ℝ) (hs : 0<s) (hs' : s<1) (H : Disk ≃ₜ Disk),
      (∀ w : Circle,H (asDisk w)=asDisk w) ∧
      (∀ x : Torus,r<‖((parallelTube s hs hs' H).tube () x).1.val‖) ∧
      (∀ x : Torus,‖((parallelTube s hs hs' H).tube () x).1.val‖<1) := by
  let a : ℝ := (r+1)/2
  have ha : 0<a := by dsimp [a]; linarith
  have har : r<a := by dsimp [a]; linarith
  have ha' : a<1 := by dsimp [a]; linarith
  have hn : ‖(a:ℂ)‖=a := by rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
  obtain ⟨F,hF,_,he⟩ := point_avoid (∅ : Set ℂ) Set.finite_empty (a:ℂ) 0
    (by rw [hn]; exact ha') (by norm_num) (by simp) (by simp)
  have hi : F.symm 0=(a:ℂ) := by rw [← he,F.symm_apply_apply]
  have hc : Continuous (fun z : ℂ => ‖F.symm z‖) := F.symm.continuous.norm
  let U : Set ℂ := {z | r<‖F.symm z‖ ∧ ‖F.symm z‖<1}
  have hU : IsOpen U := (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have h0 : (0:ℂ)∈U := by
    change r<‖F.symm 0‖ ∧ ‖F.symm 0‖<1
    rw [hi,hn]
    exact ⟨har,ha'⟩
  obtain ⟨e,hepos,heU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let s : ℝ := min (e/2) (1/2)
  have hs : 0<s := lt_min (by linarith) (by norm_num)
  have hs' : s<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hse : s<e := (min_le_left _ _).trans_lt (by linarith)
  let H := restrictDisk F hF
  have hP (x : Torus) : (scaledDisk s hs hs' x.1).val∈U := by
    apply heU
    rw [Metric.mem_ball,dist_zero_right,scaledDisk_norm]
    exact (mul_le_of_le_one_right hs.le (diskNorm x.1)).trans_lt hse
  refine ⟨s,hs,hs',H,restrictDisk_boundary F hF,?_,?_⟩
  · intro x
    change r<‖F.symm (scaledDisk s hs hs' x.1).val‖
    exact (hP x).1
  · intro x
    change ‖F.symm (scaledDisk s hs hs' x.1).val‖<1
    exact (hP x).2

#print axioms parallel_core
#print axioms annulus_exists
end KnotGeometry.ParallelAnnulus
