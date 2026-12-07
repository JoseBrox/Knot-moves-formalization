import KnotGeometry.BlueSpliceRealization
import KnotGeometry.MarkedPolygonParameters

/-! Exact marked parameter and projected graph comparison between the
near-source A splice and independently transcribed B. The four finite
lists specify every crossing-to-crossing interval. This identifies the
actual compact planar graph images and their signed visits; extension
to the ambient plane remains a separate obligation. -/
noncomputable section
namespace KnotGeometry.BlueSpliceGraphMatching
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSpliceData BlueSpliceRealization MarkedPolygonParameters MarkedProjectionMatching
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def count (i : Fin 2) : ℕ := if i.val=0 then 75 else 21

def spliceBlackTimes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 17, 18, 19, 21, 22, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 37, 38, 39, 42, 43, 46, 47, 48, 49, 52, 53, 54, 55, 60, 61, 62, 63, 66, 68, 69, 70, 71, 74, 75, 76, 78, 79, 80, 82, 83, 84, 93, 94, 97, 99, 100, 101, 102, 103, 106, 107, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121, 124, 125, 126]

def spliceBlack : Marking (splice.get ⟨0,by decide⟩) 75 where
  t i := spliceBlackTimes.getD i 0
  first := by decide +kernel
  last := by decide +kernel
  strict := by decide +kernel
  complete := by decide +kernel

def spliceRedTimes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 30]

def spliceRed : Marking (splice.get ⟨1,by decide⟩) 21 where
  t i := spliceRedTimes.getD i 0
  first := by decide +kernel
  last := by decide +kernel
  strict := by decide +kernel
  complete := by decide +kernel

def panelBlackTimes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 48, 49, 52, 53, 56, 57, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 98, 99, 100, 101, 104, 105, 106]

def panelBlack : Marking (panelB.get ⟨0,by decide⟩) 75 where
  t i := panelBlackTimes.getD i 0
  first := by decide +kernel
  last := by decide +kernel
  strict := by decide +kernel
  complete := by decide +kernel

def panelRedTimes : List ℕ := [0, 1, 2, 5, 6, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 25, 26, 29, 30, 33, 34, 35, 38]

def panelRed : Marking (panelB.get ⟨1,by decide⟩) 21 where
  t i := panelRedTimes.getD i 0
  first := by decide +kernel
  last := by decide +kernel
  strict := by decide +kernel
  complete := by decide +kernel

def spliceMark (i : Component splice) : Marking (splice.get i) (count i) :=
  Fin.cases spliceBlack (fun j => Fin.cases spliceRed (fun k => Fin.elim0 k) j) i

def panelMark (i : Component panelB) : Marking (panelB.get i) (count i) :=
  Fin.cases panelBlack (fun j => Fin.cases panelRed (fun k => Fin.elim0 k) j) i

abbrev K := Σ i : Fin 2, Domain (count i)

def A : K ≃ₜ Parameter splice := param splice count spliceMark
def B : K ≃ₜ Parameter panelB := param panelB count panelMark

theorem label_match : ∀ (i : Fin 2) (j : Edge (count i)),label (spliceMark i) j=label (panelMark i) j := by decide +kernel

theorem positive_match : ∀ (i : Fin 2) (j : Edge (count i)),
    ((splice.get i).at (marked (spliceMark i) j)).positive=((panelB.get i).at (marked (panelMark i) j)).positive := by decide +kernel

theorem matching (x : K) (v : ℤ) : Visit splice (A x) v ↔ Visit panelB (B x) v := by
  rcases x with ⟨i,x⟩
  change Visit splice (param splice count spliceMark ⟨i,x⟩) v ↔ Visit panelB (param panelB count panelMark ⟨i,x⟩) v
  rw [visit_iff,visit_iff]
  simp only [label_match]

def graph : ↥(range (projected splice A)) ≃ₜ ↥(range (projected panelB B)) :=
  graphHomeo splice panelB splice_realized.good panelB_realized.good A B matching

theorem graph_value (x : K) : graph ⟨projected splice A x,mem_range_self x⟩=⟨projected panelB B x,mem_range_self x⟩ :=
  graphHomeo_value splice panelB splice_realized.good panelB_realized.good A B matching x

/-- The subspaces in the theorem are exactly the original projected
images, not new quotient objects or a chosen set of vertices. -/
theorem projected_range (L : Link) (F : K ≃ₜ Parameter L) : range (projected L F)=range (projection ∘ linkMap L) := by
  rw [projected,← Function.comp_assoc,range_comp,F.surjective.range_eq,image_univ]

#print axioms label_match
#print axioms positive_match
#print axioms matching
#print axioms graph
#print axioms graph_value
#print axioms projected_range
end KnotGeometry.BlueSpliceGraphMatching
