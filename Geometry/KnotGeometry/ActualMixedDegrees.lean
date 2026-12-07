import KnotGeometry.MixedMeridianDegree

/-! The exact local transverse geometry of all twelve actual mixed
punctures, and their global cancellation in the two annular degrees. -/
noncomputable section
namespace KnotGeometry.ActualMixedDegrees
open Set PolygonCycle PolygonRealization BoundaryDegree GlobalFraming
open BlueReferenceSystem ActualMixedCurtain ActualMixedGrid
open AnnularDegreeGrid PuncturedGridDegree CurtainCells
open CurtainVertexNormal MixedMeridianDegree
open scoped BigOperators Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem upper_local_cert : upperHits.all (fun ij => decide (Certified U D ij.1 ij.2))=true := by decide +kernel
theorem lower_local_cert : lowerHits.all (fun ij => decide (Certified D U ij.1 ij.2))=true := by decide +kernel

theorem upper_signed_cells : (∑ i ∈ Finset.range (U.n+1), if upperModel.holes (index U.n i) then eps U (index U.n i) else 0)=0 := by decide +kernel
theorem lower_signed_cells : (∑ i ∈ Finset.range (D.n+1), if lowerModel.holes (index D.n i) then eps D (index D.n i) else 0)=0 := by decide +kernel

theorem upper_cell (i : Edge U.n) (s t : Interval) : cell upperModel i.val s t=lifted U i s t := by
  unfold cell
  rw [index_val i.val i.isLt]
  rfl

theorem lower_cell (i : Edge D.n) (s t : Interval) : cell lowerModel i.val s t=lifted D i s t := by
  unfold cell
  rw [index_val i.val i.isLt]
  rfl

/-- The actual local circulation at each upper-under-lower puncture. -/
theorem upper_puncture (F : ↥(upperModel.forbiddenᶜ) → Circle) (hF : Continuous F)
    (ρ : ℝ) (hρ : 0<ρ) (hLaw : MeridianLaw upperModel F (goodFrames 1) ρ)
    (i : Edge U.n) (j : Edge D.n) (h : (i,j)∈upperHits) :
    circulation (grid upperModel F hF) i.val 0=(eps U i:ℝ)*(2*Real.pi) :=
  cell_degree upperModel F hF i j (of_decide_eq_true (List.all_eq_true.mp upper_local_cert _ h)) (goodFrames 1) ρ hρ hLaw (upper_cell i)

/-- The actual local circulation at each lower-under-upper puncture. -/
theorem lower_puncture (F : ↥(lowerModel.forbiddenᶜ) → Circle) (hF : Continuous F)
    (ρ : ℝ) (hρ : 0<ρ) (hLaw : MeridianLaw lowerModel F (goodFrames 0) ρ)
    (i : Edge D.n) (j : Edge U.n) (h : (i,j)∈lowerHits) :
    circulation (grid lowerModel F hF) i.val 0=(eps D i:ℝ)*(2*Real.pi) :=
  cell_degree lowerModel F hF i j (of_decide_eq_true (List.all_eq_true.mp lower_local_cert _ h)) (goodFrames 0) ρ hρ hLaw (lower_cell i)

variable {P : Polygon} (A : Model R3 P.n) (F : ↥(A.forbiddenᶜ) → Circle) (hF : Continuous F)

theorem outer_zero (hsum : (∑ i ∈ Finset.range (P.n+1), if A.holes (index P.n i) then eps P (index P.n i) else 0)=0)
    (hdeg : ∀ i : Edge P.n, A.holes i=true → circulation (grid A F hF) i.val 0=(eps P i:ℝ)*(2*Real.pi)) :
    outerChange (grid A F hF) (P.n+1) 1=0 := by
  rw [puncture_sum]
  have he : (∑ i ∈ Finset.range (P.n+1),if A.holes (index P.n i) then circulation (grid A F hF) i 0 else 0)=
      ∑ i ∈ Finset.range (P.n+1), ((if A.holes (index P.n i) then eps P (index P.n i) else 0 : ℤ):ℝ)*(2*Real.pi) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : A.holes (index P.n i)=true
    · have hval := index_val (n:=P.n) i (Finset.mem_range.mp hi)
      rw [if_pos h,if_pos h]
      have hh := hdeg (index P.n i) h
      rw [hval] at hh
      exact hh
    · simp [h]
  rw [he,← Finset.sum_mul,← Int.cast_sum,hsum]
  simp

theorem upper_outer_zero (F : ↥(upperModel.forbiddenᶜ) → Circle) (hF : Continuous F)
    (ρ : ℝ) (hρ : 0<ρ) (hLaw : MeridianLaw upperModel F (goodFrames 1) ρ) :
    outerChange (grid upperModel F hF) (U.n+1) 1=0 := by
  apply outer_zero upperModel F hF upper_signed_cells
  intro i hi
  have hm : i∈upperHits.map Prod.fst := by simpa [upperModel] using hi
  obtain ⟨⟨a,b⟩,hm,he⟩ := List.mem_map.mp hm
  change a=i at he
  subst a
  exact upper_puncture F hF ρ hρ hLaw i b hm

theorem lower_outer_zero (F : ↥(lowerModel.forbiddenᶜ) → Circle) (hF : Continuous F)
    (ρ : ℝ) (hρ : 0<ρ) (hLaw : MeridianLaw lowerModel F (goodFrames 0) ρ) :
    outerChange (grid lowerModel F hF) (D.n+1) 1=0 := by
  apply outer_zero lowerModel F hF lower_signed_cells
  intro i hi
  have hm : i∈lowerHits.map Prod.fst := by simpa [lowerModel] using hi
  obtain ⟨⟨a,b⟩,hm,he⟩ := List.mem_map.mp hm
  change a=i at he
  subst a
  exact lower_puncture F hF ρ hρ hLaw i b hm

#print axioms upper_local_cert
#print axioms lower_local_cert
#print axioms upper_signed_cells
#print axioms lower_signed_cells
#print axioms upper_puncture
#print axioms lower_puncture
#print axioms outer_zero
#print axioms upper_outer_zero
#print axioms lower_outer_zero
end KnotGeometry.ActualMixedDegrees
