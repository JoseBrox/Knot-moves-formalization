import KnotGeometry.PlanarMeshArcCoverage

/-! Independent time subdivisions on the source and target of a marked
mesh edge. No equality of the old polygon edge parameters is required. -/
noncomputable section
namespace KnotGeometry.PairedMeshArcs
open Set PolygonCycle PolygonRealization MarkedCircleSubdivision MarkedPolygonParameters
open PlanarMeshArcTransport PlanarMeshArcCoverage

theorem paired_arc {P Q : Polygon} {k : ℕ} (M : Marking P k) (N : Marking Q k) (i : Edge k)
    (j : Edge P.n) (l : Edge Q.n) (a b c d u v x y : ℚ)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hc : 0≤c ∧ c≤1) (hd : 0≤d ∧ d≤1)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hM₀ : markedValue M i a=(j.val:ℚ)+u) (hM₁ : markedValue M i b=(j.val:ℚ)+v)
    (hN₀ : markedValue N i c=(l.val:ℚ)+x) (hN₁ : markedValue N i d=(l.val:ℚ)+y)
    (H : R2 → R2)
    (hH : ∀ s : Time,H (mix (PlanarMeshRational.realPoint (edgePoint P j u)) (PlanarMeshRational.realPoint (edgePoint P j v)) s.val)=
      mix (PlanarMeshRational.realPoint (edgePoint Q l x)) (PlanarMeshRational.realPoint (edgePoint Q l y)) s.val) :
    ∀ s : Time,H (projection (polygonMap P (curve M (sample i (mixTime (rationalTime a ha) (rationalTime b hb) s)))))=
      projection (polygonMap Q (curve N (sample i (mixTime (rationalTime c hc) (rationalTime d hd) s)))) := by
  have hM₀' : value (times M) i (rationalTime a ha)=timeCoord j (rationalTime u hu) := by
    rw [← markedValue_cast,hM₀]; simp [timeCoord,rationalTime]
  have hM₁' : value (times M) i (rationalTime b hb)=timeCoord j (rationalTime v hv) := by
    rw [← markedValue_cast,hM₁]; simp [timeCoord,rationalTime]
  have hN₀' : value (times N) i (rationalTime c hc)=timeCoord l (rationalTime x hx) := by
    rw [← markedValue_cast,hN₀]; simp [timeCoord,rationalTime]
  have hN₁' : value (times N) i (rationalTime d hd)=timeCoord l (rationalTime y hy) := by
    rw [← markedValue_cast,hN₁]; simp [timeCoord,rationalTime]
  intro s
  rw [marked_arc M i j _ _ _ _ hM₀' hM₁' s,marked_arc N i l _ _ _ _ hN₀' hN₁' s]
  rw [← edgePoint_cast,← edgePoint_cast,← edgePoint_cast,← edgePoint_cast]
  exact hH s

#print axioms paired_arc
end KnotGeometry.PairedMeshArcs
