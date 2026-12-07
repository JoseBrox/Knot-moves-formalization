import KnotGeometry.PlanarMeshArcTransport
import KnotGeometry.PlanarMeshIntegerCertificate

/-! Lift rational endpoint certificates to exact real subarc identities,
and concatenate the identities along an entire marked edge. -/
noncomputable section
namespace KnotGeometry.PlanarMeshArcCoverage
open Set PolygonCycle PolygonRealization MarkedCircleSubdivision MarkedPolygonParameters
open PlanarMeshArcTransport
set_option maxHeartbeats 1500000

/-- Affine reparametrization of an arbitrary point in a closed subinterval. -/
theorem exists_mixTime (a b t : Time) (ha : a.val ≤ t.val) (hb : t.val ≤ b.val) :
    ∃ s : Time, mixTime a b s = t := by
  by_cases h : a.val = b.val
  · refine ⟨zeroTime, Subtype.ext ?_⟩
    have he : a.val=t.val := le_antisymm ha (h ▸ hb)
    simp [mixTime,lerp,zeroTime,he]
  · have hd : 0 < b.val-a.val := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) h)
    let s : Time := ⟨(t.val-a.val)/(b.val-a.val),
      div_nonneg (sub_nonneg.mpr ha) hd.le, (div_le_one hd).mpr (sub_le_sub_right hb _)⟩
    refine ⟨s, Subtype.ext ?_⟩
    change (1-(t.val-a.val)/(b.val-a.val))*a.val + ((t.val-a.val)/(b.val-a.val))*b.val=t.val
    field_simp [hd.ne'] <;> ring

/-- A finite chain of interval identities. Its indices certify that no
part of the interval is missed, including the breakpoints. -/
def HoldsOn (P : Time → Prop) (a b : Time) : Prop := ∀ t : Time, a.val ≤ t.val → t.val ≤ b.val → P t

theorem append_interval {P : Time → Prop} {a b c : Time}
    (h₁ : HoldsOn P a b) (h₂ : HoldsOn P b c) : HoldsOn P a c := by
  intro t ha hc
  by_cases h : t.val ≤ b.val
  · exact h₁ t ha h
  · exact h₂ t (le_of_lt (lt_of_not_ge h)) hc

theorem full_interval {P : Time → Prop} (h : HoldsOn P zeroTime oneTime) : ∀ t, P t := by
  intro t
  exact h t t.property.1 t.property.2

/-- Convert exact rational times to real unit-interval parameters. -/
def rationalTime (t : ℚ) (h : 0 ≤ t ∧ t ≤ 1) : Time :=
  ⟨(t:ℝ),by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem full_rational_interval {P : Time → Prop} (h : HoldsOn P (rationalTime 0 (by decide)) (rationalTime 1 (by decide))) : ∀ t, P t := by
  intro t
  exact h t (by simpa [rationalTime] using t.property.1) (by simpa [rationalTime] using t.property.2)

def ratLerp (a b t : ℚ) : ℚ := (1-t)*a+t*b

def markedValue {P : Polygon} {k : ℕ} (M : Marking P k) (i : Edge k) (t : ℚ) : ℚ :=
  ratLerp (M.t i.val) (M.t (i.val+1)) t

def edgePoint (P : Polygon) (j : Edge P.n) (t : ℚ) : PlanarMeshRational.QPoint :=
  (ratLerp (P.at j).x (P.at (next j)).x t,ratLerp (P.at j).y (P.at (next j)).y t)

theorem markedValue_cast {P : Polygon} {k : ℕ} (M : Marking P k) (i : Edge k) (t : ℚ)
    (h : 0 ≤ t ∧ t ≤ 1) :
    ((markedValue M i t : ℚ):ℝ)=value (times M) i (rationalTime t h) := by
  simp [markedValue,ratLerp,value,lerp,times,rationalTime]

theorem edgePoint_cast (P : Polygon) (j : Edge P.n) (t : ℚ) (h : 0 ≤ t ∧ t ≤ 1) :
    PlanarMeshRational.realPoint (edgePoint P j t)=
      projection (polygonMap P (sample j (rationalTime t h))) := by
  change PlanarMeshRational.realPoint (edgePoint P j t)=projection (segment (P.at j) (P.at (next j)) (rationalTime t h))
  apply Prod.ext <;> simp [PlanarMeshRational.realPoint,edgePoint,ratLerp,projection,PolygonRealization.segment,lerp,rationalTime]

/-- A rational subinterval of a marked arc. All finite conditions refer
only to rational coordinates and natural-number vertex indices. -/
theorem rational_arc {P Q : Polygon} {k : ℕ} (M : Marking P k) (N : Marking Q k) (i : Edge k)
    (j : Edge P.n) (l : Edge Q.n) (a b u v x y : ℚ)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hM₀ : markedValue M i a=(j.val:ℚ)+u) (hM₁ : markedValue M i b=(j.val:ℚ)+v)
    (hN₀ : markedValue N i a=(l.val:ℚ)+x) (hN₁ : markedValue N i b=(l.val:ℚ)+y)
    (H : R2 → R2)
    (hH : ∀ s : Time,H (mix (PlanarMeshRational.realPoint (edgePoint P j u)) (PlanarMeshRational.realPoint (edgePoint P j v)) s.val)=
      mix (PlanarMeshRational.realPoint (edgePoint Q l x)) (PlanarMeshRational.realPoint (edgePoint Q l y)) s.val) :
    HoldsOn (fun t => H (projection (polygonMap P (curve M (sample i t))))=projection (polygonMap Q (curve N (sample i t))))
      (rationalTime a ha) (rationalTime b hb) := by
  have hM₀' : value (times M) i (rationalTime a ha)=timeCoord j (rationalTime u hu) := by
    rw [← markedValue_cast,hM₀]; simp [timeCoord,rationalTime]
  have hM₁' : value (times M) i (rationalTime b hb)=timeCoord j (rationalTime v hv) := by
    rw [← markedValue_cast,hM₁]; simp [timeCoord,rationalTime]
  have hN₀' : value (times N) i (rationalTime a ha)=timeCoord l (rationalTime x hx) := by
    rw [← markedValue_cast,hN₀]; simp [timeCoord,rationalTime]
  have hN₁' : value (times N) i (rationalTime b hb)=timeCoord l (rationalTime y hy) := by
    rw [← markedValue_cast,hN₁]; simp [timeCoord,rationalTime]
  intro t h₁ h₂
  obtain ⟨s,rfl⟩ := exists_mixTime _ _ t h₁ h₂
  rw [marked_arc M i j _ _ _ _ hM₀' hM₁' s,marked_arc N i l _ _ _ _ hN₀' hN₁' s]
  rw [← edgePoint_cast,← edgePoint_cast,← edgePoint_cast,← edgePoint_cast]
  exact hH s

#print axioms exists_mixTime
#print axioms append_interval
#print axioms full_interval
#print axioms markedValue_cast
#print axioms edgePoint_cast
#print axioms full_rational_interval
#print axioms rational_arc
end KnotGeometry.PlanarMeshArcCoverage
