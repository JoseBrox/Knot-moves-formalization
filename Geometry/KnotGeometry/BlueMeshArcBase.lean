import KnotGeometry.BlueMeshSourcePoints
import KnotGeometry.BlueMeshTargetPoints
import KnotGeometry.BlueSpliceHeightComparison
import KnotGeometry.PlanarMeshArcCoverage

/-! Read the actual compatible mesh edges in the marked parameter domains. -/
noncomputable section
namespace KnotGeometry.BlueMeshArc
open PolygonCycle PolygonRealization MarkedPolygonParameters MarkedProjectionMatching
open Figure2Realizations BlueSpliceData BlueSpliceGraphMatching BlueMeshData
open PlanarMeshGluing PlanarMeshIntegerCertificate PlanarMeshArcCoverage PlanarMeshArcTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev SP := actualPoint BlueMeshSource.denominator BlueMeshSource.p
abbrev TP := actualPoint BlueMeshTarget.denominator BlueMeshTarget.p
abbrev RP := PlanarMeshRational.realPoint ∘ SP
abbrev RQ := PlanarMeshRational.realPoint ∘ TP

def EdgeMap (H : R2 → R2) : Prop :=
  ∀ a b : BlueMeshData.V, (∃ f∈faces,a∈vertices f ∧ b∈vertices f) → ∀ t : Time,
    H (mix (RP a) (RP b) t.val)=mix (RQ a) (RQ b) t.val

def ArcMatch (H : R2 → R2) (c : Fin 2) (i : Edge (count c)) (t : Time) : Prop :=
  H (projected splice A ⟨c,sample i t⟩)=projected panelB B ⟨c,sample i t⟩

/-- The arithmetic premises give the affine edge maps for a complete subinterval,
not just the corresponding two marked sample points. -/
theorem subarc (H : R2 → R2) (hH : EdgeMap H) (c : Fin 2) (i : Edge (count c))
    (j : Edge (splice.get c).n) (l : Edge (panelB.get c).n)
    (a b u v x y : ℚ)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (hM₀ : markedValue (spliceMark c) i a=(j.val:ℚ)+u)
    (hM₁ : markedValue (spliceMark c) i b=(j.val:ℚ)+v)
    (hN₀ : markedValue (panelMark c) i a=(l.val:ℚ)+x)
    (hN₁ : markedValue (panelMark c) i b=(l.val:ℚ)+y)
    (s t : BlueMeshData.V) (hs : ∃ f∈faces,s∈vertices f ∧ t∈vertices f)
    (hp₀ : SP s=edgePoint (splice.get c) j u) (hp₁ : SP t=edgePoint (splice.get c) j v)
    (hq₀ : TP s=edgePoint (panelB.get c) l x) (hq₁ : TP t=edgePoint (panelB.get c) l y) :
    HoldsOn (ArcMatch H c i) (rationalTime a ha) (rationalTime b hb) := by
  apply rational_arc (spliceMark c) (panelMark c) i j l a b u v x y ha hb hu hv hx hy hM₀ hM₁ hN₀ hN₁ H
  intro w
  rw [←hp₀,←hp₁,←hq₀,←hq₁]
  exact hH s t hs w

#print axioms subarc
end KnotGeometry.BlueMeshArc
