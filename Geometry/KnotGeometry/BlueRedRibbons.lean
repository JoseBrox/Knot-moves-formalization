import KnotGeometry.PlanarMiterRibbon
import KnotGeometry.BlueReferenceSystem
import KnotGeometry.Figure2IndependentTubes

/-! Both independently drawn red projections are simple closed curves.
Consequently their actual normal coordinates have genuine planar miter
ribbons, at all sufficiently small radii. -/
noncomputable section
namespace KnotGeometry.BlueRedRibbons
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueReferenceSystem PlanarMiterRibbon

abbrev tgt : Component panelB := Figure2IndependentTubes.idxB (.inr ())
abbrev targetFrames := PolygonFramedSystem.frames Figure2IndependentTubes.idxB Figure2IndependentTubes.goodB (.inr ())
set_option maxHeartbeats 1500000

/-- The vertex certificate plus the actual edge-interior collision theorem
rules out all projected self-coincidences on the selected component. -/
theorem projection_injective (L : Link) (hL : Good L) (i : Component L)
    (hv : ∀ a b : Edge (L.get i).n, sameXY ((L.get i).at a) ((L.get i).at b) → a=b) :
    Function.Injective (projection ∘ polygonMap (L.get i)) := by
  intro p q h
  by_contra hn
  have hne : (⟨i,p⟩ : Parameter L)≠⟨i,q⟩ := fun he => hn (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  obtain ⟨e,f,hef,he,hf,hxy⟩ := projection_collision L hL hne
    (show projection (linkMap L ⟨i,p⟩)=projection (linkMap L ⟨i,q⟩) from h)
  rcases e with ⟨j,a⟩; rcases f with ⟨k,b⟩
  have hj : i=j := congrArg Sigma.fst he
  have hk : i=k := congrArg Sigma.fst hf
  subst j; subst k
  have hab : a=b := hv a b hxy
  subst b
  exact hef rfl

theorem source_vertices : ∀ a b : Edge (BlueReferenceSystem.P 2).n,
    sameXY ((BlueReferenceSystem.P 2).at a) ((BlueReferenceSystem.P 2).at b) → a=b := by decide +kernel

theorem target_vertices : ∀ a b : Edge (panelB.get tgt).n,
    sameXY ((panelB.get tgt).at a) ((panelB.get tgt).at b) → a=b := by decide +kernel

theorem source_simple : Function.Injective (projection ∘ polygonMap (BlueReferenceSystem.P 2)) :=
  projection_injective panelA panelA_realized.good (idx 2) source_vertices

theorem target_simple : Function.Injective (projection ∘ polygonMap (panelB.get tgt)) :=
  projection_injective panelB panelB_realized.good tgt target_vertices

theorem source_ribbons : ∃ ε : ℝ,0<ε ∧ ε<1 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
    Function.Injective (ribbon (frames 2) ρ) ∧ IsOpen (ribbon (frames 2) ρ '' inside) :=
  ribbon_exists (frames 2) source_simple

theorem target_ribbons : ∃ ε : ℝ,0<ε ∧ ε<1 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
    Function.Injective (ribbon targetFrames ρ) ∧ IsOpen (ribbon targetFrames ρ '' inside) :=
  ribbon_exists targetFrames target_simple

#print axioms projection_injective
#print axioms source_vertices
#print axioms target_vertices
#print axioms source_simple
#print axioms target_simple
#print axioms source_ribbons
#print axioms target_ribbons
end KnotGeometry.BlueRedRibbons
