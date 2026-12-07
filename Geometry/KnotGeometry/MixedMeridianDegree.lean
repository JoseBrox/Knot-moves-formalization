import KnotGeometry.CurtainNormalDegree
import KnotGeometry.CoreTubeFilling

/-! Read the local phase of a normalized meridian on the small
square in an actual annular cell. Only the degree-one meridian law
is required of the exterior character, not a linking formula. -/
noncomputable section
namespace KnotGeometry.MixedMeridianDegree
open Set PolygonCycle PolygonRealization BoundaryDegree GlobalFraming
open FramingCoordinates SolidTorusExtension CoreTubeFilling MiterTube
open AnnularDegreeGrid AnnularCellShrink SquarePhaseDegree PuncturedGridDegree
open CurtainVertexNormal CurtainNormalDegree
open scoped Topology
set_option maxHeartbeats 1500000

variable {P Q : Polygon} (A : Model R3 P.n)
variable (F : ↥(A.forbiddenᶜ) → Circle)

/-- On each fixed longitude, the character is the physical meridian
angle times a single-valued real correction, independent of radius. -/
def MeridianLaw (good : RectilinearFrames.check Q=true) (ρ : ℝ) : Prop :=
  ∀ w : Circle, ∃ a : Circle → ℝ, Continuous a ∧ ∀ (r : ℝ) (hr : 0<r) (hr' : r<1)
    (u : Circle) (x : ↥(A.forbiddenᶜ)),
    x.val=tube (RectilinearFrames.frames Q good) ρ (coreMap r hr hr' (asDisk u,w)) →
    F x=u*unitExp (a u)

variable (hF : Continuous F) (i : Edge P.n) (j : Edge Q.n)
variable (hc : Certified P Q i j)

include hF hc in
/-- Exact circulation in the given cell: shrink, read its entire
boundary in the target meridian plane, and apply the phase lemma. -/
theorem cell_degree (good : RectilinearFrames.check Q=true) (ρ : ℝ) (hρ : 0<ρ)
    (hLaw : MeridianLaw A F good ρ)
    (hcell : ∀ s t : Interval,cell A i.val s t=lifted P i s t) :
    circulation (grid A F hF) i.val 0=(eps P i:ℝ)*(2*Real.pi) := by
  obtain ⟨S,hS⟩ := small_exists P Q i j hc ρ hρ
  let w := domainHomeo Q.n (vertex j)
  obtain ⟨a,ha,he⟩ := hLaw w
  have hsmall (p : Perimeter) : smallCharacter A F i.val S p=normalPhase P Q i j hc S p*unitExp (a (normalPhase P Q i j hc S p)) := by
    let z := rawNormal P Q i j S p
    have hz : z≠0 := rawNormal_ne P Q i j hc S p
    let r := ‖z‖/ρ
    have hr : 0<r := div_pos (norm_pos_iff.mpr hz) hρ
    have hr' : r<1 := (div_lt_one hρ).mpr (hS p)
    let u := normalPhase P Q i j hc S p
    let x := cellPoint A i.val (centered S p)
    change F x=u*unitExp (a u)
    apply he r hr hr' u x
    have hnorm : ‖ρ⁻¹ • z‖≤1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),← div_eq_inv_mul]
      exact hr'.le
    have htube := tube_value P Q i j hc good ρ hρ (paramX (centered S p)) (paramY (centered S p)) hnorm
    have hcoord : coreMap r hr hr' (asDisk u,w)=(diskOf (ρ⁻¹ • z) hnorm,w) := by
      apply Prod.ext
      · apply Subtype.ext
        change r • (z/(‖z‖:ℂ))=ρ⁻¹ • z
        rw [Complex.real_smul,Complex.real_smul]
        unfold r
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hρ.ne',Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'] <;> ring
      · rfl
    rw [hcoord]
    exact (hcell _ _).trans htube.symm
  rw [shrink_circulation A F hF i.val i.isLt S,
    correction_invariant _ _ _ _ (a ∘ normalPhase P Q i j hc S) (ha.comp (normalPhase_continuous P Q i j hc S)) hsmall,
    normal_degree P Q i j hc S]

#print axioms cell_degree
end KnotGeometry.MixedMeridianDegree
