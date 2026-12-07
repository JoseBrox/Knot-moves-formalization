import KnotGeometry.PolygonSphereCharacter
import Mathlib.Topology.Compactification.OnePoint

/-! Extend arbitrary finite-space ambient homeomorphisms to the actual
sphere, fixing the compactification point. This uses the uniqueness of
the one-point compactification, rather than a bounded-support assumption. -/
noncomputable section
namespace KnotGeometry.SphereAmbientExtension
open Set PolygonCycle PolygonRealization StereographicExterior PolygonSphereCharacter
open scoped OnePoint Topology

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (H : R3 ≃ₜ Space)

theorem embed_range : range (embed H) = {north}ᶜ := by
  ext p
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact finite_not_north H x
  · intro hp
    exact ⟨finitePoint H p hp,finitePoint_inverse H p hp⟩

def compactify : OnePoint R3 ≃ₜ Sphere3 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq north (embed H)
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (embed_continuous H) (embed_injective H) (embed_openMap H)).isEmbedding
    (embed_range H)

@[simp] theorem compactify_finite (p : R3) : compactify H p=embed H p := rfl
@[simp] theorem compactify_north : compactify H OnePoint.infty=north := rfl

variable (J : R3 ≃ₜ Space) (F : R3 ≃ₜ R3)

/-- The two finite-space coordinate systems may be independently chosen. -/
def extend : Sphere3 ≃ₜ Sphere3 := (compactify H).symm.trans
  (F.onePointCongr.trans (compactify J))

theorem extend_finite (p : R3) : extend H J F (embed H p)=embed J (F p) := by
  change (compactify J) (F.onePointCongr ((compactify H).symm (compactify H p)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem extend_north : extend H J F north=north := by
  change (compactify J) (F.onePointCongr ((compactify H).symm (compactify H OnePoint.infty)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem extend_range (s : Set R3) : extend H J F '' (embed H '' s)=embed J '' (F '' s) := by
  rw [Set.image_image,Set.image_image]
  apply congrArg (fun f : R3 → Sphere3 => f '' s)
  funext p
  exact extend_finite H J F p

#print axioms embed_range
#print axioms compactify
#print axioms extend_finite
#print axioms extend_north
#print axioms extend_range
end KnotGeometry.SphereAmbientExtension
