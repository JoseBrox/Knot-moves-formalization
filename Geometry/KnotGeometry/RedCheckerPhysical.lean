import KnotGeometry.RedCheckerChartIsotopy
import KnotGeometry.FiniteSphereMotion

/-! The checker motion is an ambient isotopy in the actual finite
source coordinates, supported in the marked graph collar. In particular
its full output has exactly the original complementary physical arcs. -/
noncomputable section
namespace KnotGeometry.RedCheckerPhysical
open Set FramedTubes FramingCoordinates StereographicExterior PolygonRealization
open PolygonCycle SolidTorusExtension GraphDisks PanelDisks MarkedDiskCollars
open SourceCheckerMatch RedExteriorIdentification PhysicalRedReplacement RedCheckerChartIsotopy
open LocalizedSurgeryTwist
open RedRoundCoordinates (redChart)
set_option maxHeartbeats 6000000

private theorem arc_negative (δ : ℝ) (hδ : δ<1) (w : Circle) (hw : w∈openArc δ) : (w:ℂ).re<0 := by
  obtain ⟨s,hs,rfl⟩ := hw
  have hb := abs_lt.mp hs
  have hl : 1<s := by linarith
  have hu : s<3 := by linarith
  rw [meridianParam_unit,Circle.coe_inv_eq_conj,Complex.conj_re]
  change (Circle.exp (Real.pi/2*s):ℂ).re<0
  rw [Circle.coe_exp,Complex.exp_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.sin_ofReal_im,Complex.cos_ofReal_re,mul_zero,mul_one,sub_zero,add_zero]
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hl)]
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hu)]

variable (N : Match)

theorem sphere_fixed (t : Time) (p : Sphere3) (hp : 0≤p.val.2.re) : physicalCheckerMotion N t p=p := by
  obtain ⟨q,hq⟩ := RedRelativeIsotopy.cover_surjective (t,(originalSphere N.R).symm p)
  cases q with
  | inl a =>
    have he : leftEmbedding a.2=(originalSphere N.R).symm p := congrArg Prod.snd hq
    have hv : originalSphere N.R (leftEmbedding a.2)=p := by rw [he,Homeomorph.apply_symm_apply]
    have ha : a.2.2∉openArc (outer N) := by
      intro h
      have hn := original_negative N.R a.2 (arc_negative _ (outer_small N) _ h)
      rw [hv] at hn
      exact (not_lt_of_ge hp) hn
    change originalSphere N.R (checkerMotion N t ((originalSphere N.R).symm p))=p
    rw [← he,checkerMotion_fixed N t a.2 ha,hv]
  | inr a =>
    have he : rightEmbedding a.2=(originalSphere N.R).symm p := congrArg Prod.snd hq
    change originalSphere N.R (checkerMotion N t ((originalSphere N.R).symm p))=p
    rw [← he,checkerMotion_filler,he,Homeomorph.apply_symm_apply]

theorem north_fixed (t : Time) : physicalCheckerMotion N t PolygonSphereCharacter.north=PolygonSphereCharacter.north :=
  sphere_fixed N t _ (by norm_num [PolygonSphereCharacter.north])

def finiteMotion (t : Time) : R3 ≃ₜ R3 := FiniteSphereMotion.restrict redChart (physicalCheckerMotion N t) (north_fixed N t)

theorem finiteMotion_value (t : Time) (p : R3) : sourceSphere (finiteMotion N t p)=physicalCheckerMotion N t (sourceSphere p) :=
  FiniteSphereMotion.restrict_value _ _ _ _

theorem finiteMotion_joint : Continuous (fun p : Time × R3 => finiteMotion N p.1 p.2) :=
  FiniteSphereMotion.restrict_joint _ _ (north_fixed N) (physicalCheckerMotion_joint N)

theorem finiteMotion_start (p : R3) : finiteMotion N zeroTime p=p := by
  apply sourceSphere_injective
  rw [finiteMotion_value,physicalCheckerMotion_start]

theorem finiteMotion_fixed (t : Time) (p : R3) (hp : ¬ InSlab gridC width p) : finiteMotion N t p=p := by
  apply sourceSphere_injective
  rw [finiteMotion_value]
  apply sphere_fixed
  by_contra! h
  obtain ⟨a,b⟩ := sphere_negative_collar p h
  exact hp ⟨a,(abs_lt.mp b).1.le,(abs_lt.mp b).2.le⟩

def physicalCheckerTarget : Set R3 := physical N (checkerCore N)

theorem finiteMotion_output : finiteMotion N oneTime '' physicalTarget N=physicalCheckerTarget N := by
  ext p
  have he : sourceSphere '' (finiteMotion N oneTime '' physicalTarget N)=originalSphere N.R '' (leftEmbedding '' checkerCore N) := by
    rw [Set.image_image]
    have hf : (sourceSphere ∘ finiteMotion N oneTime)=(physicalCheckerMotion N oneTime ∘ sourceSphere) := funext (finiteMotion_value N oneTime)
    change (sourceSphere ∘ finiteMotion N oneTime) '' physicalTarget N=_
    rw [hf]
    change (fun x => physicalCheckerMotion N oneTime (sourceSphere x)) '' physicalTarget N=_
    rw [← Set.image_image,physicalCheckerMotion_output]
  change p∈finiteMotion N oneTime '' physicalTarget N ↔ sourceSphere p∈originalSphere N.R '' (leftEmbedding '' checkerCore N)
  rw [← he]
  exact ⟨fun h => ⟨p,h,rfl⟩,by rintro ⟨q,hq,h⟩; rw [← sourceSphere_injective h]; exact hq⟩

theorem checkerTarget_outside (p : R3) (hp : ¬ InSlab gridC width p) : p∈physicalCheckerTarget N ↔ p∈originalBlack := by
  rw [← finiteMotion_output,← physical_outside N p hp]
  constructor
  · rintro ⟨q,hq,he⟩
    rw [← (finiteMotion N oneTime).injective (he.trans (finiteMotion_fixed N oneTime p hp).symm)]
    exact hq
  · intro h
    exact ⟨p,h,finiteMotion_fixed N oneTime p hp⟩

#print axioms sphere_fixed
#print axioms north_fixed
#print axioms finiteMotion_joint
#print axioms finiteMotion_start
#print axioms finiteMotion_fixed
#print axioms finiteMotion_output
#print axioms checkerTarget_outside
end KnotGeometry.RedCheckerPhysical
