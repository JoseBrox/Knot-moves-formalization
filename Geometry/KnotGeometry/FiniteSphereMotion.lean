import KnotGeometry.PolygonSphereCharacter

/-! Restrict a sphere homeomorphism fixing stereographic infinity to the
original physical chart. The restriction keeps its exact pointwise action. -/
noncomputable section
namespace KnotGeometry.FiniteSphereMotion
open StereographicExterior PolygonRealization PolygonSphereCharacter
set_option maxHeartbeats 3000000

variable (H : R3 ≃ₜ Space) (F : Sphere3 ≃ₜ Sphere3) (hf : F north=north)

def punctured : Punctured ≃ₜ Punctured where
  toFun p := ⟨F p.val,fun h => p.property (congrArg Subtype.val (F.injective ((Subtype.ext h : F p.val=north).trans hf.symm)))⟩
  invFun p := ⟨F.symm p.val,fun h => p.property (congrArg Subtype.val (by
    have he : F.symm p.val=north := Subtype.ext h
    exact (F.apply_symm_apply p.val).symm.trans ((congrArg F he).trans hf)))⟩
  left_inv p := Subtype.ext (F.symm_apply_apply p.val)
  right_inv p := Subtype.ext (F.apply_symm_apply p.val)
  continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (F.symm.continuous.comp continuous_subtype_val).subtype_mk _

def restrict : R3 ≃ₜ R3 := (H.trans stereo).trans ((punctured F hf).trans (H.trans stereo).symm)

theorem restrict_value (p : R3) : embed H (restrict H F hf p)=F (embed H p) := by
  change ((H.trans stereo) ((restrict H F hf) p)).val=F ((H.trans stereo) p).val
  unfold restrict
  simp only [Homeomorph.trans_apply,Homeomorph.apply_symm_apply]
  rfl

theorem restrict_joint {T : Type*} [TopologicalSpace T] (G : T → Sphere3 ≃ₜ Sphere3)
    (hg : ∀ t,G t north=north) (hc : Continuous (fun p : T × Sphere3 => G p.1 p.2)) :
    Continuous (fun p : T × R3 => restrict H (G p.1) (hg p.1) p.2) := by
  have h : Continuous (fun p : T × R3 => (⟨G p.1 (embed H p.2),fun he =>
      (finite_not_north H p.2) ((G p.1).injective ((Subtype.ext he : G p.1 (embed H p.2)=north).trans (hg p.1).symm))⟩ : Punctured)) :=
    (hc.comp (continuous_fst.prodMk ((embed_continuous H).comp continuous_snd))).subtype_mk _
  exact (H.trans stereo).symm.continuous.comp h

#print axioms restrict_value
#print axioms restrict_joint
end KnotGeometry.FiniteSphereMotion
