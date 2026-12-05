import KnotGeometry.SmoothCollarGluing
import KnotGeometry.FramingCoordinates
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The boundary angular maps on the genuine smooth two-torus, and
its signed quotient collar. The atlas is obtained from the independently
defined signed normal coordinate and the standard sphere charts; it
does not depend on the surgery map whose smoothness is to be checked. -/
noncomputable section
namespace KnotGeometry.TorusSeamAtlas
open Set
open scoped Manifold ContDiff
open SmoothCollarGluing FramingCoordinates

abbrev OneModel := EuclideanSpace ℝ (Fin 1)
abbrev BoundaryModel := (𝓡 1).prod (𝓡 1)
abbrev SeamModel := BoundaryModel.prod (𝓘(ℝ,ℝ))
abbrev Model := ModelProd (ModelProd OneModel OneModel) ℝ
abbrev Q := Collar Boundary

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

theorem power_smooth (n : ℤ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w^n) := by
  have hc : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ ((↑) : Circle → ℂ) :=
    contMDiff_coe_sphere
  have h : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ (fun w : Circle => polynomialFactor n w.val) :=
    (polynomialFactor_smooth n).contMDiff.comp hc
  have hm (w : Circle) : polynomialFactor n w.val ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [polynomialFactor_value]
    exact (w^n).property
  have hd := h.codRestrict_sphere (n := 1) hm
  convert hd using 1
  funext w
  exact Subtype.ext (polynomialFactor_value n w).symm

theorem first_rotation_smooth (n : ℤ) :
    ContMDiff BoundaryModel (𝓡 1) ∞ (fun b : Boundary => b.2^n*b.1) := by
  have hc : ContMDiff (𝓡 1) (𝓘(ℝ,ℂ)) ∞ ((↑) : Circle → ℂ) :=
    contMDiff_coe_sphere
  have hmultiply : ContMDiff ((𝓘(ℝ,ℂ)).prod (𝓘(ℝ,ℂ))) (𝓘(ℝ,ℂ)) ∞
      (fun z : ℂ × ℂ => z.1*z.2) := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
  have hpair : ContMDiff BoundaryModel ((𝓘(ℝ,ℂ)).prod (𝓘(ℝ,ℂ))) ∞
      (fun b : Boundary => (((b.2^n : Circle) : ℂ),b.1.val)) :=
    (hc.comp ((power_smooth n).comp contMDiff_snd)).prodMk (hc.comp contMDiff_fst)
  have h : ContMDiff BoundaryModel (𝓘(ℝ,ℂ)) ∞
      (fun b : Boundary => ((b.2^n : Circle) : ℂ)*b.1.val) :=
    hmultiply.comp hpair
  have hm (b : Boundary) : ((b.2^n : Circle) : ℂ)*b.1.val ∈ Metric.sphere (0 : ℂ) 1 :=
    (b.2^n*b.1).property
  exact h.codRestrict_sphere (n := 1) hm

def boundaryRotation (n : ℤ) : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary where
  toEquiv := {
    toFun := fun b => (b.2^n*b.1,b.2)
    invFun := fun b => (b.2^(-n)*b.1,b.2)
    left_inv := by
      intro b
      apply Prod.ext
      · change b.2^(-n)*(b.2^n*b.1) = b.1
        rw [← mul_assoc,← zpow_add,neg_add_cancel,zpow_zero,one_mul]
      · rfl
    right_inv := by
      intro b
      apply Prod.ext
      · change b.2^n*(b.2^(-n)*b.1) = b.1
        rw [← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]
      · rfl }
  contMDiff_toFun := (first_rotation_smooth n).prodMk contMDiff_snd
  contMDiff_invFun := (first_rotation_smooth (-n)).prodMk contMDiff_snd

def boundarySwap : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary where
  toEquiv := Equiv.prodComm _ _
  contMDiff_toFun := contMDiff_snd.prodMk contMDiff_fst
  contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst

theorem rotation_on_boundary (n : ℤ) (b : Boundary) :
    rotation n (fillingInclusion b) = fillingInclusion (boundaryRotation n b) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((rotation n (fillingInclusion b)).1).val = (b.2^n*b.1 : Circle).val
    rw [(rotation_coordinates n (fillingInclusion b)).1]
    rfl
  · rfl

theorem plus_one_boundary (b : Boundary) :
    plusOne b = fillingInclusion (boundaryRotation 1 (boundarySwap b)) := by
  rcases b with ⟨v,u⟩
  apply Prod.ext
  · apply Subtype.ext
    change _ = (v^(1:ℤ)*u : Circle).val
    rw [zpow_one]
    rfl
  · rfl

def signedRotation (n : ℤ) : (Boundary × ℝ) ≃ₘ⟮SeamModel,SeamModel⟯ (Boundary × ℝ) :=
  (boundaryRotation n).prodCongr (Diffeomorph.refl (𝓘(ℝ,ℝ)) ℝ ∞)

theorem signed_coordinates (n : ℤ) (q : Q) :
    collarHomeo Boundary (collarTransport (boundaryRotation n).toHomeomorph q) =
      signedRotation n (collarHomeo Boundary q) :=
  transport_coordinates _ _

/-- Pull the ordinary product atlas back by the actual signed coordinate,
    independently of any angular twist. -/
def seamChartedSpace : ChartedSpace Model Q where
  atlas := (fun e => (collarHomeo Boundary).toPartialHomeomorph.trans e) ''
    atlas Model (Boundary × ℝ)
  chartAt q := (collarHomeo Boundary).toPartialHomeomorph.trans
    (chartAt Model (collarHomeo Boundary q))
  mem_chart_source q := by
    rw [PartialHomeomorph.trans_source]
    exact ⟨by simp,mem_chart_source Model (collarHomeo Boundary q)⟩
  chart_mem_atlas q := ⟨_,chart_mem_atlas Model (collarHomeo Boundary q),rfl⟩

instance seamAtlas : ChartedSpace Model Q := seamChartedSpace

theorem seamChart_transition (a b : PartialHomeomorph (Boundary × ℝ) Model) :
    ((collarHomeo Boundary).toPartialHomeomorph.trans a).symm.trans
      ((collarHomeo Boundary).toPartialHomeomorph.trans b) = a.symm.trans b := by
  rw [PartialHomeomorph.trans_symm_eq_symm_trans_symm,PartialHomeomorph.trans_assoc,
    ← PartialHomeomorph.trans_assoc (collarHomeo Boundary).toPartialHomeomorph.symm]
  have hc : (collarHomeo Boundary).toPartialHomeomorph.symm.trans
      (collarHomeo Boundary).toPartialHomeomorph =
        PartialHomeomorph.refl (Boundary × ℝ) := by
    rw [← Homeomorph.symm_toPartialHomeomorph,← Homeomorph.trans_toPartialHomeomorph]
    simp
  rw [hc,PartialHomeomorph.refl_trans]

/-- Every transition of this actual signed quotient collar is a transition
    of the ordinary smooth product of circles and the real line. -/
instance seamManifold : IsManifold SeamModel ∞ Q where
  compatible := by
    intro e e' he he'
    change e ∈ (fun a => (collarHomeo Boundary).toPartialHomeomorph.trans a) ''
      atlas Model (Boundary × ℝ) at he
    change e' ∈ (fun a => (collarHomeo Boundary).toPartialHomeomorph.trans a) ''
      atlas Model (Boundary × ℝ) at he'
    obtain ⟨a,ha,rfl⟩ := he
    obtain ⟨b,hb,rfl⟩ := he'
    rw [seamChart_transition]
    exact (contDiffGroupoid ∞ SeamModel).compatible ha hb

#print axioms power_smooth
#print axioms boundaryRotation
#print axioms boundarySwap
#print axioms rotation_on_boundary
#print axioms plus_one_boundary
#print axioms signedRotation
#print axioms signed_coordinates
#print axioms seamChartedSpace
#print axioms seamChart_transition
#print axioms seamManifold
end KnotGeometry.TorusSeamAtlas
