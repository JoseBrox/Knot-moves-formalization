import KnotGeometry.FramedUnknot
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Tactic

/-!
A genuine smooth seam model. Gluing two closed half-collars at their
zero sections gives the ordinary signed collar, with the quotient
topology proved explicitly. Its smooth structure is the singleton
signed collar chart. Product collar maps descend to actual mathlib
diffeomorphisms of these quotients. The global criterion below also
applies to the existing surgery quotients, once their actual chart
covers and local extensions are constructed.
-/

noncomputable section
namespace KnotGeometry.SmoothCollarGluing
open Set Filter
open scoped Manifold ContDiff Topology

abbrev Pos := ↥(Ici (0 : ℝ))
abbrev Neg := ↥(Iic (0 : ℝ))
def posZero : Pos := ⟨0,by simp⟩
def negZero : Neg := ⟨0,by simp⟩
def posSeam {B : Type*} (b : B) : B × Pos := (b,posZero)
def negSeam {B : Type*} (b : B) : B × Neg := (b,negZero)
abbrev Collar (B : Type*) := Glued (@posSeam B) (@negSeam B)

variable (B : Type*) [TopologicalSpace B]

def flat : Collar B → B × ℝ :=
  Quot.lift (Sum.elim (fun x : B × Pos => (x.1,x.2.val))
    (fun x : B × Neg => (x.1,x.2.val))) (by
      intro x y h
      cases h
      rfl)

theorem flat_continuous : Continuous (flat B) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩)

def unflat (x : B × ℝ) : Collar B :=
  if h : 0 ≤ x.2 then Quot.mk _ (.inl (x.1,⟨x.2,h⟩))
  else Quot.mk _ (.inr (x.1,⟨x.2,(le_of_not_ge h)⟩))

theorem unflat_pos (x : B × ℝ) (h : 0 ≤ x.2) :
    unflat B x = Quot.mk _ (.inl (x.1,⟨x.2,h⟩)) := by
  simp [unflat,h]

theorem unflat_neg (x : B × ℝ) (h : x.2 ≤ 0) :
    unflat B x = Quot.mk _ (.inr (x.1,⟨x.2,h⟩)) := by
  by_cases hp : 0 ≤ x.2
  · have hz : x.2 = 0 := le_antisymm h hp
    have hpos : (⟨x.2,hp⟩ : Pos) = posZero := Subtype.ext hz
    have hneg : (⟨x.2,h⟩ : Neg) = negZero := Subtype.ext hz
    rw [unflat_pos B x hp,hpos,hneg]
    exact Quot.sound (Seam.join x.1)
  · simp [unflat,hp]

theorem unflat_continuous : Continuous (unflat B) := by
  let S : Set (B × ℝ) := {x | 0 ≤ x.2}
  let T : Set (B × ℝ) := {x | x.2 ≤ 0}
  have hS : IsClosed S := isClosed_le continuous_const continuous_snd
  have hT : IsClosed T := isClosed_le continuous_snd continuous_const
  have hs : ContinuousOn (unflat B) S := by
    rw [continuousOn_iff_continuous_restrict]
    let f : S → B × Pos := fun x => (x.val.1,⟨x.val.2,x.property⟩)
    have hf : Continuous f :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have he : S.restrict (unflat B) = fun x => Quot.mk _ (.inl (f x)) := by
      funext x
      exact unflat_pos B x.val x.property
    rw [he]
    exact continuous_quot_mk.comp (continuous_inl.comp hf)
  have ht : ContinuousOn (unflat B) T := by
    rw [continuousOn_iff_continuous_restrict]
    let f : T → B × Neg := fun x => (x.val.1,⟨x.val.2,x.property⟩)
    have hf : Continuous f :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have he : T.restrict (unflat B) = fun x => Quot.mk _ (.inr (f x)) := by
      funext x
      exact unflat_neg B x.val x.property
    rw [he]
    exact continuous_quot_mk.comp (continuous_inr.comp hf)
  have hu : S ∪ T = univ := by
    ext x
    change (0 ≤ x.2 ∨ x.2 ≤ 0) ↔ True
    exact iff_true_intro (le_total 0 x.2)
  have hc := hs.union_isClosed hS hT ht
  rw [hu] at hc
  exact continuous_iff_continuousAt.mpr fun x =>
    (hc x (Set.mem_univ x)).continuousAt Filter.univ_mem

/-- This is the actual seam quotient, including its quotient topology;
    there is no invocation of a smooth gluing axiom. -/
def collarHomeo : Collar B ≃ₜ B × ℝ where
  toFun := flat B
  invFun := unflat B
  left_inv := by
    intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x with
    | inl x =>
      change unflat B (x.1,x.2.val) = Quot.mk _ (.inl x)
      rw [unflat_pos B (x.1,x.2.val) (show 0 ≤ x.2.val from x.2.property)]
    | inr x =>
      change unflat B (x.1,x.2.val) = Quot.mk _ (.inr x)
      rw [unflat_neg B (x.1,x.2.val) (show x.2.val ≤ 0 from x.2.property)]
  right_inv := by
    intro x
    by_cases h : 0 ≤ x.2
    · rw [unflat_pos B x h]; rfl
    · rw [unflat_neg B x (le_of_not_ge h)]; rfl
  continuous_toFun := flat_continuous B
  continuous_invFun := unflat_continuous B

theorem collarHomeo_pos (b : B) (s : Pos) :
    collarHomeo B (Quot.mk _ (.inl (b,s))) = (b,s.val) := rfl
theorem collarHomeo_neg (b : B) (s : Neg) :
    collarHomeo B (Quot.mk _ (.inr (b,s))) = (b,s.val) := rfl

variable {B} {B' : Type*} [TopologicalSpace B']

/-- Descend product maps of the two halves using the actual quotient
    gluing theorem, not by defining a diffeomorphism abstractly. -/
def collarTransport (F : B ≃ₜ B') : Collar B ≃ₜ Collar B' :=
  changeGluingBoth posSeam negSeam posSeam negSeam
    (F.prodCongr (Homeomorph.refl Pos)) (F.prodCongr (Homeomorph.refl Neg))
    F.toEquiv (fun _ => rfl) (fun _ => rfl)

theorem transport_coordinates (F : B ≃ₜ B') (q : Collar B) :
    collarHomeo B' (collarTransport F q) =
      (F (collarHomeo B q).1,(collarHomeo B q).2) := by
  refine Quot.inductionOn q ?_
  intro x
  cases x <;> rfl

theorem transport_inverse_coordinates (F : B ≃ₜ B') (q : Collar B') :
    collarHomeo B ((collarTransport F).symm q) =
      (F.symm (collarHomeo B' q).1,(collarHomeo B' q).2) := by
  have h := transport_coordinates F ((collarTransport F).symm q)
  rw [(collarTransport F).apply_symm_apply] at h
  rw [h,F.symm_apply_apply]

section SmoothModel

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

instance collarNonempty : Nonempty (Collar E) := ⟨Quot.mk _ (.inl (0,posZero))⟩

/-- The actual smooth structure of this seam model is the ordinary
    full-dimensional signed collar chart. -/
instance collarChartedSpace : ChartedSpace (E × ℝ) (Collar E) :=
  (collarHomeo E).isOpenEmbedding.singletonChartedSpace

instance collarManifold : IsManifold (𝓘(ℝ,E × ℝ)) ∞ (Collar E) :=
  (collarHomeo E).isOpenEmbedding.isManifold_singleton

theorem collar_chart_smooth :
    ContMDiff (𝓘(ℝ,E × ℝ)) (𝓘(ℝ,E × ℝ)) ∞ (collarHomeo E) :=
  contMDiff_isOpenEmbedding (collarHomeo E).isOpenEmbedding

variable {E} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Product-form smooth maps on the two halves agree as one smooth map
    in the signed collar chart, including at the seam. -/
def collarDiffeomorph (F : E ≃ₜ E')
    (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ F.symm) :
    (Collar E) ≃ₘ⟮𝓘(ℝ,E × ℝ),𝓘(ℝ,E' × ℝ)⟯ (Collar E') where
  toEquiv := (collarTransport F).toEquiv
  contMDiff_toFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (collarHomeo E').isOpenEmbedding
    have hprod : ContDiff ℝ ∞ (fun x : E × ℝ => (F x.1,x.2)) :=
      (hf.comp contDiff_fst).prodMk contDiff_snd
    have h := hprod.contMDiff.comp (collar_chart_smooth E)
    change ContMDiff _ _ _ (collarHomeo E' ∘ collarTransport F)
    convert h using 1
    funext q
    exact transport_coordinates F q
  contMDiff_invFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (collarHomeo E).isOpenEmbedding
    have hprod : ContDiff ℝ ∞ (fun x : E' × ℝ => (F.symm x.1,x.2)) :=
      (hg.comp contDiff_fst).prodMk contDiff_snd
    have h := hprod.contMDiff.comp (collar_chart_smooth E')
    change ContMDiff _ _ _ (collarHomeo E ∘ (collarTransport F).symm)
    convert h using 1
    funext q
    exact transport_inverse_coordinates F q

end SmoothModel

/-! A chartwise extension criterion for the actual gluing homeomorphism.
    This is useful for assembling the local product collar and the
    interior piece maps. The hypotheses are local smooth extensions of
    explicit coordinate maps, not a supplied diffeomorphism. -/
section GlobalCriterion

variable {E E' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E' Y]

def chartMap (F : X → Y) (x : X) : E → E' :=
  extChartAt (𝓘(ℝ,E')) (F x) ∘ F ∘ (extChartAt (𝓘(ℝ,E)) x).symm

def HasLocalExtension (F : X → Y) : Prop :=
  ∀ x : X, ∃ g : E → E', ContDiff ℝ ∞ g ∧
    chartMap (E := E) (E' := E') F x =ᶠ[𝓝 (extChartAt (𝓘(ℝ,E)) x x)] g

theorem smooth_of_extensions (F : X → Y) (hc : Continuous F)
    (h : HasLocalExtension (E := E) (E' := E') F) :
    ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ F := by
  intro x
  obtain ⟨g,hg,he⟩ := h x
  apply (contMDiffAt_iff (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E'))).mpr
  refine ⟨hc.continuousAt,?_⟩
  exact (hg.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

def diffeo_of_extensions (F : X ≃ₜ Y)
    (hf : HasLocalExtension (E := E) (E' := E') F)
    (hg : HasLocalExtension (E := E') (E' := E) F.symm) :
    X ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E')⟯ Y where
  toEquiv := F.toEquiv
  contMDiff_toFun := smooth_of_extensions F F.continuous hf
  contMDiff_invFun := smooth_of_extensions F.symm F.symm.continuous hg

end GlobalCriterion

#print axioms collarHomeo
#print axioms collarHomeo_pos
#print axioms collarHomeo_neg
#print axioms collarTransport
#print axioms transport_coordinates
#print axioms transport_inverse_coordinates
#print axioms collarManifold
#print axioms collarDiffeomorph
#print axioms smooth_of_extensions
#print axioms diffeo_of_extensions
end KnotGeometry.SmoothCollarGluing
