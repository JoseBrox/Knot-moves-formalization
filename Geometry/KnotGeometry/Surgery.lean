import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
Actual topological solid tori and quotient Dehn fillings. This module
does not identify the diagram calculus with these spaces. In particular
a homeomorphism of fillings is not yet a theorem about their smooth atlases.
-/
noncomputable section

open ComplexConjugate

namespace KnotGeometry

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)
abbrev Circle := ↥(Metric.sphere (0 : ℂ) 1)
abbrev Torus := Disk × Circle

theorem diskNorm (x : Disk) : ‖(x : ℂ)‖ ≤ 1 := by
  have h : dist (x : ℂ) 0 ≤ 1 := x.property
  simpa only [dist_zero_right] using h

theorem circleNorm (x : Circle) : ‖(x : ℂ)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

def asDisk (x : Circle) : Disk :=
  ⟨x.val, by simpa [Metric.mem_closedBall, dist_zero_right] using (circleNorm x).le⟩

@[simp] theorem val_asDisk (x : Circle) : (asDisk x : ℂ) = x.val := rfl

theorem unit_mul_conj (x : Circle) : (x : ℂ) * conj (x : ℂ) = 1 := by
  rw [Complex.mul_conj',circleNorm]
  norm_num

theorem unit_conj_mul (x : Circle) : conj (x : ℂ) * (x : ℂ) = 1 := by
  rw [mul_comm,unit_mul_conj]

def twistMap (x : Torus) : Torus :=
  (⟨conj (x.2 : ℂ) * (x.1 : ℂ), by
    have h := diskNorm x.1
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_conj,circleNorm,one_mul]
    exact h⟩,x.2)

def untwistMap (x : Torus) : Torus :=
  (⟨(x.2 : ℂ) * (x.1 : ℂ), by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,circleNorm,one_mul]
    exact diskNorm x.1⟩,x.2)

theorem twist_left_inv (x : Torus) : untwistMap (twistMap x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    change (x.2 : ℂ) * (conj (x.2 : ℂ) * (x.1 : ℂ)) = (x.1 : ℂ)
    rw [← mul_assoc,unit_mul_conj,one_mul]
  · rfl

theorem twist_right_inv (x : Torus) : twistMap (untwistMap x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    change conj (x.2 : ℂ) * ((x.2 : ℂ) * (x.1 : ℂ)) = (x.1 : ℂ)
    rw [← mul_assoc,unit_conj_mul,one_mul]
  · rfl

theorem continuous_twistMap : Continuous twistMap := by
  have h₁ : Continuous (fun x : Torus => (x.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun x : Torus => (x.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((Complex.continuous_conj.comp h₂).mul h₁ |>.subtype_mk _).prodMk continuous_snd

theorem continuous_untwistMap : Continuous untwistMap := by
  have h₁ : Continuous (fun x : Torus => (x.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun x : Torus => (x.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((h₂.mul h₁).subtype_mk _).prodMk continuous_snd

/-- The actual solid-torus disk twist, not just its matrix on slopes. -/
def twist : Torus ≃ₜ Torus where
  toFun := twistMap
  invFun := untwistMap
  left_inv := twist_left_inv
  right_inv := twist_right_inv
  continuous_toFun := continuous_twistMap
  continuous_invFun := continuous_untwistMap

/-- Both maps extend smoothly to the ambient complex coordinate space.
    This is smoothness in the ambient charts, not a glued-manifold theorem. -/
theorem twist_smooth_extension :
    ContDiff ℝ ⊤ (fun x : ℂ × ℂ => (conj x.2 * x.1,x.2)) := by
  have h : ContDiff ℝ ⊤ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  exact ((h.comp contDiff_snd).mul contDiff_fst).prodMk contDiff_snd

theorem untwist_smooth_extension :
    ContDiff ℝ ⊤ (fun x : ℂ × ℂ => (x.2 * x.1,x.2)) := by
  exact (contDiff_snd.mul contDiff_fst).prodMk contDiff_snd

/-! A general gluing lemma. E and V need not be solid tori. -/
section Gluing

variable {E V B : Type*} [TopologicalSpace E] [TopologicalSpace V]

/-- Attach V to E by identifying j(b) in V with e(b) in E. The
    topology is the actual quotient topology on the topological sum. -/
inductive Seam (e : B → E) (j : B → V) : E ⊕ V → E ⊕ V → Prop where
  | join (b : B) : Seam e j (.inl (e b)) (.inr (j b))

abbrev Glued (e : B → E) (j : B → V) := Quot (Seam e j)

def changeSum (F : E ≃ₜ E) : E ⊕ V → E ⊕ V :=
  Sum.elim (fun x => .inl (F x)) Sum.inr

theorem continuous_changeSum (F : E ≃ₜ E) : Continuous (changeSum (V := V) F) := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_inl.comp F.continuous,continuous_inr⟩

def changeMap (e e' : B → E) (j : B → V) (F : E ≃ₜ E)
    (h : ∀ b, F (e b) = e' b) : Glued e j → Glued e' j :=
  Quot.lift (fun x => Quot.mk _ (changeSum F x)) (by
    intro x y he
    cases he with
    | join b =>
      change Quot.mk (Seam e' j) (.inl (F (e b))) = Quot.mk (Seam e' j) (.inr (j b))
      rw [h]
      exact Quot.sound (Seam.join b))

theorem continuous_changeMap (e e' : B → E) (j : B → V) (F : E ≃ₜ E)
    (h : ∀ b, F (e b) = e' b) : Continuous (changeMap e e' j F h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_changeSum F))

/-- An exterior homeomorphism which respects the attaching maps induces
    a homeomorphism on the glued topological spaces. -/
def changeGluing (e e' : B → E) (j : B → V) (F : E ≃ₜ E)
    (h : ∀ b, F (e b) = e' b) : Glued e j ≃ₜ Glued e' j := by
  have hi : ∀ b, F.symm (e' b) = e b := by
    intro b
    rw [← h]
    exact F.symm_apply_apply _
  refine ⟨⟨changeMap e e' j F h,changeMap e' e j F.symm hi,?_,?_⟩,
    continuous_changeMap e e' j F h,continuous_changeMap e' e j F.symm hi⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [changeMap,changeSum]
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [changeMap,changeSum]

end Gluing

abbrev Boundary := Circle × Circle

/-- Boundary coordinates (v,u) of the filling torus:
    v is its meridian and u is its longitude. In the exterior,
    the first factor is the preferred longitude of the removed unknot
    and the second is its meridian. -/
def fillingInclusion (b : Boundary) : Torus := (asDisk b.1,b.2)
def meridional (b : Boundary) : Torus := (asDisk b.2,b.1)
def plusOne (b : Boundary) : Torus := twist.symm (meridional b)
def minusOne (b : Boundary) : Torus := twist (meridional b)

abbrev Filling (e : Boundary → Torus) := Glued e fillingInclusion

/-- The +1 attaching meridian has coordinates (vu,v); the -1
    case uses (conj(v)u,v). Thus these are the two ±1 slopes, not a
    definition of them as meridional filling. -/
theorem plus_coordinates (v u : Circle) :
    (plusOne (v,u)).1.val = (v : ℂ) * (u : ℂ) ∧ (plusOne (v,u)).2 = v :=
  ⟨rfl,rfl⟩

theorem minus_coordinates (v u : Circle) :
    (minusOne (v,u)).1.val = conj (v : ℂ) * (u : ℂ) ∧ (minusOne (v,u)).2 = v :=
  ⟨rfl,rfl⟩

def plusOneFillingHomeo : Filling plusOne ≃ₜ Filling meridional :=
  changeGluing plusOne meridional fillingInclusion twist
    (fun b => twist.apply_symm_apply (meridional b))

def minusOneFillingHomeo : Filling minusOne ≃ₜ Filling meridional :=
  changeGluing minusOne meridional fillingInclusion twist.symm
    (fun b => twist.symm_apply_apply (meridional b))

#print axioms twist
#print axioms twist_smooth_extension
#print axioms untwist_smooth_extension
#print axioms changeGluing
#print axioms plus_coordinates
#print axioms minus_coordinates
#print axioms plusOneFillingHomeo
#print axioms minusOneFillingHomeo

end KnotGeometry
