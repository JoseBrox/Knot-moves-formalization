import KnotGeometry.FibrePeripheralIsotopy

/-! A diagonal degree matrix can be promoted to an actual isotopy
without requiring either coordinate to be independent of the other.
A single family of injective longitude slices suffices: factor off
that family, then interpolate the two triangular homeomorphisms. -/
noncomputable section
namespace KnotGeometry.SkewPeripheralIsotopy
open GlobalFraming PeripheralBoundaryExtension CirclePhaseIsotopy PolarCollar
open FibrePeripheralIsotopy (sign_pow)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable (F : Boundary ≃ₜ Boundary) (a e : Bool) (p q : Boundary → ℝ)
variable (hp : Continuous p) (hq : Continuous q)
variable (h₁ : ∀ b : Boundary,(F b).1=circleSign a b.1*unitExp (p b))
variable (h₂ : ∀ b : Boundary,(F b).2=circleSign e b.2*unitExp (q b))
variable (hmono : ∀ v : Circle,Function.Injective (fun w : Circle => (F (v,w)).2))

def move (t : I) (b : Boundary) : Boundary := (b.1,signedValue e (fun w => q (b.1,w)) t b.2)

include hq in
theorem move_joint : Continuous (fun x : I × Boundary => move e q x.1 x.2) := by
  unfold move signedValue
  exact continuous_snd.fst.prodMk (((circleSign e).continuous.comp continuous_snd.snd).mul
    (unitExp_continuous.comp ((continuous_subtype_val.comp continuous_fst).mul (hq.comp continuous_snd))))

include h₂ hmono hq in
theorem move_bijective (t : I) : Function.Bijective (move e q t) := by
  have hf (v : Circle) : Function.Bijective (signedValue e (fun w => q (v,w)) t) := by
    have hc : Continuous (fun w : Circle => q (v,w)) := hq.comp (continuous_const.prodMk continuous_id)
    have hi : Function.Injective (fun w : Circle => circleSign e w*unitExp (q (v,w))) := by
      intro w z h; apply hmono v; change (F (v,w)).2=(F (v,z)).2; rw [h₂,h₂]; exact h
    let E := signed e (fun w => q (v,w)) hc hi t
    rw [← funext (signed_value e (fun w => q (v,w)) hc hi t)]
    exact E.bijective
  constructor
  · rintro ⟨v,w⟩ ⟨v',w'⟩ h
    have hv : v=v' := congrArg Prod.fst h
    subst v'
    exact Prod.ext rfl ((hf v).1 (congrArg Prod.snd h))
  · rintro ⟨v,z⟩
    obtain ⟨w,hw⟩ := (hf v).2 z
    exact ⟨(v,w),Prod.ext rfl hw⟩

def motion (t : I) : Boundary ≃ₜ Boundary := by
  have hc : Continuous (move e q t) := (move_joint e q hq).comp (continuous_const.prodMk continuous_id)
  exact (Equiv.ofBijective _ (move_bijective F e q hq h₂ hmono t)).toHomeomorphOfContinuousClosed hc hc.isClosedMap

def last : Boundary ≃ₜ Boundary := motion F e q hq h₂ hmono ⟨1,by norm_num⟩

theorem last_first (b : Boundary) : (last F e q hq h₂ hmono b).1=b.1 := rfl

theorem last_second (b : Boundary) : (last F e q hq h₂ hmono b).2=(F b).2 := by
  change circleSign e b.2*unitExp (1*q b)=(F b).2
  rw [one_mul,h₂]

def residual : Boundary ≃ₜ Boundary := (last F e q hq h₂ hmono).symm.trans F

theorem residual_second (b : Boundary) : (residual F e q hq h₂ hmono b).2=b.2 := by
  change (F ((last F e q hq h₂ hmono).symm b)).2=b.2
  rw [← last_second F e q hq h₂ hmono,Homeomorph.apply_symm_apply]

include h₁ in
theorem residual_formula (b : Boundary) : (residual F e q hq h₂ hmono b).1=circleSign a b.1*unitExp (p ((last F e q hq h₂ hmono).symm b)) := by
  let E := last F e q hq h₂ hmono
  have he : (E.symm b).1=b.1 := by rw [← last_first F e q hq h₂ hmono (E.symm b)]; exact congrArg Prod.fst (E.apply_symm_apply b)
  change (F (E.symm b)).1=_
  rw [h₁,he]

def residualIsotopy : DiagonalIsotopy (residual F e q hq h₂ hmono) :=
  FibrePeripheralIsotopy.isotopy _ (Homeomorph.refl _) (residual_second F e q hq h₂ hmono)
    a false (p ∘ (last F e q hq h₂ hmono).symm) (fun _ => 0)
    (hp.comp (last F e q hq h₂ hmono).symm.continuous) continuous_const
    (residual_formula F a e p q hq h₁ h₂ hmono) (by intro w; simp [circleSign,unitExp])

/-- Composition with any explicitly identified initial sign map. -/
def compose {K J : Boundary ≃ₜ Boundary} (D : DiagonalIsotopy K)
    (E : DiagonalIsotopy J) (a e : Bool)
    (h : ∀ b, diagonal E.a E.e (diagonal D.a D.e b)=diagonal a e b) : DiagonalIsotopy (K.trans J) where
  a := a
  e := e
  motion t := (D.motion t).trans (E.motion t)
  joint := E.joint.comp (continuous_fst.prodMk D.joint)
  start := by intro b; simp only [Homeomorph.trans_apply,D.start,E.start,h]
  finish := by intro b; simp only [Homeomorph.trans_apply,D.finish,E.finish]

def firstIsotopy : DiagonalIsotopy (last F e q hq h₂ hmono) where
  a := false
  e := e
  motion := motion F e q hq h₂ hmono
  joint := move_joint e q hq
  start := by intro b; change move e q ⟨0,by norm_num⟩ b=diagonal false e b; simp [move,signedValue,diagonal,unitExp,circleSign,Prod.map]
  finish := fun _ => rfl

private theorem factor_eq : (last F e q hq h₂ hmono).trans (residual F e q hq h₂ hmono)=F := by
  apply Homeomorph.ext; intro b
  change F ((last F e q hq h₂ hmono).symm (last F e q hq h₂ hmono b))=F b
  rw [Homeomorph.symm_apply_apply]

/-- Simultaneous composition of the two triangular isotopies. -/
def isotopy : DiagonalIsotopy F := by
  let D := firstIsotopy F e q hq h₂ hmono
  let E := residualIsotopy F a e p q hp hq h₁ h₂ hmono
  have h : ∀ b,diagonal E.a E.e (diagonal D.a D.e b)=diagonal a e b := by
    intro b
    change diagonal a false (diagonal false e b)=diagonal a e b
    rfl
  have he := compose D E a e h
  rw [factor_eq] at he
  exact he

include hmono in
/-- Unlike a fibre-preserving map, the longitude may vary with the
meridian; only injectivity on each longitude circle is required. -/
theorem from_characters {k l : ℤ} (hk : k=1 ∨ k= -1) (hl : l=1 ∨ l= -1)
    (c : BoundaryCharacter (fun b => (F b).1) k 0) (d : BoundaryCharacter (fun b => (F b).2) 0 l) :
    Nonempty (DiagonalIsotopy F) := by
  let a := decide (k= -1)
  let e := decide (l= -1)
  have ha : (if a then (-1:ℤ) else 1)=k := by rcases hk with h|h <;> simp [a,h]
  have he : (if e then (-1:ℤ) else 1)=l := by rcases hl with h|h <;> simp [e,h]
  refine ⟨isotopy F a e c.correction d.correction c.continuous_correction d.continuous_correction ?_ ?_ hmono⟩
  · intro b; rw [sign_pow,ha,c.formula,zpow_zero,mul_one]
  · intro b; rw [sign_pow,he,d.formula,zpow_zero,one_mul]

#print axioms move_bijective
#print axioms residual_formula
#print axioms isotopy
#print axioms from_characters
end KnotGeometry.SkewPeripheralIsotopy
