import KnotGeometry.BoundaryDegree
import KnotGeometry.FramingOrientation

/-! Intrinsic preferred-longitude detection in an actual sphere exterior.
A continuous circle-valued map on the genuine meridional filling has
a continuous real lift. This is proved directly from the two solid
tori and the boundary-character theorem, without importing a linking
number or a fundamental-group computation. Consequently two
normalized meridional characters on the same knot exterior have the
same longitudinal exponent: their quotient extends across the
deleted tube to the original sphere. -/
noncomputable section
namespace KnotGeometry.IntrinsicLongitude
open Set GlobalFraming BoundaryDegree FramingCoordinates FramedTubes
open FramingOrientation

theorem torus_character (F : Torus → Circle) (hF : Continuous F) :
    ∃ k : ℤ, ∃ a : Torus → ℝ, Continuous a ∧
      ∀ x, F x=x.2^k*unitExp (a x) := by
  let G (b : Boundary) := F (zeroDisk,b.2)
  have hG : Continuous G := hF.comp (continuous_const.prodMk continuous_snd)
  obtain ⟨j,k,⟨c⟩⟩ := boundary_character_exists G hG
  obtain ⟨a,ha,he⟩ := TubeBoundaryCharacter.tube_core_correction F hF
  refine ⟨k,fun x => c.correction (1,x.2)+a x,
    (c.continuous_correction.comp (continuous_const.prodMk continuous_snd)).add ha,?_⟩
  intro x
  have hc : F (zeroDisk,x.2)=x.2^k*unitExp (c.correction (1,x.2)) := by
    simpa [G] using c.formula (1,x.2)
  rw [he x,hc,unitExp_add,mul_assoc]

theorem integer_constant_boundary (f : Boundary → ℝ) (hf : Continuous f)
    (h : ∀ b,∃ n : ℤ,f b=(n:ℝ)) (b : Boundary) :
    f b=f (1,1) := by
  obtain ⟨s,hs⟩ := turn_surjective b.1
  obtain ⟨t,ht⟩ := turn_surjective b.2
  have h1 := integer_constant (fun u => f (turn u,turn t))
    (hf.comp (turn_continuous.prodMk continuous_const)) (fun u => h _) s
  have h2 := integer_constant (fun u => f (1,turn u))
    (hf.comp (continuous_const.prodMk turn_continuous)) (fun u => h _) t
  rw [turn_lo,hs,ht] at h1
  rw [turn_lo,ht] at h2
  change f (b.1,b.2)=f (1,1)
  exact h1.trans h2

theorem equal_exp_difference (a b : Boundary → ℝ) (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x,unitExp (a x)=unitExp (b x)) :
    ∀ x,a x-b x=a (1,1)-b (1,1) := by
  let f (x : Boundary) := (a x-b x)/(2*Real.pi)
  have hf : Continuous f := (ha.sub hb).div_const _
  have hn (x : Boundary) : ∃ n : ℤ,f x=(n:ℝ) := by
    obtain ⟨n,he⟩ := Circle.exp_eq_exp.mp (h x)
    refine ⟨n,?_⟩
    change (a x-b x)/(2*Real.pi)=(n:ℝ)
    rw [he]
    field_simp [Real.pi_ne_zero] <;> ring
  intro x
  have he := integer_constant_boundary f hf hn x
  change (a x-b x)/(2*Real.pi)=(a (1,1)-b (1,1))/(2*Real.pi) at he
  have hd := congrArg (fun t : ℝ => t*(2*Real.pi)) he
  change ((a x-b x)/(2*Real.pi))*(2*Real.pi)=
    ((a (1,1)-b (1,1))/(2*Real.pi))*(2*Real.pi) at hd
  rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi≠0),
    div_mul_cancel₀ _ (by positivity : 2*Real.pi≠0)] at hd
  exact hd

def leftClass (x : Torus) : Filling meridional := Quot.mk _ (.inl x)
def rightClass (x : Torus) : Filling meridional := Quot.mk _ (.inr x)

theorem leftClass_continuous : Continuous leftClass :=
  continuous_quot_mk.comp continuous_inl
theorem rightClass_continuous : Continuous rightClass :=
  continuous_quot_mk.comp continuous_inr
theorem class_seam (b : Boundary) :
    leftClass (meridional b)=rightClass (fillingInclusion b) :=
  Quot.sound (Seam.join b)

theorem meridional_lift (F : Filling meridional → Circle) (hF : Continuous F) :
    ∃ a : Filling meridional → ℝ,Continuous a ∧ ∀ x,unitExp (a x)=F x := by
  let L : Torus → Circle := F ∘ leftClass
  let R : Torus → Circle := F ∘ rightClass
  obtain ⟨k,a,ha,he⟩ := torus_character L (hF.comp leftClass_continuous)
  obtain ⟨l,b,hb,hf⟩ := torus_character R (hF.comp rightClass_continuous)
  have hs (x : Boundary) : L (meridional x)=R (fillingInclusion x) :=
    congrArg F (class_seam x)
  have hc : Continuous meridional :=
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst
  let c : BoundaryCharacter (L ∘ meridional) k 0 :=
    { correction := a ∘ meridional
      continuous_correction := ha.comp hc
      formula := by
        intro x
        change L (meridional x)=x.1^k*x.2^(0:ℤ)*unitExp (a (meridional x))
        rw [he]
        simp only [meridional,zpow_zero,mul_one] }
  let d : BoundaryCharacter (L ∘ meridional) 0 l :=
    { correction := b ∘ fillingInclusion
      continuous_correction := hb.comp fillingInclusion_continuous
      formula := by
        intro x
        change L (meridional x)=x.1^(0:ℤ)*x.2^l*unitExp (b (fillingInclusion x))
        rw [hs,hf]
        simp only [fillingInclusion,zpow_zero,one_mul] }
  have hk := (character_unique c d).1
  have hl := (character_unique c d).2
  have hL (x : Torus) : unitExp (a x)=L x := by
    rw [he,hk,zpow_zero,one_mul]
  have hR (x : Torus) : unitExp (b x)=R x := by
    rw [hf,← hl,zpow_zero,one_mul]
  have hAB (x : Boundary) :
      unitExp (a (meridional x))=unitExp (b (fillingInclusion x)) := by
    rw [hL,hR,hs]
  let e := a (meridional (1,1))-b (fillingInclusion (1,1))
  have hdiff (x : Boundary) : a (meridional x)-b (fillingInclusion x)=e :=
    equal_exp_difference (a ∘ meridional) (b ∘ fillingInclusion)
      (ha.comp hc) (hb.comp fillingInclusion_continuous) hAB x
  have hE : unitExp e=1 := by
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (hAB (1,1))
    have hh : e=(n:ℝ)*(2*Real.pi) := by unfold e; linarith
    rw [hh]
    exact Circle.exp_int_mul_two_pi n
  let lift : Filling meridional → ℝ :=
    Quot.lift (Sum.elim a (fun x => b x+e)) (by
      intro x y h
      cases h with
      | join x =>
        change a (meridional x)=b (fillingInclusion x)+e
        linarith [hdiff x])
  have hLift : Continuous lift :=
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨ha,hb.add continuous_const⟩)
  refine ⟨lift,hLift,?_⟩
  intro x
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl t => exact hL t
  | inr t =>
    change unitExp (b t+e)=R t
    rw [unitExp_add,hE,mul_one,hR]

theorem sphere_lift (F : Sphere3 → Circle) (hF : Continuous F) :
    ∃ a : Sphere3 → ℝ,Continuous a ∧ ∀ x,unitExp (a x)=F x := by
  obtain ⟨a,ha,he⟩ := meridional_lift (F ∘ meridionalSphere)
    (hF.comp meridionalSphere.continuous)
  refine ⟨a ∘ meridionalSphere.symm,ha.comp meridionalSphere.symm.continuous,?_⟩
  intro x
  change unitExp (a (meridionalSphere.symm x))=F x
  rw [he,Function.comp_apply,Homeomorph.apply_symm_apply]

def mulCharacter {F G : Boundary → Circle} {a b k l : ℤ}
    (c : BoundaryCharacter F a b) (d : BoundaryCharacter G k l) :
    BoundaryCharacter (fun x => F x*G x) (a+k) (b+l) where
  correction := fun x => c.correction x+d.correction x
  continuous_correction := c.continuous_correction.add d.continuous_correction
  formula := by
    intro x
    rw [c.formula,d.formula,zpow_add,zpow_add,unitExp_add]
    ac_rfl

def quotientCharacter {F G : Boundary → Circle} {a b k l : ℤ}
    (c : BoundaryCharacter F a b) (d : BoundaryCharacter G k l) :
    BoundaryCharacter (fun x => F x*(G x)⁻¹) (a-k) (b-l) :=
  by simpa only [sub_eq_add_neg] using mulCharacter c (invertCharacter d)

section General
variable {X : Type*} [TopologicalSpace X]
variable (L : FramedTubes X Unit)

def peripheral (b : Boundary) : Exterior L := L.originalAttach ((),b)

theorem peripheral_continuous : Continuous (peripheral L) :=
  ((L.continuous_tube ()).comp fillingInclusion_continuous).subtype_mk _

/-- A character whose meridional exponent is zero extends across the
original tube. In a sphere this forces both boundary exponents to
vanish. No intrinsic linking interpretation of the character is
assumed in the proof. -/
theorem sphere_exterior_zero (H : Restored L ≃ₜ Sphere3)
    (F : Exterior L → Circle) (hF : Continuous F) (k : ℤ)
    (c : BoundaryCharacter (F ∘ peripheral L) 0 k) : k=0 := by
  obtain ⟨G,hG,he⟩ := extend_zero_meridian c
  have hs (b : Port Unit) :
      F (L.originalAttach b)=G (pieceInclusion b).2 := by
    rcases b with ⟨⟨⟩,b⟩
    exact (he b).symm
  let J : Restored L → Circle := gluedCharacter L.originalAttach pieceInclusion
    F (fun t : Piece Unit => G t.2) hs
  have hJ : Continuous J := gluedCharacter_continuous _ _ _ _ _ hF
    (continuous_sigma (fun _ : Unit => hG))
  obtain ⟨a,ha,hA⟩ := sphere_lift (J ∘ H.symm) (hJ.comp H.symm.continuous)
  let B (b : Boundary) : Restored L := Quot.mk _ (.inl (peripheral L b))
  have hB : Continuous B := continuous_quot_mk.comp
    (continuous_inl.comp (peripheral_continuous L))
  let d : BoundaryCharacter (F ∘ peripheral L) 0 0 :=
    { correction := a ∘ H ∘ B
      continuous_correction := ha.comp (H.continuous.comp hB)
      formula := by
        intro x
        change F (peripheral L x)=x.1^(0:ℤ)*x.2^(0:ℤ)*unitExp (a (H (B x)))
        rw [zpow_zero,zpow_zero,one_mul,one_mul,hA,Function.comp_apply,Homeomorph.symm_apply_apply]
        rfl }
  exact (character_unique c d).2

/-- Longitude normalization is independent of which continuous
meridian-degree-one character was used. This is the intrinsic
uniqueness needed to reuse the character method under surgery. -/
theorem normalized_longitude_unique (H : Restored L ≃ₜ Sphere3)
    (F G : Exterior L → Circle) (hF : Continuous F) (hG : Continuous G)
    (f g : ℤ)
    (c : BoundaryCharacter (F ∘ peripheral L) 1 f)
    (d : BoundaryCharacter (G ∘ peripheral L) 1 g) : f=g := by
  have e : BoundaryCharacter
      ((fun x => F x*(G x)⁻¹) ∘ peripheral L) 0 (f-g) := by
    simpa only [sub_self] using quotientCharacter c d
  have he := sphere_exterior_zero L H (fun x => F x*(G x)⁻¹) (hF.mul hG.inv) (f-g) e
  exact sub_eq_zero.mp he
end General

#print axioms torus_character
#print axioms integer_constant_boundary
#print axioms equal_exp_difference
#print axioms meridional_lift
#print axioms sphere_lift
#print axioms mulCharacter
#print axioms quotientCharacter
#print axioms sphere_exterior_zero
#print axioms normalized_longitude_unique
end KnotGeometry.IntrinsicLongitude
