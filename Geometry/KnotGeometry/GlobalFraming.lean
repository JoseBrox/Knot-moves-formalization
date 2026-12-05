import KnotGeometry.FramingWinding
import Mathlib.Topology.TietzeExtension

/-!
Global transport of circle-valued linking characters through an actual
+1 filling. A boundary character is given by two integral exponents
and a continuous real phase correction. These are geometric map
hypotheses, not a purported framing-change axiom. We construct a new
continuous character on the actual filled complement and calculate
the change of the preferred longitude detected by that character.

The existence and intrinsic linking interpretation of the initial
characters for arbitrary polygon links remain separate obligations.
-/
noncomputable section
namespace KnotGeometry.GlobalFraming
open Set FramingCoordinates FramingWinding

abbrev unitExp (a : ℝ) : Circle := Circle.exp a

theorem unitExp_add (a b : ℝ) : unitExp (a+b) = unitExp a * unitExp b :=
  Circle.exp_add a b

theorem unitExp_zpow (a : ℝ) (n : ℤ) : unitExp ((n : ℝ)*a) = unitExp a ^ n :=
  exp_zpow a n

theorem unitExp_continuous : Continuous unitExp := Circle.exp.continuous

/-- Two integer angular degrees, with a continuous real correction. -/
structure BoundaryCharacter (F : Boundary → Circle) (a b : ℤ) where
  correction : Boundary → ℝ
  continuous_correction : Continuous correction
  formula : ∀ x : Boundary, F x = x.1^a*x.2^b*unitExp (correction x)

theorem slope_continuous (p q : ℤ) : Continuous (FramingCoordinates.slope p q) :=
  (Circle.exp.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (p : ℝ)*(2*Real.pi*t)))).prodMk
    (Circle.exp.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (q : ℝ)*(2*Real.pi*t))))

theorem slope_endpoints (p q : ℤ) : FramingCoordinates.slope p q 0 = FramingCoordinates.slope p q 1 := by
  apply Prod.ext
  · simp [FramingCoordinates.slope,Circle.exp_int_mul_two_pi]
  · simp [FramingCoordinates.slope,Circle.exp_int_mul_two_pi]

theorem slope_powers (a b p q : ℤ) (t : ℝ) :
    (FramingCoordinates.slope p q t).1^a*(FramingCoordinates.slope p q t).2^b =
      unitExp (((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*t)) := by
  change (Circle.exp ((p : ℝ)*(2*Real.pi*t)))^a*
    (Circle.exp ((q : ℝ)*(2*Real.pi*t)))^b = Circle.exp (((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*t))
  rw [← exp_zpow,← exp_zpow,← Circle.exp_add]
  congr 1
  push_cast
  ring

/-- The character evaluated on a genuine FramingCoordinates.slope loop has an explicit
    continuous argument lift. -/
def slopeLift {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (p q : ℤ) :
    AngleLift (fun t => F (FramingCoordinates.slope p q t)) where
  angle := fun t => (((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*t)) + c.correction (FramingCoordinates.slope p q t)
  continuous_angle := by
    apply Continuous.continuousOn
    exact (by fun_prop : Continuous (fun t : ℝ => (((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*t)))).add
      (c.continuous_correction.comp (slope_continuous p q))
  covers := by
    intro t ht
    change unitExp ((((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*t)) + c.correction (FramingCoordinates.slope p q t)) = _
    rw [unitExp_add,c.formula,slope_powers]

theorem slope_degree {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (p q : ℤ) :
    increment (slopeLift c p q) = ((a*p+b*q : ℤ) : ℝ) := by
  unfold increment
  change ((((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*1)) + c.correction (FramingCoordinates.slope p q 1) -
      ((((a*p+b*q : ℤ) : ℝ)*(2*Real.pi*0)) + c.correction (FramingCoordinates.slope p q 0))) /
      (2*Real.pi) = _
  rw [slope_endpoints p q]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem slope_degree_any {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (p q : ℤ)
    (l : AngleLift (fun t => F (FramingCoordinates.slope p q t))) :
    increment l = ((a*p+b*q : ℤ) : ℝ) :=
  (increment_unique l (slopeLift c p q)).trans (slope_degree c p q)

/-- In an oriented framing, the normalized meridian exponent is +1.
    Among longitudes (p,1), the unique zero-degree longitude for this
    character is p = -f. -/
theorem preferred_longitude {F : Boundary → Circle} {f : ℤ}
    (c : BoundaryCharacter F 1 f) (p : ℤ) :
    increment (slopeLift c p 1) = 0 ↔ p = -f := by
  rw [slope_degree]
  push_cast
  constructor
  · intro h
    exact_mod_cast (show (p : ℝ) = -(f : ℝ) by linarith)
  · intro h
    rw [h]
    push_cast
    ring

theorem fillingInclusion_continuous : Continuous fillingInclusion := by
  exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

theorem fillingInclusion_injective : Function.Injective fillingInclusion := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun x : Torus => x.1.val) h)) (congrArg (fun x : Torus => x.2) h)

theorem fillingInclusion_closedEmbedding : Topology.IsClosedEmbedding fillingInclusion :=
  .of_continuous_injective_isClosedMap fillingInclusion_continuous fillingInclusion_injective
    fillingInclusion_continuous.isClosedMap

/-- A real phase defined on the actual boundary torus extends across
    the solid torus, by Tietze extension. -/
theorem extend_phase (a : Boundary → ℝ) (ha : Continuous a) :
    ∃ b : Torus → ℝ, Continuous b ∧ ∀ x, b (fillingInclusion x) = a x := by
  obtain ⟨g,hg⟩ := (show ContinuousMap Boundary ℝ from ⟨a,ha⟩).exists_extension'
    fillingInclusion_closedEmbedding
  exact ⟨g,g.continuous,fun x => congrFun hg x⟩

/-- In particular, a boundary character with zero meridional exponent
    extends as a continuous circle-valued function. -/
theorem extend_zero_meridian {F : Boundary → Circle} {k : ℤ}
    (c : BoundaryCharacter F 0 k) :
    ∃ G : Torus → Circle, Continuous G ∧ ∀ x, G (fillingInclusion x) = F x := by
  obtain ⟨b,hb,hb'⟩ := extend_phase c.correction c.continuous_correction
  refine ⟨fun x => x.2^k*unitExp (b x),?_,?_⟩
  · exact (continuous_snd.zpow k).mul (unitExp_continuous.comp hb)
  · intro x
    change x.2^k*unitExp (b (fillingInclusion x)) = F x
    rw [hb',c.formula,zpow_zero,one_mul]

section GlueCharacter
variable {E V B : Type*} [TopologicalSpace E] [TopologicalSpace V]

def gluedCharacter (e : B → E) (j : B → V) (F : E → Circle) (G : V → Circle)
    (h : ∀ b, F (e b) = G (j b)) : Glued e j → Circle :=
  Quot.lift (Sum.elim F G) (by intro x y he; cases he with | join b => exact h b)

theorem gluedCharacter_continuous (e : B → E) (j : B → V)
    (F : E → Circle) (G : V → Circle) (h : ∀ b, F (e b) = G (j b))
    (hf : Continuous F) (hg : Continuous G) :
    Continuous (gluedCharacter e j F G h) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr ⟨hf,hg⟩)
end GlueCharacter

theorem plus_as_meridional (v u : Circle) : plusOne (v,u) = meridional (v,v*u) := by
  apply Prod.ext
  · apply Subtype.ext
    change (v : ℂ)*(u : ℂ) = ((v*u : Circle) : ℂ)
    exact (Circle.coe_mul v u).symm
  · rfl

def oldRedCut (U : Set Torus) (h : ∀ b, meridional b ∉ U) (b : Boundary) :
    Cut U := ⟨meridional b,h b⟩

def plusAvoid (U : Set Torus) (h : ∀ b, meridional b ∉ U) :
    ∀ b, plusOne b ∉ U := by
  rintro ⟨v,u⟩
  rw [plus_as_meridional]
  exact h (v,v*u)

theorem plusCut_as_old (U : Set Torus) (h : ∀ b, meridional b ∉ U) (v u : Circle) :
    plusCut U (plusAvoid U h) (v,u) = oldRedCut U h (v,v*u) :=
  Subtype.ext (plus_as_meridional v u)

/-- The meridional angle of the removed red unknot, on the actual cut
    solid-torus exterior. -/
def redAngle {U : Set Torus} (x : Cut U) : Circle := x.val.2

theorem redAngle_continuous (U : Set Torus) : Continuous (@redAngle U) :=
  continuous_snd.comp continuous_subtype_val

def corrected {U : Set Torus} (F : Cut U → Circle) (k : ℤ) (x : Cut U) : Circle :=
  F x * (redAngle x)^(-k)

theorem corrected_continuous {U : Set Torus} (F : Cut U → Circle) (k : ℤ)
    (hf : Continuous F) : Continuous (corrected F k) :=
  hf.mul ((redAngle_continuous U).zpow (-k))

/-- The +1 surgery seam has meridional exponent zero after correction.
    The actual two seam angles are (v*u,v). -/
def corrected_red {U : Set Torus} (h : ∀ b, meridional b ∉ U)
    (F : Cut U → Circle) (k : ℤ)
    (c : BoundaryCharacter (F ∘ oldRedCut U h) 0 k) :
    BoundaryCharacter (corrected F k ∘ plusCut U (plusAvoid U h)) 0 k where
  correction := fun b => c.correction (b.1,b.1*b.2)
  continuous_correction := c.continuous_correction.comp
    (continuous_fst.prodMk (continuous_fst.mul continuous_snd))
  formula := by
    rintro ⟨v,u⟩
    change F (plusCut U (plusAvoid U h) (v,u))*v^(-k) =
      v^(0:ℤ)*u^k*unitExp (c.correction (v,v*u))
    rw [plusCut_as_old]
    have he := c.formula (v,v*u)
    change F (oldRedCut U h (v,v*u)) =
      v^(0:ℤ)*(v*u)^k*unitExp (c.correction (v,v*u)) at he
    rw [he,zpow_zero,one_mul,mul_zpow]
    calc
      v^k*u^k*unitExp (c.correction (v,v*u))*v^(-k) =
          (v^k*v^(-k))*(u^k*unitExp (c.correction (v,v*u))) := by ac_rfl
      _ = _ := by rw [← zpow_add, add_neg_cancel, zpow_zero]; simp only [one_mul]

private theorem shuffle (a b c d e : Circle) :
    a*b*c*(d*e) = a*(b*d)*(c*e) := by
  calc
    a*b*c*(d*e) = a*b*(c*d)*e := by simp only [mul_assoc]
    _ = a*b*(d*c)*e := by rw [mul_comm c d]
    _ = _ := by simp only [mul_assoc]

/-- On the surviving black tube the red character has meridian degree
    zero and longitude degree k. The correction changes its integer
    longitude exponent by exactly -k². -/
def corrected_black {U : Set Torus} (F : Cut U → Circle) (K : Boundary → Cut U)
    (f k : ℤ) (c : BoundaryCharacter (F ∘ K) 1 f)
    (d : BoundaryCharacter (redAngle ∘ K) 0 k) :
    BoundaryCharacter (corrected F k ∘ K) 1 (f-k*k) where
  correction := fun x => c.correction x - (k : ℝ)*d.correction x
  continuous_correction := c.continuous_correction.sub
    (continuous_const.mul d.continuous_correction)
  formula := by
    rintro ⟨u,v⟩
    have hc := c.formula (u,v)
    have hd := d.formula (u,v)
    change F (K (u,v)) = u^(1:ℤ)*v^f*unitExp (c.correction (u,v)) at hc
    change redAngle (K (u,v)) = u^(0:ℤ)*v^k*unitExp (d.correction (u,v)) at hd
    change F (K (u,v))*(redAngle (K (u,v)))^(-k) =
      u^(1:ℤ)*v^(f-k*k)*unitExp (c.correction (u,v)-(k : ℝ)*d.correction (u,v))
    rw [hc,hd,zpow_zero,one_mul,mul_zpow,← zpow_mul]
    rw [show (k * -k : ℤ) = -(k*k) by ring, ← unitExp_zpow]
    rw [show c.correction (u,v)-(k : ℝ)*d.correction (u,v) =
        c.correction (u,v)+((-k : ℤ) : ℝ)*d.correction (u,v) by push_cast; ring,
        unitExp_add]
    rw [show f-k*k = f + -(k*k) by ring, zpow_add v f (-(k*k))]
    simpa only [mul_assoc] using (shuffle (u^(1:ℤ)) (v^f)
      (unitExp (c.correction (u,v))) (v^(-(k*k)))
      (unitExp (((-k : ℤ) : ℝ)*d.correction (u,v))))

abbrev PlusComplement (U : Set Torus) (h : ∀ b, meridional b ∉ U) :=
  Glued (plusCut U (plusAvoid U h)) fillingInclusion

abbrev MeridionalComplement (U : Set Torus) (h : ∀ b, meridional b ∉ U) :=
  Glued (meridionalCut U (plusAvoid U h)) fillingInclusion

def filledComplementHomeo (U : Set Torus) (h : ∀ b, meridional b ∉ U) :
    PlusComplement U h ≃ₜ MeridionalComplement U h :=
  changeGluingBetween _ _ _ (cutHomeo twist U) (twist_plusCut U (plusAvoid U h))

def transportedBoundary {U : Set Torus} (h : ∀ b, meridional b ∉ U)
    (K : Boundary → Cut U) (x : Boundary) : MeridionalComplement U h :=
  Quot.mk _ (.inl (cutHomeo twist U (K x)))

/-- Global character transport through the actual filling quotient,
    not merely a matrix identity. The resulting continuous function
    on the meridionally restored, twisted complement has exactly the
    new meridian/longitude exponents on the transported black tube.

    Initial boundary-character hypotheses must be proved geometrically
    for the intended link; this theorem does not assume the conclusion. -/
theorem global_transport (U : Set Torus) (h : ∀ b, meridional b ∉ U)
    (F : Cut U → Circle) (hF : Continuous F) (K : Boundary → Cut U) (f k : ℤ)
    (red : BoundaryCharacter (F ∘ oldRedCut U h) 0 k)
    (black : BoundaryCharacter (F ∘ K) 1 f)
    (redOnBlack : BoundaryCharacter (redAngle ∘ K) 0 k) :
    ∃ G : MeridionalComplement U h → Circle, Continuous G ∧
      Nonempty (BoundaryCharacter (G ∘ transportedBoundary h K) 1 (f-k*k)) := by
  obtain ⟨g,hg,he⟩ := extend_zero_meridian (corrected_red h F k red)
  let c : PlusComplement U h → Circle :=
    gluedCharacter _ _ (corrected F k) g (fun b => (he b).symm)
  have hc : Continuous c := gluedCharacter_continuous _ _ _ _ _
    (corrected_continuous F k hF) hg
  let H := filledComplementHomeo U h
  let G := c ∘ H.symm
  refine ⟨G,hc.comp H.symm.continuous,?_⟩
  have heq : G ∘ transportedBoundary h K = corrected F k ∘ K := by
    funext x
    change c (H.symm (H (Quot.mk _ (.inl (K x))))) = corrected F k (K x)
    rw [H.symm_apply_apply]
    rfl
  rw [heq]
  exact ⟨corrected_black F K f k black redOnBlack⟩

/-- In the resulting character, the zero-degree longitude is shifted
    by +k² meridians relative to the old preferred longitude. -/
theorem preferred_shift {F G : Boundary → Circle} (f k : ℤ)
    (old : BoundaryCharacter F 1 f) (new : BoundaryCharacter G 1 (f-k*k))
    (p : ℤ) (h : increment (slopeLift old p 1) = 0) :
    increment (slopeLift new (p+k*k) 1) = 0 := by
  have hp := (preferred_longitude old p).mp h
  apply (preferred_longitude new (p+k*k)).mpr
  rw [hp]
  ring

#print axioms slope_degree
#print axioms slope_degree_any
#print axioms preferred_longitude
#print axioms fillingInclusion_closedEmbedding
#print axioms extend_phase
#print axioms extend_zero_meridian
#print axioms gluedCharacter_continuous
#print axioms plus_as_meridional
#print axioms corrected_red
#print axioms corrected_black
#print axioms filledComplementHomeo
#print axioms global_transport
#print axioms preferred_shift
end KnotGeometry.GlobalFraming
