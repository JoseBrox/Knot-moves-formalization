import KnotGeometry.TubeBoundaryCharacter
import Mathlib.Topology.Maps.Basic

/-!
Every continuous circle-valued map on the genuine boundary torus
has a pair of integral degrees and a continuous real correction.
The proof lifts the map on the closed unit square using its radial
contraction, proves both seam increments constant, and descends the
periodic remainder through the compact square quotient. This reduces
the geometric normalization problem to winding along two actual
peripheral loops.
-/
noncomputable section
namespace KnotGeometry.BoundaryDegree
open Set GlobalFraming FramingWinding FramingCoordinates
open TubeBoundaryCharacter (homotopy_correction)

abbrev Interval := ↥(Icc (0:ℝ) 1)
def lo : Interval := ⟨0,by norm_num⟩
def hi : Interval := ⟨1,by norm_num⟩
def clamp (t : ℝ) : Interval :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp := by
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

theorem clamp_mem (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (clamp t).val=t := by
  change max 0 (min 1 t)=t
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem clamp_lo : clamp 0=lo := by apply Subtype.ext; norm_num [clamp,lo]
theorem clamp_hi : clamp 1=hi := by apply Subtype.ext; norm_num [clamp,hi]

def turn (t : Interval) : Circle := unitExp (2*Real.pi*t.val)

theorem turn_continuous : Continuous turn :=
  unitExp_continuous.comp (continuous_const.mul continuous_subtype_val)

theorem turn_lo : turn lo=1 := by simp [turn,lo,unitExp]
theorem turn_hi : turn hi=1 := by simp [turn,hi,unitExp]

theorem turn_surjective : Function.Surjective turn := by
  intro w
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (TubeBoundaryCharacter.param.symm w)
  refine ⟨⟨s,hs.1,hs.2.le⟩,?_⟩
  change Circle.exp (2*Real.pi*s)=w
  rw [← TubeBoundaryCharacter.param_value,he,Homeomorph.apply_symm_apply]

/-- The only nontrivial identifications in the interval-to-circle
quotient are the two endpoints. -/
theorem turn_fibre (s t : Interval) (h : turn s=turn t) :
    s=t ∨ (s=lo ∧ t=hi) ∨ (s=hi ∧ t=lo) := by
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  change 2*Real.pi*s.val=2*Real.pi*t.val+(n:ℝ)*(2*Real.pi) at hn
  have he : s.val-t.val=(n:ℝ) := by
    have hh : (2*Real.pi)*(s.val-t.val-(n:ℝ))=0 := by linear_combination hn
    rcases mul_eq_zero.mp hh with hh|hh
    · exact False.elim ((by positivity : 2*Real.pi≠0) hh)
    · linarith
  have hmin : (-1:ℝ)≤(n:ℝ) := by linarith [s.property.1,t.property.2]
  have hmax : (n:ℝ)≤1 := by linarith [s.property.2,t.property.1]
  have hmin' : (-1:ℤ)≤n := by exact_mod_cast hmin
  have hmax' : n≤1 := by exact_mod_cast hmax
  have hn' : n=0 ∨ n = -1 ∨ n=1 := by omega
  rcases hn' with h|h|h
  · left
    apply Subtype.ext
    rw [h] at he
    push_cast at he
    linarith
  · right; left
    rw [h] at he
    push_cast at he
    exact ⟨Subtype.ext (by change s.val=0; linarith [s.property.1,t.property.2]),
      Subtype.ext (by change t.val=1; linarith [s.property.1,t.property.2])⟩
  · right; right
    rw [h] at he
    push_cast at he
    exact ⟨Subtype.ext (by change s.val=1; linarith [s.property.2,t.property.1]),
      Subtype.ext (by change t.val=0; linarith [s.property.2,t.property.1])⟩

/-- A continuous integer-valued function on the closed interval has
the same value at every point. -/
theorem integer_constant (f : Interval → ℝ) (hf : Continuous f)
    (h : ∀ t, ∃ n : ℤ, f t=(n:ℝ)) (x : Interval) : f x=f lo := by
  let g (t : ℝ) := f (clamp (t*x.val))
  have hg : Continuous g := hf.comp (clamp_continuous.comp (continuous_id.mul continuous_const))
  have he := integer_endpoints g hg.continuousOn (fun t _ => h (clamp (t*x.val)))
  have h0 : clamp (0*x.val)=lo := by rw [zero_mul,clamp_lo]
  have h1 : clamp (1*x.val)=x := by
    rw [one_mul]
    exact Subtype.ext (clamp_mem x.val x.property)
  change f (clamp (0*x.val))=f (clamp (1*x.val)) at he
  rw [h0,h1] at he
  exact he.symm

def squareParam (p : Interval × Interval) : Boundary := (turn p.1,turn p.2)

theorem squareParam_continuous : Continuous squareParam :=
  (turn_continuous.comp continuous_fst).prodMk (turn_continuous.comp continuous_snd)

theorem squareParam_surjective : Function.Surjective squareParam := by
  rintro ⟨u,v⟩
  obtain ⟨s,hs⟩ := turn_surjective u
  obtain ⟨t,ht⟩ := turn_surjective v
  exact ⟨(s,t),Prod.ext hs ht⟩

theorem squareParam_quotient : Topology.IsQuotientMap squareParam :=
  squareParam_continuous.isClosedMap.isQuotientMap squareParam_continuous squareParam_surjective

def intervalScale (t s : Interval) : Interval :=
  ⟨t.val*s.val,mul_nonneg t.property.1 s.property.1,
    by simpa only [one_mul] using mul_le_mul t.property.2 s.property.2 s.property.1 zero_le_one⟩

theorem intervalScale_joint : Continuous (fun p : Interval × Interval => intervalScale p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem intervalScale_lo (s : Interval) : intervalScale lo s=lo := by
  apply Subtype.ext
  change 0*s.val=0
  ring

theorem intervalScale_hi (s : Interval) : intervalScale hi s=s := by
  apply Subtype.ext
  change 1*s.val=s.val
  ring

theorem square_lift (F : Boundary → Circle) (hF : Continuous F) :
    ∃ a : Interval × Interval → ℝ, Continuous a ∧
      ∀ p, unitExp (a p)=F (squareParam p) := by
  let H (p : Interval × (Interval × Interval)) :=
    F (squareParam (intervalScale p.1 p.2.1,intervalScale p.1 p.2.2))
  have hH : Continuous H := hF.comp (squareParam_continuous.comp
    ((intervalScale_joint.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (intervalScale_joint.comp (continuous_fst.prodMk continuous_snd.snd))))
  obtain ⟨a,ha,he⟩ := homotopy_correction H hH
  let c := Complex.arg (F (1,1):ℂ)
  refine ⟨fun p => c+a p,continuous_const.add ha,?_⟩
  intro p
  have hh := he p
  change H (hi,p)=H (lo,p)*unitExp (a p) at hh
  unfold H at hh
  rw [intervalScale_hi,intervalScale_hi,intervalScale_lo,intervalScale_lo] at hh
  have hzero : squareParam (lo,lo)=(1,1) := Prod.ext turn_lo turn_lo
  rw [hzero] at hh
  rw [unitExp_add,hh]
  congr 1
  exact Circle.exp_arg _

def seamX (a : Interval × Interval → ℝ) (v : Interval) : ℝ :=
  (a (hi,v)-a (lo,v))/(2*Real.pi)

def seamY (a : Interval × Interval → ℝ) (u : Interval) : ℝ :=
  (a (u,hi)-a (u,lo))/(2*Real.pi)

theorem seamX_continuous (a : Interval × Interval → ℝ) (ha : Continuous a) :
    Continuous (seamX a) :=
  ((ha.comp (continuous_const.prodMk continuous_id)).sub
    (ha.comp (continuous_const.prodMk continuous_id))).div_const _

theorem seamY_continuous (a : Interval × Interval → ℝ) (ha : Continuous a) :
    Continuous (seamY a) :=
  ((ha.comp (continuous_id.prodMk continuous_const)).sub
    (ha.comp (continuous_id.prodMk continuous_const))).div_const _

theorem seamX_integer {F : Boundary → Circle} (a : Interval × Interval → ℝ)
    (he : ∀ p, unitExp (a p)=F (squareParam p)) (v : Interval) :
    ∃ n : ℤ, seamX a v=(n:ℝ) := by
  have h : unitExp (a (hi,v))=unitExp (a (lo,v)) := by
    rw [he,he]
    change F (turn hi,turn v)=F (turn lo,turn v)
    rw [turn_hi,turn_lo]
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  refine ⟨n,?_⟩
  unfold seamX
  rw [hn]
  field_simp [Real.pi_ne_zero] <;> ring

theorem seamY_integer {F : Boundary → Circle} (a : Interval × Interval → ℝ)
    (he : ∀ p, unitExp (a p)=F (squareParam p)) (u : Interval) :
    ∃ n : ℤ, seamY a u=(n:ℝ) := by
  have h : unitExp (a (u,hi))=unitExp (a (u,lo)) := by
    rw [he,he]
    change F (turn u,turn hi)=F (turn u,turn lo)
    rw [turn_hi,turn_lo]
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  refine ⟨n,?_⟩
  unfold seamY
  rw [hn]
  field_simp [Real.pi_ne_zero] <;> ring

def periodicPart (a : Interval × Interval → ℝ) (k l : ℤ) (p : Interval × Interval) : ℝ :=
  a p-(k:ℝ)*(2*Real.pi*p.1.val)-(l:ℝ)*(2*Real.pi*p.2.val)

theorem periodicPart_continuous (a : Interval × Interval → ℝ) (ha : Continuous a) (k l : ℤ) :
    Continuous (periodicPart a k l) := by
  unfold periodicPart
  exact (ha.sub (continuous_const.mul (continuous_const.mul
    (continuous_subtype_val.comp continuous_fst)))).sub
      (continuous_const.mul (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

theorem periodicPart_x (a : Interval × Interval → ℝ) (k l : ℤ)
    (h : ∀ v, seamX a v=(k:ℝ)) (v : Interval) :
    periodicPart a k l (hi,v)=periodicPart a k l (lo,v) := by
  have he := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp (h v)
  change a (hi,v)-a (lo,v)=(k:ℝ)*(2*Real.pi) at he
  change a (hi,v)-(k:ℝ)*(2*Real.pi*1)-(l:ℝ)*(2*Real.pi*v.val)=
    a (lo,v)-(k:ℝ)*(2*Real.pi*0)-(l:ℝ)*(2*Real.pi*v.val)
  linarith

theorem periodicPart_y (a : Interval × Interval → ℝ) (k l : ℤ)
    (h : ∀ u, seamY a u=(l:ℝ)) (u : Interval) :
    periodicPart a k l (u,hi)=periodicPart a k l (u,lo) := by
  have he := (div_eq_iff (by positivity : 2*Real.pi≠0)).mp (h u)
  change a (u,hi)-a (u,lo)=(l:ℝ)*(2*Real.pi) at he
  change a (u,hi)-(k:ℝ)*(2*Real.pi*u.val)-(l:ℝ)*(2*Real.pi*1)=
    a (u,lo)-(k:ℝ)*(2*Real.pi*u.val)-(l:ℝ)*(2*Real.pi*0)
  linarith

/-- Any periodic real function on the square descends continuously to
the genuine product of circles. -/
theorem descend (f : Interval × Interval → ℝ) (hf : Continuous f)
    (hx : ∀ v, f (hi,v)=f (lo,v)) (hy : ∀ u, f (u,hi)=f (u,lo)) :
    ∃ g : Boundary → ℝ, Continuous g ∧ ∀ p, g (squareParam p)=f p := by
  have hx' (u v t : Interval) (h : turn u=turn v) : f (u,t)=f (v,t) := by
    rcases turn_fibre u v h with h|⟨h,h'⟩|⟨h,h'⟩
    · rw [h]
    · rw [h,h',hx]
    · rw [h,h',hx]
  have hy' (u v t : Interval) (h : turn u=turn v) : f (t,u)=f (t,v) := by
    rcases turn_fibre u v h with h|⟨h,h'⟩|⟨h,h'⟩
    · rw [h]
    · rw [h,h',hy]
    · rw [h,h',hy]
  have hc (p q : Interval × Interval) (h : squareParam p=squareParam q) : f p=f q := by
    rcases p with ⟨u,v⟩
    rcases q with ⟨s,t⟩
    have h1 : turn u=turn s := congrArg Prod.fst h
    have h2 : turn v=turn t := congrArg Prod.snd h
    exact (hx' u s v h1).trans (hy' v t s h2)
  let chooseParam (b : Boundary) := Classical.choose (squareParam_surjective b)
  have hcP (b : Boundary) : squareParam (chooseParam b)=b :=
    Classical.choose_spec (squareParam_surjective b)
  let g := f ∘ chooseParam
  have he (p : Interval × Interval) : g (squareParam p)=f p :=
    hc _ _ (hcP _)
  have hcomp : g ∘ squareParam=f := funext he
  refine ⟨g,?_,he⟩
  apply squareParam_quotient.continuous_iff.mpr
  rw [hcomp]
  exact hf

/-- Universal degree decomposition of any actual boundary character. -/
theorem boundary_character_exists (F : Boundary → Circle) (hF : Continuous F) :
    ∃ k l : ℤ, Nonempty (BoundaryCharacter F k l) := by
  obtain ⟨a,ha,he⟩ := square_lift F hF
  obtain ⟨k,hk⟩ := seamX_integer a he lo
  obtain ⟨l,hl⟩ := seamY_integer a he lo
  have hx : ∀ v, seamX a v=(k:ℝ) := fun v =>
    (integer_constant (seamX a) (seamX_continuous a ha) (seamX_integer a he) v).trans hk
  have hy : ∀ u, seamY a u=(l:ℝ) := fun u =>
    (integer_constant (seamY a) (seamY_continuous a ha) (seamY_integer a he) u).trans hl
  obtain ⟨g,hg,hge⟩ := descend (periodicPart a k l) (periodicPart_continuous a ha k l)
    (periodicPart_x a k l hx) (periodicPart_y a k l hy)
  refine ⟨k,l,⟨⟨g,hg,?_⟩⟩⟩
  intro b
  obtain ⟨p,rfl⟩ := squareParam_surjective b
  rw [hge,← he]
  change unitExp (a p)=(unitExp (2*Real.pi*p.1.val))^k*
    (unitExp (2*Real.pi*p.2.val))^l*unitExp (periodicPart a k l p)
  rw [← unitExp_zpow,← unitExp_zpow,← unitExp_add,← unitExp_add]
  congr 1
  unfold periodicPart
  ring

theorem character_unique {F : Boundary → Circle} {a b k l : ℤ}
    (c : BoundaryCharacter F a b) (d : BoundaryCharacter F k l) : a=k ∧ b=l := by
  have h1 := slope_degree_any c 1 0 (slopeLift d 1 0)
  have h2 := slope_degree_any c 0 1 (slopeLift d 0 1)
  rw [slope_degree] at h1 h2
  push_cast at h1 h2
  exact ⟨by exact_mod_cast (show (a:ℝ)=(k:ℝ) by linarith),
    by exact_mod_cast (show (b:ℝ)=(l:ℝ) by linarith)⟩

/-- If the meridian degree has been established independently, only
the integer longitude degree remains to be determined. -/
theorem normalized_character_exists (F : Boundary → Circle) (hF : Continuous F)
    (m : AngleLift (fun t => F (FramingCoordinates.slope 1 0 t))) (hm : increment m=1) :
    ∃ f : ℤ, Nonempty (BoundaryCharacter F 1 f) := by
  obtain ⟨k,l,⟨c⟩⟩ := boundary_character_exists F hF
  have h := slope_degree_any c 1 0 m
  rw [hm] at h
  have hk : k=1 := by exact_mod_cast (show (k:ℝ)=1 by simpa using h.symm)
  subst k
  exact ⟨l,⟨c⟩⟩

/-- Actual integral tube reparametrization changes the longitudinal
exponent by n times the meridional exponent. -/
def angularReframe (n : ℤ) (x : Boundary) : Boundary := (x.2^n*x.1,x.2)

theorem angularReframe_continuous (n : ℤ) : Continuous (angularReframe n) :=
  ((continuous_snd.zpow n).mul continuous_fst).prodMk continuous_snd

theorem angularReframe_boundary (n : ℤ) (x : Boundary) :
    rotation n (fillingInclusion x)=fillingInclusion (angularReframe n x) := rfl

def reframeCharacter {F : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (n : ℤ) :
    BoundaryCharacter (F ∘ angularReframe n) a (b+n*a) where
  correction := c.correction ∘ angularReframe n
  continuous_correction := c.continuous_correction.comp (angularReframe_continuous n)
  formula := by
    intro x
    change F (angularReframe n x)=x.1^a*x.2^(b+n*a)*unitExp (c.correction (angularReframe n x))
    rw [c.formula]
    change (x.2^n*x.1)^a*x.2^b*unitExp (c.correction (angularReframe n x))=_
    rw [mul_zpow,← zpow_mul,zpow_add]
    simp only [mul_assoc,mul_left_comm,mul_comm]

/-- The unique zero-longitude framing relative to a normalized
meridional character is the explicit integral twist -f. -/
theorem normalize_longitude {F : Boundary → Circle} {f : ℤ}
    (c : BoundaryCharacter F 1 f) :
    Nonempty (BoundaryCharacter (F ∘ angularReframe (-f)) 1 0) := by
  have h := reframeCharacter c (-f)
  simpa only [mul_one,add_neg_cancel] using (show Nonempty _ from ⟨h⟩)

#print axioms turn_fibre
#print axioms integer_constant
#print axioms squareParam_quotient
#print axioms square_lift
#print axioms descend
#print axioms boundary_character_exists
#print axioms character_unique
#print axioms normalized_character_exists
#print axioms angularReframe_boundary
#print axioms reframeCharacter
#print axioms normalize_longitude
end KnotGeometry.BoundaryDegree
