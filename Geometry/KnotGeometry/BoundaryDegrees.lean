import KnotGeometry.TubeBoundaryCharacter
import Mathlib.Topology.Maps.Basic

/-!
Every continuous circle character on an actual boundary torus has
integral meridian and longitude exponents and a continuous real
correction. The proof lifts its pullback to the compact square,
removes the two constant integral seam differences, and descends
through the quotient square. This makes longitude normalization a
consequence of the measured meridian degree, not an additional
choice of phase correction.
-/
noncomputable section
namespace KnotGeometry.BoundaryDegrees
open Set GlobalFraming FramingWinding FramingCoordinates
open TubeBoundaryCharacter
set_option maxHeartbeats 4000000

def startI : I := ⟨0,by norm_num⟩
def endI : I := ⟨1,by norm_num⟩

def clamp (t : ℝ) : I :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clamp_of_mem (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (clamp t).val=t := by
  change max 0 (min 1 t)=t
  rw [min_eq_right ht.2,max_eq_right ht.1]

def circleParam (t : I) : Circle := unitExp (2*Real.pi*t.val)

theorem circleParam_continuous : Continuous circleParam :=
  unitExp_continuous.comp (continuous_const.mul continuous_subtype_val)

theorem circleParam_start : circleParam startI=1 := by
  simp [circleParam,startI,unitExp]

theorem circleParam_end : circleParam endI=1 := by
  simp [circleParam,endI,unitExp,Circle.exp_two_pi]

theorem circleParam_surjective : Function.Surjective circleParam := by
  intro w
  obtain ⟨t,ht,he⟩ := AddCircle.eq_coe_Ico (param.symm w)
  have hw : param (t:AddCircle (1:ℝ))=w := by rw [he,param.apply_symm_apply]
  refine ⟨⟨t,ht.1,ht.2.le⟩,?_⟩
  exact (param_value t).symm.trans hw

theorem interval_fibre {s t : I} (h : circleParam s=circleParam t) :
    s=t ∨ (s=startI ∧ t=endI) ∨ (s=endI ∧ t=startI) := by
  have hh : (s.val:AddCircle (1:ℝ))=(t.val:AddCircle (1:ℝ)) := by
    apply param.injective
    rw [param_value,param_value]
    exact h
  rcases lt_or_eq_of_le s.property.2 with hs|hs
  · rcases lt_or_eq_of_le t.property.2 with ht|ht
    · left
      apply Subtype.ext
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show s.val∈Ico (0:ℝ) (0+1) by simpa using And.intro s.property.1 hs)
        (show t.val∈Ico (0:ℝ) (0+1) by simpa using And.intro t.property.1 ht)).mp hh
    · have he : t=endI := Subtype.ext ht
      subst t
      right; left
      refine ⟨Subtype.ext ?_,rfl⟩
      change (s.val:AddCircle (1:ℝ))=((1:ℝ):AddCircle (1:ℝ)) at hh
      rw [AddCircle.coe_period] at hh
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show s.val∈Ico (0:ℝ) (0+1) by simpa using And.intro s.property.1 hs)
        (by norm_num : (0:ℝ)∈Ico 0 (0+1))).mp (by simpa using hh)
  · have he : s=endI := Subtype.ext hs
    subst s
    rcases lt_or_eq_of_le t.property.2 with ht|ht
    · right; right
      refine ⟨rfl,Subtype.ext ?_⟩
      change ((1:ℝ):AddCircle (1:ℝ))=(t.val:AddCircle (1:ℝ)) at hh
      rw [AddCircle.coe_period] at hh
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show t.val∈Ico (0:ℝ) (0+1) by simpa using And.intro t.property.1 ht)
        (by norm_num : (0:ℝ)∈Ico 0 (0+1))).mp (by simpa using hh.symm)
    · left
      exact Subtype.ext ht.symm

def squareParam (x : I × I) : Boundary := (circleParam x.1,circleParam x.2)

theorem squareParam_continuous : Continuous squareParam :=
  (circleParam_continuous.comp continuous_fst).prodMk (circleParam_continuous.comp continuous_snd)

theorem squareParam_surjective : Function.Surjective squareParam := by
  rintro ⟨u,v⟩
  obtain ⟨s,rfl⟩ := circleParam_surjective u
  obtain ⟨t,rfl⟩ := circleParam_surjective v
  exact ⟨(s,t),rfl⟩

def scaleI (u t : I) : I :=
  ⟨u.val*t.val,mul_nonneg u.property.1 t.property.1,
    by
      have h := mul_le_mul u.property.2 t.property.2 t.property.1 zero_le_one
      simpa using h⟩

theorem scaleI_continuous : Continuous (fun x : I × I => scaleI x.1 x.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem scaleI_start (t : I) : scaleI startI t=startI := by
  apply Subtype.ext
  change 0*t.val=0
  ring

theorem scaleI_end (t : I) : scaleI endI t=t := by
  apply Subtype.ext
  change 1*t.val=t.val
  ring

theorem squareLift (F : Boundary → Circle) (hF : Continuous F) :
    ∃ a : I × I → ℝ, Continuous a ∧ ∀ x, unitExp (a x)=F (squareParam x) := by
  let H : I × (I × I) → Circle :=
    fun p => F (squareParam (scaleI p.1 p.2.1,scaleI p.1 p.2.2))
  have hs : Continuous (fun p : I × (I × I) => scaleI p.1 p.2.1) :=
    scaleI_continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  have ht : Continuous (fun p : I × (I × I) => scaleI p.1 p.2.2) :=
    scaleI_continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  have hH : Continuous H := hF.comp (squareParam_continuous.comp (hs.prodMk ht))
  obtain ⟨b,hb,he⟩ := homotopy_correction H hH
  let c := Complex.arg ((F (1,1)):ℂ)
  have hc : unitExp c=F (1,1) := Circle.exp_arg _
  refine ⟨fun x => c+b x,continuous_const.add hb,?_⟩
  intro x
  have hx := he x
  change F (squareParam (scaleI endI x.1,scaleI endI x.2)) =
    F (squareParam (scaleI startI x.1,scaleI startI x.2))*unitExp (b x) at hx
  rw [scaleI_start,scaleI_start,scaleI_end,scaleI_end] at hx
  change F (squareParam x)=F (circleParam startI,circleParam startI)*unitExp (b x) at hx
  rw [circleParam_start] at hx
  rw [unitExp_add,hc,← hx]

/-- A continuous real function with integral values on the unit
interval is constant. -/
theorem integer_constant (f : I → ℝ) (hf : Continuous f)
    (hi : ∀ t : I, ∃ k : ℤ,f t=(k:ℝ)) (s : I) :
    f s=f startI := by
  let g : ℝ → ℝ := fun t => f (clamp (t*s.val))
  have hg : Continuous g := hf.comp (clamp_continuous.comp (continuous_id.mul continuous_const))
  have h := integer_endpoints g hg.continuousOn (fun t _ => hi (clamp (t*s.val)))
  have hs : clamp (1*s.val)=s := by
    apply Subtype.ext
    rw [one_mul,clamp_of_mem _ s.property]
  have h0 : clamp (0*s.val)=startI := by
    apply Subtype.ext
    rw [zero_mul,clamp_of_mem _ (by norm_num)]
    rfl
  change f (clamp (0*s.val))=f (clamp (1*s.val)) at h
  rw [h0,hs] at h
  exact h.symm

theorem integral_seam {a : I × I → ℝ} {F : Boundary → Circle}
    (h : ∀ x,unitExp (a x)=F (squareParam x))
    (s : I) :
    (∃ k : ℤ, (a (endI,s)-a (startI,s))/(2*Real.pi)=(k:ℝ)) ∧
    (∃ k : ℤ, (a (s,endI)-a (s,startI))/(2*Real.pi)=(k:ℝ)) := by
  have h₁ : unitExp (a (endI,s))=unitExp (a (startI,s)) := by
    rw [h,h]
    simp [squareParam,circleParam_end,circleParam_start]
  have h₂ : unitExp (a (s,endI))=unitExp (a (s,startI)) := by
    rw [h,h]
    simp [squareParam,circleParam_end,circleParam_start]
  constructor
  · obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h₁
    refine ⟨k,?_⟩
    rw [hk]
    field_simp [Real.pi_ne_zero] <;> ring
  · obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp h₂
    refine ⟨k,?_⟩
    rw [hk]
    field_simp [Real.pi_ne_zero] <;> ring

theorem seam_constants {a : I × I → ℝ} {F : Boundary → Circle}
    (ha : Continuous a) (h : ∀ x,unitExp (a x)=F (squareParam x)) :
    ∃ p q : ℤ,
      (∀ s : I, a (endI,s)-a (startI,s)=(p:ℝ)*(2*Real.pi)) ∧
      (∀ s : I, a (s,endI)-a (s,startI)=(q:ℝ)*(2*Real.pi)) := by
  let d : I → ℝ := fun s => (a (endI,s)-a (startI,s))/(2*Real.pi)
  let e : I → ℝ := fun s => (a (s,endI)-a (s,startI))/(2*Real.pi)
  have hd : Continuous d := ((ha.comp (continuous_const.prodMk continuous_id)).sub
    (ha.comp (continuous_const.prodMk continuous_id))).div_const _
  have he : Continuous e := ((ha.comp (continuous_id.prodMk continuous_const)).sub
    (ha.comp (continuous_id.prodMk continuous_const))).div_const _
  obtain ⟨p,hp⟩ := (integral_seam h startI).1
  obtain ⟨q,hq⟩ := (integral_seam h startI).2
  refine ⟨p,q,?_,?_⟩
  · intro s
    have hh := integer_constant d hd (fun t => (integral_seam h t).1) s
    change d startI=(p:ℝ) at hp
    rw [hp] at hh
    exact (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hh
  · intro s
    have hh := integer_constant e he (fun t => (integral_seam h t).2) s
    change e startI=(q:ℝ) at hq
    rw [hq] at hh
    exact (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hh

/-- Descend a continuous real function on the square when both
opposite boundary edges have matching values. -/
theorem square_descend (a : I × I → ℝ) (ha : Continuous a)
    (h₁ : ∀ s,a (startI,s)=a (endI,s))
    (h₂ : ∀ s,a (s,startI)=a (s,endI)) :
    ∃ b : Boundary → ℝ,Continuous b ∧ ∀ x,b (squareParam x)=a x := by
  have he : ∀ x y, squareParam x=squareParam y → a x=a y := by
    rintro ⟨s,t⟩ ⟨u,v⟩ h
    have hsu := interval_fibre (congrArg Prod.fst h)
    have htv := interval_fibre (congrArg Prod.snd h)
    have hleft : a (s,t)=a (u,t) := by
      rcases hsu with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact h₁ t
      · exact (h₁ t).symm
    have hright : a (u,t)=a (u,v) := by
      rcases htv with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact h₂ u
      · exact (h₂ u).symm
    exact hleft.trans hright
  let b : Boundary → ℝ := fun w => a (Classical.choose (squareParam_surjective w))
  have hb : ∀ x,b (squareParam x)=a x := fun x =>
    he _ _ (Classical.choose_spec (squareParam_surjective (squareParam x)))
  have hq := squareParam_continuous.isClosedMap.isQuotientMap
    squareParam_continuous squareParam_surjective
  refine ⟨b,hq.continuous_iff.mpr ?_,hb⟩
  have hh : b ∘ squareParam=a := funext hb
  rw [hh]
  exact ha

/-- Complete integral character classification of continuous circle
maps on the actual torus. No winding formula is assumed. -/
theorem character_exists (F : Boundary → Circle) (hF : Continuous F) :
    ∃ p q : ℤ,Nonempty (BoundaryCharacter F p q) := by
  obtain ⟨a,ha,hh⟩ := squareLift F hF
  obtain ⟨p,q,hp,hq⟩ := seam_constants ha hh
  let g : I × I → ℝ := fun x => a x-((p:ℝ)*(2*Real.pi*x.1.val)+(q:ℝ)*(2*Real.pi*x.2.val))
  have hg : Continuous g := by
    unfold g
    apply ha.sub
    exact (continuous_const.mul (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).add
      (continuous_const.mul (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have h₁ (s : I) : g (startI,s)=g (endI,s) := by
    change a (startI,s)-((p:ℝ)*(2*Real.pi*0)+(q:ℝ)*(2*Real.pi*s.val)) =
      a (endI,s)-((p:ℝ)*(2*Real.pi*1)+(q:ℝ)*(2*Real.pi*s.val))
    have h := hp s
    linear_combination -h
  have h₂ (s : I) : g (s,startI)=g (s,endI) := by
    change a (s,startI)-((p:ℝ)*(2*Real.pi*s.val)+(q:ℝ)*(2*Real.pi*0)) =
      a (s,endI)-((p:ℝ)*(2*Real.pi*s.val)+(q:ℝ)*(2*Real.pi*1))
    have h := hq s
    linear_combination -h
  obtain ⟨b,hb,hb'⟩ := square_descend g hg h₁ h₂
  refine ⟨p,q,⟨⟨b,hb,?_⟩⟩⟩
  intro w
  obtain ⟨x,rfl⟩ := squareParam_surjective w
  rw [hb',← hh]
  change unitExp (a x)=(unitExp (2*Real.pi*x.1.val))^p*
    (unitExp (2*Real.pi*x.2.val))^q*unitExp (g x)
  rw [← unitExp_zpow,← unitExp_zpow,← unitExp_add,← unitExp_add]
  congr 1
  unfold g
  ring

theorem character_exponents_unique {F : Boundary → Circle} {p q r s : ℤ}
    (A : BoundaryCharacter F p q) (B : BoundaryCharacter F r s) : p=r ∧ q=s := by
  have hm := (slope_degree_any A 1 0 (slopeLift B 1 0)).symm.trans (slope_degree B 1 0)
  have hl := (slope_degree_any A 0 1 (slopeLift B 0 1)).symm.trans (slope_degree B 0 1)
  simp at hm hl
  exact ⟨by exact_mod_cast hm,by exact_mod_cast hl⟩

def shear (n : ℤ) (w : Boundary) : Boundary := (w.2^n*w.1,w.2)

theorem shear_character {F : Boundary → Circle} {p q : ℤ}
    (A : BoundaryCharacter F p q) (n : ℤ) :
    Nonempty (BoundaryCharacter (F ∘ shear n) p (q+n*p)) := by
  refine ⟨⟨A.correction ∘ shear n,A.continuous_correction.comp ?_,?_⟩⟩
  · exact ((continuous_snd.zpow n).mul continuous_fst).prodMk continuous_snd
  · rintro ⟨u,v⟩
    change F (v^n*u,v)=u^p*v^(q+n*p)*unitExp (A.correction (v^n*u,v))
    rw [A.formula]
    change (v^n*u)^p*v^q*unitExp (A.correction (v^n*u,v))=_
    rw [mul_zpow,← zpow_mul,zpow_add]
    simp only [mul_assoc,mul_left_comm,mul_comm]

/-- Given any genuine normalized meridian character, the unique
zero-longitudinal-degree integral reframe exists. The frame change
is the actual torus shear, not a renaming of a numerical label. -/
theorem normalize_character {F : Boundary → Circle} (q : ℤ)
    (A : BoundaryCharacter F 1 q) :
    Nonempty (BoundaryCharacter (F ∘ shear (-q)) 1 0) := by
  simpa using shear_character A (-q)

#print axioms squareLift
#print axioms interval_fibre
#print axioms integer_constant
#print axioms seam_constants
#print axioms square_descend
#print axioms character_exists
#print axioms character_exponents_unique
#print axioms shear_character
#print axioms normalize_character
end KnotGeometry.BoundaryDegrees
