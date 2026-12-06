import KnotGeometry.ActualFillingCollar
import KnotGeometry.BoundaryDegree

/-! Any compact family of loops in the actual punctured normal tube can
be inflated radially to its boundary without crossing the core. A
boundary-character formula therefore holds on that family up to a
single continuous real phase. This reduces local intersection signs to
the winding of the nonzero normal coordinate, rather than an assumed
linking-number or reciprocity theorem. -/
noncomputable section
namespace KnotGeometry.PuncturedTubeCharacter
open Set GlobalFraming FramingCoordinates SolidTorusExtension
open ActualFillingCollar BoundaryDegree
open TubeBoundaryCharacter (homotopy_correction)

abbrev Punctured := {x : Torus // x.1.val≠0}

def angular (x : Punctured) : Boundary :=
  (unitFactor x.val.1.val x.property,x.val.2)

theorem angular_continuous : Continuous angular :=
  (continuous_unitFactor _
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun x : Punctured => x.property)).prodMk
    (continuous_snd.comp continuous_subtype_val)

theorem angular_angle (x : Punctured) : angle x.val=angular x := by
  apply Prod.ext
  · change (if h : x.val.1.val=0 then 1 else unitFactor x.val.1.val h)=_
    rw [dif_neg x.property]
    rfl
  · rfl

def boundaryPoint (b : Boundary) : Punctured :=
  ⟨fillingInclusion b,by
    intro he
    have hh := circleNorm b.1
    change b.1.val=0 at he
    rw [he,norm_zero] at hh
    norm_num at hh⟩

theorem boundaryPoint_continuous : Continuous boundaryPoint :=
  fillingInclusion_continuous.subtype_mk _

def inflateRadius (t : Interval) (x : Punctured) : ℝ :=
  (1-t.val)*‖x.val.1.val‖+t.val

theorem inflateRadius_pos (t : Interval) (x : Punctured) :
    0 < inflateRadius t x := by
  have hn : 0<‖x.val.1.val‖ := norm_pos_iff.mpr x.property
  by_cases ht : t.val=1
  · simp [inflateRadius,ht]
  · have h : 0<1-t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    exact add_pos_of_pos_of_nonneg (mul_pos h hn) t.property.1

theorem inflateRadius_le (t : Interval) (x : Punctured) :
    inflateRadius t x≤1 := by
  have h := mul_le_mul_of_nonneg_left (diskNorm x.val.1) (sub_nonneg.mpr t.property.2)
  unfold inflateRadius
  linarith

theorem inflateRadius_continuous :
    Continuous (fun p : Interval × Punctured => inflateRadius p.1 p.2) := by
  have h : Continuous (fun p : Interval × Punctured => ‖p.2.val.1.val‖) :=
    (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))).norm
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h).add
    (continuous_subtype_val.comp continuous_fst)

def inflate (t : Interval) (x : Punctured) : Punctured :=
  ⟨atRadius (angular x) (inflateRadius t x) (inflateRadius_pos t x).le (inflateRadius_le t x),
    by
      intro he
      have hh := atRadius_norm (angular x) (inflateRadius t x)
        (inflateRadius_pos t x).le (inflateRadius_le t x)
      rw [he,norm_zero] at hh
      exact (inflateRadius_pos t x).ne' hh.symm⟩

theorem inflate_continuous : Continuous (fun p : Interval × Punctured => inflate p.1 p.2) := by
  have ha := angular_continuous.comp (continuous_snd : Continuous (fun p : Interval × Punctured => p.2))
  have hr := inflateRadius_continuous
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (hr.smul (continuous_subtype_val.comp ha.fst)).subtype_mk _
  · exact ha.snd

theorem inflate_zero (x : Punctured) : inflate lo x=x := by
  apply Subtype.ext
  have he : inflateRadius lo x=‖x.val.1.val‖ := by simp [inflateRadius,lo]
  change atRadius (angular x) (inflateRadius lo x) (inflateRadius_pos lo x).le (inflateRadius_le lo x)=x.val
  rw [← angular_angle x]
  simp only [he]
  exact atRadius_recover x.val (norm_pos_iff.mpr x.property)

theorem inflate_one (x : Punctured) : inflate hi x=boundaryPoint (angular x) := by
  apply Subtype.ext
  have he : inflateRadius hi x=1 := by simp [inflateRadius,hi]
  change atRadius (angular x) (inflateRadius hi x) (inflateRadius_pos hi x).le (inflateRadius_le hi x)=fillingInclusion (angular x)
  simp only [he]
  exact atRadius_one _

/-- On any compact family, the punctured-tube character equals its
two boundary powers times a continuous, single-valued real correction.
In particular, winding around an actual transverse disk can be
computed from the angular normal coordinate. -/
theorem compact_family_character {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : Punctured → Circle) (hF : Continuous F)
    {k l : ℤ} (c : BoundaryCharacter (F ∘ boundaryPoint) k l)
    (g : X → Punctured) (hg : Continuous g) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x,
      F (g x)=(angular (g x)).1^k*(angular (g x)).2^l*unitExp (a x) := by
  let H (p : Interval × X) := F (inflate p.1 (g p.2))
  have hH : Continuous H :=
    hF.comp (inflate_continuous.comp (continuous_fst.prodMk (hg.comp continuous_snd)))
  obtain ⟨a,ha,he⟩ := homotopy_correction H hH
  refine ⟨fun x => c.correction (angular (g x))-a x,
    (c.continuous_correction.comp (angular_continuous.comp hg)).sub ha,?_⟩
  intro x
  have hx := he x
  change F (inflate hi (g x))=F (inflate lo (g x))*unitExp (a x) at hx
  rw [inflate_one,inflate_zero] at hx
  have hc := c.formula (angular (g x))
  change F (boundaryPoint (angular (g x)))=_ at hc
  rw [hc] at hx
  have hneg : unitExp (-a x)=(unitExp (a x))⁻¹ := by
    rw [show -a x=((-1:ℤ):ℝ)*a x by push_cast; ring,unitExp_zpow,zpow_neg_one]
  change F (g x)=(angular (g x)).1^k*(angular (g x)).2^l*unitExp (c.correction (angular (g x))-a x)
  rw [sub_eq_add_neg,unitExp_add,hneg,← mul_assoc, hx,mul_assoc,mul_inv_cancel, mul_one]

/-- If the longitude of the compact family already has a continuous
real angle and the meridional exponent is 1, the character differs from
the normal angle by a continuous real correction. -/
theorem normal_family_character {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : Punctured → Circle) (hF : Continuous F)
    {l : ℤ} (c : BoundaryCharacter (F ∘ boundaryPoint) 1 l)
    (g : X → Punctured) (hg : Continuous g)
    (b : X → ℝ) (hb : Continuous b)
    (hangle : ∀ x, (angular (g x)).2=unitExp (b x)) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x,
      F (g x)=(angular (g x)).1*unitExp (a x) := by
  obtain ⟨a,ha,he⟩ := compact_family_character F hF c g hg
  refine ⟨fun x => (l:ℝ)*b x+a x,(continuous_const.mul hb).add ha,?_⟩
  intro x
  rw [he x,zpow_one,hangle,unitExp_add,unitExp_zpow,mul_assoc]

#print axioms angular_continuous
#print axioms boundaryPoint_continuous
#print axioms inflate_continuous
#print axioms inflate_zero
#print axioms inflate_one
#print axioms compact_family_character
#print axioms normal_family_character
end KnotGeometry.PuncturedTubeCharacter
