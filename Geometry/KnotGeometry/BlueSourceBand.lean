import KnotGeometry.BlueRoundCoordinates

/-! A geometric rectangle joining the two actual source passages of A.
Its inverse image under the already verified ambient chart is an embedded
rectangle, not a diagrammatic crossing word. Moving its upper edge in the
normal direction gives a disjoint local parallel of that upper passage.
The construction is preliminary to the framed handle slide: the local
parallel is not yet identified with a global preferred framed parallel. -/
noncomputable section
namespace KnotGeometry.BlueSourceBand
open Set PolygonRealization PolygonCycle GraphDisks PanelDisks Figure2Realizations
open MarkedDiskCollars SourcePassages CollarStraightening StraightenedRegions
open BlueRoundCoordinates
open RedRoundCoordinates (roundCore)

abbrev BandParameter := Time × Time

def height (v : Time) : ℝ := (v.val-1/2)/10

theorem height_bounds (v : Time) :
    -(1/10:ℝ)<height v ∧ height v<1/10 := by
  have h := v.property
  unfold height
  constructor <;> linarith [h.1,h.2]

def flatBand (d : ℝ) (p : BandParameter) : R3 :=
  (30+d*(1-p.1.val),200+(2200/23-200)*p.1.val,height p.2)

def band (d : ℝ) (p : BandParameter) : R3 := chartA.symm (flatBand d p)

theorem flatBand_continuous (d : ℝ) : Continuous (flatBand d) := by
  unfold flatBand height
  fun_prop

theorem flatBand_injective (d : ℝ) : Function.Injective (flatBand d) := by
  intro p q h
  have hy := congrArg (fun x : R3 => x.2.1) h
  have hz := congrArg (fun x : R3 => x.2.2) h
  change 200+(2200/23-200)*p.1.val=200+(2200/23-200)*q.1.val at hy
  change (p.2.val-1/2)/10=(q.2.val-1/2)/10 at hz
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

theorem band_continuous (d : ℝ) : Continuous (band d) :=
  chartA.symm.continuous.comp (flatBand_continuous d)

theorem band_injective (d : ℝ) : Function.Injective (band d) :=
  chartA.symm.injective.comp (flatBand_injective d)

theorem flatBand_inner (d : ℝ) (hd : 0≤d ∧ d≤1) (p : BandParameter) :
    gridA.innerR (flatBand d p) := by
  have hu := p.1.property
  have hp : 0≤d*(1-p.1.val) := mul_nonneg hd.1 (sub_nonneg.mpr hu.2)
  have hq : d*(1-p.1.val)≤1 := calc
    d*(1-p.1.val) ≤ d*1 := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hd.1
    _ ≤ 1 := by simpa using hd.2
  change (20:ℝ)<30+d*(1-p.1.val) ∧ 30+d*(1-p.1.val)<40 ∧
    80<200+(2200/23-200)*p.1.val ∧ 200+(2200/23-200)*p.1.val<210
  exact ⟨by linarith,by linarith,by linarith [hu.2],by linarith [hu.1]⟩

theorem flatBand_box (d : ℝ) (hd : 0≤d ∧ d≤1) (p : BandParameter) :
    flatBand d p∈box gridA := by
  have hi := flatBand_inner d hd p
  have h := height_bounds p.2
  refine ⟨⟨hi.1.le,hi.2.1.le,hi.2.2.1.le,hi.2.2.2.le⟩,?_⟩
  change -(1/10:ℝ)≤height p.2 ∧ height p.2≤1/10
  exact ⟨h.1.le,h.2.le⟩

theorem flatBand_marked (d : ℝ) (p : BandParameter) :
    flatBand d p∈markedA ↔ p.1.val=1 ∨ (p.1.val=0 ∧ d=0) := by
  constructor
  · intro h
    rcases h with ⟨s,_,_,he⟩|⟨s,_,_,he⟩
    · have hy := congrArg (fun x : R3 => x.2.1) he
      have hx := congrArg (fun x : R3 => x.1) he
      change 200+(2200/23-200)*p.1.val=200 at hy
      change 30+d*(1-p.1.val)=30 at hx
      have hu : p.1.val=0 := by linarith
      rw [hu] at hx
      exact Or.inr ⟨hu,by linarith⟩
    · have hy := congrArg (fun x : R3 => x.2.1) he
      change 200+(2200/23-200)*p.1.val=2200/23 at hy
      exact Or.inl (by linarith)
  · intro h
    have hz := height_bounds p.2
    rcases h with hu|⟨hu,hd⟩
    · right
      refine ⟨height p.2,hz.1.le,hz.2.le,?_⟩
      change (30+d*(1-p.1.val),200+(2200/23-200)*p.1.val,height p.2)=_
      simp [hu]
      <;> ring
    · left
      refine ⟨height p.2,hz.1.le,hz.2.le,?_⟩
      simp [flatBand,hu,hd]

/-- Every intersection of the actual rectangle with the entire retained
link is accounted for. At positive displacement only the lower edge meets
the original link. -/
theorem band_intersection (d : ℝ) (hd : 0≤d ∧ d≤1) (p : BandParameter) :
    band d p∈other panelA 2 ↔ p.1.val=1 ∨ (p.1.val=0 ∧ d=0) := by
  have him : band d p∈other panelA 2 ↔ flatBand d p∈transportedA := by
    constructor
    · intro h
      exact ⟨band d p,h,chartA.apply_symm_apply _⟩
    · rintro ⟨q,hq,he⟩
      have hq' : q=band d p := chartA.injective (he.trans (chartA.apply_symm_apply _).symm)
      rw [← hq']
      exact hq
  rw [him,← flatBand_marked d p,← A_exact_region]
  exact ⟨fun h => ⟨h,flatBand_box d hd p⟩,fun h => h.1⟩

theorem band_avoids_blue (d : ℝ) (hd : 0≤d ∧ d≤1) (p : BandParameter) :
    band d p∉blueSource := by
  intro h
  have hm : blueChart (band d p)∈roundCore := by
    rw [← blue_source_image]
    exact ⟨band d p,h,rfl⟩
  have hn := (blueRounded_inner (flatBand d p)).mpr (flatBand_inner d hd p)
  have he : blueChart (band d p)=blueRounded (flatBand d p) := by
    change blueRounded (chartA (chartA.symm (flatBand d p)))=_
    rw [Homeomorph.apply_symm_apply]
  rw [he] at hm
  exact (ne_of_lt hn) hm.1

def upperTime (v : Time) : Time := ⟨paramA0 (height v),by
  have h := height_bounds v
  constructor <;> unfold paramA0 <;> linarith [h.1,h.2]⟩

def lowerTime (v : Time) : Time := ⟨paramA1 (height v),by
  have h := height_bounds v
  constructor <;> unfold paramA1 <;> linarith [h.1,h.2]⟩

/-- Identify the upper side with the actual oriented edge of component 0. -/
theorem band_upper (v : Time) :
    band 0 (zeroTime,v)=linkMap panelA (sampleLink panelA edgeA0 (upperTime v)) := by
  apply chartA.injective
  change chartA (chartA.symm (flatBand 0 (zeroTime,v)))=_
  rw [Homeomorph.apply_symm_apply]
  change flatBand 0 (zeroTime,v)=straightA (flatten gridA
    (atR (start panelA edgeA0) (finish panelA edgeA0) (paramA0 (height v))))
  have h := height_bounds v
  rw [flatA0 _ h.1.le h.2.le,A0_straight _ h.1.le h.2.le]
  simp [flatBand,zeroTime]

/-- Identify the lower side with the actual oriented edge of component 1. -/
theorem band_lower (d : ℝ) (v : Time) :
    band d (oneTime,v)=linkMap panelA (sampleLink panelA edgeA1 (lowerTime v)) := by
  apply chartA.injective
  change chartA (chartA.symm (flatBand d (oneTime,v)))=_
  rw [Homeomorph.apply_symm_apply]
  change flatBand d (oneTime,v)=straightA (flatten gridA
    (atR (start panelA edgeA1) (finish panelA edgeA1) (paramA1 (height v))))
  have h := height_bounds v
  rw [flatA1 _ h.1.le h.2.le,A1_straight _ h.1.le h.2.le]
  simp [flatBand,oneTime] <;> ring

/-- The two attaching edges are traversed in opposite directions in the
original oriented component parameters. -/
theorem upperTime_strict (u v : Time) (h : u.val<v.val) :
    (upperTime u).val<(upperTime v).val := by
  change paramA0 (height u)<paramA0 (height v)
  unfold paramA0 height
  linarith

theorem lowerTime_reverse (u v : Time) (h : u.val<v.val) :
    (lowerTime v).val<(lowerTime u).val := by
  change paramA1 (height v)<paramA1 (height u)
  unfold paramA1 height
  linarith

end KnotGeometry.BlueSourceBand

#print axioms KnotGeometry.BlueSourceBand.height_bounds
#print axioms KnotGeometry.BlueSourceBand.flatBand_continuous
#print axioms KnotGeometry.BlueSourceBand.flatBand_injective
#print axioms KnotGeometry.BlueSourceBand.band_continuous
#print axioms KnotGeometry.BlueSourceBand.band_injective
#print axioms KnotGeometry.BlueSourceBand.flatBand_inner
#print axioms KnotGeometry.BlueSourceBand.flatBand_box
#print axioms KnotGeometry.BlueSourceBand.flatBand_marked
#print axioms KnotGeometry.BlueSourceBand.band_intersection
#print axioms KnotGeometry.BlueSourceBand.band_avoids_blue
#print axioms KnotGeometry.BlueSourceBand.band_upper
#print axioms KnotGeometry.BlueSourceBand.band_lower
#print axioms KnotGeometry.BlueSourceBand.upperTime_strict
#print axioms KnotGeometry.BlueSourceBand.lowerTime_reverse
