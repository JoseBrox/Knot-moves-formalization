import KnotGeometry.MiterTube
import KnotGeometry.RelativeChartMotion

/-! A polygon whose projection is embedded has a genuine planar miter
ribbon. Its entire spatial reference tube is a family of vertical intervals
over this ribbon. We reuse the actual edge charts and compact separation,
including at miter vertices, rather than invoke a planar collar theorem. -/
noncomputable section
namespace KnotGeometry.PlanarMiterRibbon
open Set PolygonCycle PolygonRealization MiterTube MiterEdge FramedTubes FramingCoordinates

abbrev U := ↥(Icc (-1:ℝ) 1)
abbrev Model := U × Circle

def realDisk (u : U) : Disk := diskOf (u.val:ℂ) (by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact u.property)

def realPart (z : Disk) : U := ⟨z.val.re,abs_le.mp ((Complex.abs_re_le_norm _).trans (diskNorm z))⟩

theorem realPart_disk (u : U) : realPart (realDisk u)=u := Subtype.ext rfl

variable {P : Polygon} (D : Frames P)

def ribbon (ρ : ℝ) (q : Model) : R2 := projection (tube D ρ (realDisk q.1,q.2))

theorem ribbon_continuous (ρ : ℝ) : Continuous (ribbon D ρ) := by
  have hd : Continuous realDisk := (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
  exact (continuous_fst.prodMk continuous_snd.fst).comp ((tube_continuous D ρ).comp ((hd.comp continuous_fst).prodMk continuous_snd))

theorem tube_projection (ρ : ℝ) (z : Disk) (w : Circle) :
    projection (tube D ρ (z,w))=ribbon D ρ (realPart z,w) := rfl

theorem tube_height (ρ : ℝ) (z : Disk) (w : Circle) :
    (tube D ρ (z,w)).2.2=(polygonMap P ((domainHomeo P.n).symm w)).2.2+ρ*z.val.im := rfl

def badProjection : Set (ℝ × (Samples P × Samples P)) :=
  {x | distant x.2.1.1.1 x.2.2.1.1 ∧ projection (evalSample D x.1 x.2.1)=projection (evalSample D x.1 x.2.2)}

theorem badProjection_closed : IsClosed (badProjection D) := by
  let A : Set (Edge P.n × Edge P.n) := {ij | distant ij.1 ij.2}
  have hA : IsClosed A := isClosed_discrete A
  have hp : Continuous (fun x : ℝ × (Samples P × Samples P) =>
      (x.2.1.1.1,x.2.2.1.1)) :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd.fst)).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_snd.snd))
  have h1 := (eval_joint D).comp (continuous_fst.prodMk
    (continuous_snd.fst : Continuous (fun x : ℝ × (Samples P × Samples P) => x.2.1)))
  have h2 := (eval_joint D).comp (continuous_fst.prodMk
    (continuous_snd.snd : Continuous (fun x : ℝ × (Samples P × Samples P) => x.2.2)))
  have hpr : Continuous projection := continuous_fst.prodMk continuous_snd.fst
  exact (hA.preimage hp).inter (isClosed_eq (hpr.comp h1) (hpr.comp h2))

theorem badProjection_zero (hi : Function.Injective (projection ∘ polygonMap P)) (x : Samples P × Samples P) :
    (0,x)∉badProjection D := by
  rintro ⟨hd,he⟩
  change projection (evalSample D 0 x.1)=projection (evalSample D 0 x.2) at he
  unfold evalSample at he
  rw [spatial_zero,spatial_zero] at he
  rcases sample_incidence (hi he) with h|h|h
  · exact hd.1 h
  · exact hd.2.1 h
  · exact hd.2.2 h

theorem separate_projection (hi : Function.Injective (projection ∘ polygonMap P)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, |ρ|<ε →
      ∀ a b : Samples P, distant a.1.1 b.1.1 → projection (evalSample D ρ a)≠projection (evalSample D ρ b) := by
  obtain ⟨ε,hε,he⟩ := small_parameter (badProjection D) (badProjection_closed D) (badProjection_zero D hi)
  exact ⟨ε,hε,fun ρ hρ a b hd hh => he ρ hρ (a,b) ⟨hd,hh⟩⟩

-- All normal and longitudinal coordinates except height factor through projection.
private theorem normal_eq (E : Data) {p q : R3} (h : projection p=projection q) : E.normalCoord p=E.normalCoord q := by
  unfold Data.normalCoord
  rw [show p.1=q.1 from congrArg (fun x : R2 => x.1) h,show p.2.1=q.2.1 from congrArg Prod.snd h]
private theorem long_eq (E : Data) {p q : R3} (h : projection p=projection q) : E.longCoord p=E.longCoord q := by
  unfold Data.longCoord
  rw [show p.1=q.1 from congrArg (fun x : R2 => x.1) h,show p.2.1=q.2.1 from congrArg Prod.snd h]
private theorem time_eq (E : Data) {p q : R3} (h : projection p=projection q) : E.timeInv p=E.timeInv q := by
  unfold Data.timeInv; rw [normal_eq E h,long_eq E h]
private theorem end_eq (E : Data) {p q : R3} (h : projection p=projection q) : E.endSide p=E.endSide q := by
  unfold Data.endSide; rw [normal_eq E h,long_eq E h]

private theorem adjacent_projection {E F : Data} (h : Data.Join E F) (q r : R3)
    (hq : q∈E.source) (hr : r∈F.source) (ht : q.1<1) (ht' : 0≤r.1) :
    projection (E.forward q)≠projection (F.forward r) := by
  intro he
  have hp := E.join_plane h (F.forward r)
  rw [← end_eq E he,E.endSide_forward,F.startSide_forward] at hp
  have ha := mul_neg_of_neg_of_pos (sub_neg.mpr ht) (E.den_pos _ hq)
  have hb := mul_nonneg ht' (F.den_pos _ hr).le
  linarith

theorem ribbon_injective (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hd : ∀ a b : Samples P, distant a.1.1 b.1.1 → projection (evalSample D ρ a)≠projection (evalSample D ρ b)) :
    Function.Injective (ribbon D ρ) := by
  rintro ⟨z,w⟩ ⟨z',w'⟩ he
  obtain ⟨i,t,ht,hw⟩ := halfOpen ((domainHomeo P.n).symm w)
  obtain ⟨j,u,hu,hw'⟩ := halfOpen ((domainHomeo P.n).symm w')
  change projection (spatial D ρ (realDisk z) ((domainHomeo P.n).symm w))=projection (spatial D ρ (realDisk z') ((domainHomeo P.n).symm w')) at he
  rw [hw,hw',spatial_sample,spatial_sample] at he
  have hs := sample_source D ρ hρ hρ' (realDisk z) i t
  have hs' := sample_source D ρ hρ hρ' (realDisk z') j u
  by_cases h : i=j
  · subst j
    have ht' := time_eq (D.edge i) he
    rw [(D.edge i).timeInv_forward _ hs,(D.edge i).timeInv_forward _ hs'] at ht'
    have hz := normal_eq (D.edge i) he
    rw [(D.edge i).normal_forward,(D.edge i).normal_forward] at hz
    have htu : t=u := Subtype.ext ht'
    have hzz : z=z' := Subtype.ext (mul_left_cancel₀ hρ.ne' (show ρ*z.val=ρ*z'.val from hz))
    subst u
    exact Prod.ext hzz ((domainHomeo P.n).symm.injective (hw.trans hw'.symm))
  by_cases h' : next i=j
  · subst j
    exact False.elim (adjacent_projection (D.join i) _ _ hs hs' ht u.property.1 he)
  by_cases h'' : next j=i
  · subst i
    exact False.elim (adjacent_projection (D.join j) _ _ hs' hs hu t.property.1 he.symm)
  exact False.elim (hd ((i,t),realDisk z) ((j,u),realDisk z') ⟨h,h',h''⟩ (by
    unfold evalSample
    rw [spatial_sample,spatial_sample]
    exact he))

def inside : Set Model := {p | |p.1.val|<1}

theorem ribbon_inside_image (ρ : ℝ) : ribbon D ρ '' inside=projection '' (tube D ρ '' tubeInterior) := by
  ext p
  constructor
  · rintro ⟨⟨u,w⟩,hu,rfl⟩
    refine ⟨_,⟨(realDisk u,w),?_,rfl⟩,rfl⟩
    change ‖(u.val:ℂ)‖<1
    rwa [Complex.norm_real,Real.norm_eq_abs]
  · rintro ⟨_,⟨⟨z,w⟩,hz,rfl⟩,rfl⟩
    exact ⟨(realPart z,w),(Complex.abs_re_le_norm _).trans_lt hz,(tube_projection D ρ z w).symm⟩

theorem ribbon_open (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1) : IsOpen (ribbon D ρ '' inside) := by
  rw [ribbon_inside_image]
  let C : R3 ≃ₜ R2 × ℝ := Homeomorph.prodAssoc _ _ _ |>.symm
  have he : projection = Prod.fst ∘ C := rfl
  rw [he,Set.image_comp]
  exact isOpenMap_fst _ (C.isOpenMap _ (tube_interior_open D ρ hρ hρ'))

/-- The actual projected ribbon exists at every sufficiently small positive radius. -/
theorem ribbon_exists (hi : Function.Injective (projection ∘ polygonMap P)) :
    ∃ ε : ℝ,0<ε ∧ ε<1 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
      Function.Injective (ribbon D ρ) ∧ IsOpen (ribbon D ρ '' inside) := by
  obtain ⟨ε,hε,hd⟩ := separate_projection D hi
  let a := min (ε/2) (1/2)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  have haε : a<ε := (min_le_left _ _).trans_lt (by linarith)
  have ha1 : a<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨a,ha,ha1,fun ρ hρ hle => ⟨ribbon_injective D ρ hρ (hle.trans_lt ha1) (hd ρ (by rw [abs_of_pos hρ]; exact hle.trans_lt haε)),ribbon_open D ρ hρ (hle.trans ha1.le)⟩⟩

def chart (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1) (hi : Function.Injective (ribbon D ρ)) :
    RelativeChartMotion.Chart (X := R2) (K := Model) := ⟨ribbon D ρ,ribbon_continuous D ρ,hi,inside,ribbon_open D ρ hρ hρ'⟩

#print axioms tube_projection
#print axioms tube_height
#print axioms separate_projection
#print axioms ribbon_injective
#print axioms ribbon_open
#print axioms ribbon_exists
#print axioms chart
end KnotGeometry.PlanarMiterRibbon
