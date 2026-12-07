import KnotGeometry.ActualMixedCurtain
import KnotGeometry.AnnularDegreeGrid

/-! The two actual punctured annuli, with a continuous character on
an actual polygon core complement. The top longitude contracts in
the open upper half-space. -/
noncomputable section
namespace KnotGeometry.ActualMixedGrid
open Set PolygonCycle PolygonRealization Figure2Realizations
open ActualMixedCurtain MixedCurtain CurtainCells AnnularDegreeGrid
open BoundaryDegree GlobalFraming FramingCoordinates PuncturedGridDegree
open scoped BigOperators
set_option maxHeartbeats 1500000

def upperModel : Model R3 U.n where
  sweep := fun p => curtain panelA (upperPoint p.1) p.2
  continuous_sweep := (curtain_continuous panelA).comp ((continuous_sigmaMk (i:=BlueReferenceSystem.idx 0)).comp continuous_fst |>.prodMk continuous_snd)
  forbidden := range (polygonMap D)
  holes := fun i => (upperHits.map Prod.fst).contains i
  hits := by
    intro q t
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨i,j,hij,hq,_,ht⟩ := (upper_hits q p t).mp hp.symm
      exact ⟨i,by simp; exact ⟨j,hij⟩,hq,ht⟩
    · rintro ⟨i,hi,hq,ht⟩
      have hm : i∈upperHits.map Prod.fst := by simpa using hi
      obtain ⟨⟨a,b⟩,hm,he⟩ := List.mem_map.mp hm
      change a=i at he
      subst a
      exact ⟨vertex b,((upper_hits q (vertex b) t).mpr ⟨i,b,hm,hq,rfl,ht⟩).symm⟩

def lowerModel : Model R3 D.n where
  sweep := fun p => curtain panelA (lowerPoint p.1) p.2
  continuous_sweep := (curtain_continuous panelA).comp ((continuous_sigmaMk (i:=BlueReferenceSystem.idx 1)).comp continuous_fst |>.prodMk continuous_snd)
  forbidden := range (polygonMap U)
  holes := fun i => (lowerHits.map Prod.fst).contains i
  hits := by
    intro q t
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨i,j,hij,hq,_,ht⟩ := (lower_hits q p t).mp hp.symm
      exact ⟨i,by simp; exact ⟨j,hij⟩,hq,ht⟩
    · rintro ⟨i,hi,hq,ht⟩
      have hm : i∈lowerHits.map Prod.fst := by simpa using hi
      obtain ⟨⟨a,b⟩,hm,he⟩ := List.mem_map.mp hm
      change a=i at he
      subst a
      exact ⟨vertex b,((lower_hits q (vertex b) t).mpr ⟨i,b,hm,hq,rfl,ht⟩).symm⟩

theorem upper_heights : ∀ i : Edge U.n,-1≤(U.at i).z ∧ (U.at i).z≤1 := by decide +kernel
theorem lower_heights : ∀ i : Edge D.n,-1≤(D.at i).z ∧ (D.at i).z≤1 := by decide +kernel

variable {n : ℕ} (A : Model R3 n)

def topCore (w : Circle) : ↥(A.forbiddenᶜ) :=
  ⟨A.sweep ((domainHomeo n).symm w,hi),by
    intro h
    obtain ⟨_,_,_,ht⟩ := (A.hits _ _).mp h
    have hv := congrArg Subtype.val ht
    norm_num [hi,mid] at hv⟩

theorem topCore_continuous : Continuous (topCore A) :=
  (A.continuous_sweep.comp ((domainHomeo n).symm.continuous.prodMk continuous_const)).subtype_mk _

def above (x : R3) := 1<x.2.2

def liftPoint (t : Interval) (x : R3) : R3 := (t.val*x.1,t.val*x.2.1,(1-t.val)*3+t.val*x.2.2)

theorem liftPoint_above (x : R3) (hx : above x) (t : Interval) : above (liftPoint t x) := by
  unfold above liftPoint at *
  dsimp only
  by_cases ht : t.val=1
  · simpa [ht] using hx
  · have hh := mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)) (by norm_num : (0:ℝ)<2)
    have hp := mul_nonneg t.property.1 (sub_nonneg.mpr hx.le)
    nlinarith

/-- The top character has a real lift by contracting in the half-space
above every point of the target polygon. -/
theorem top_lift (F : ↥(A.forbiddenᶜ) → Circle) (hF : Continuous F)
    (hoff : ∀ x,above x → x∉A.forbidden) (hTop : ∀ w,above (topCore A w).val) :
    ∃ b : Circle → ℝ,Continuous b ∧ ∀ w,F (topCore A w)=unitExp (b w) := by
  let J (p : Interval × Circle) : ↥(A.forbiddenᶜ) :=
    ⟨liftPoint p.1 (topCore A p.2).val,hoff _ (liftPoint_above _ (hTop _) _)⟩
  have hc : Continuous (fun p : Interval × Circle => (topCore A p.2).val) :=
    continuous_subtype_val.comp ((topCore_continuous A).comp continuous_snd)
  have hJ : Continuous J := by
    apply Continuous.subtype_mk
    unfold liftPoint
    fun_prop
  obtain ⟨a,ha,he⟩ := TubeBoundaryCharacter.homotopy_correction (F ∘ J) (hF.comp hJ)
  let p : ↥(A.forbiddenᶜ) := ⟨(0,0,3),hoff _ (by norm_num [above])⟩
  let b (w : Circle) := Complex.arg (F p : ℂ)+a w
  refine ⟨b,continuous_const.add ha,?_⟩
  intro w
  have h0 : J (lo,w)=p := by apply Subtype.ext; simp [J,liftPoint,lo,p]
  have h1 : J (hi,w)=topCore A w := by apply Subtype.ext; simp [J,liftPoint,hi]
  have h := he w
  change F (J (hi,w))=F (J (lo,w))*unitExp (a w) at h
  rw [h1,h0] at h
  rw [show b w=Complex.arg (F p : ℂ)+a w from rfl,unitExp_add,show unitExp (Complex.arg (F p : ℂ))=F p from Circle.exp_arg (F p)]
  exact h

variable (P : Polygon)

theorem above_avoids (hz : ∀ i : Edge P.n,-1≤(P.at i).z ∧ (P.at i).z≤1) (x : R3) (hx : above x) :
    x∉range (polygonMap P) := by
  rintro ⟨q,rfl⟩
  exact (not_lt_of_ge (height_bound P hz q).2) hx

theorem upper_top (w : Circle) : above (topCore upperModel w).val := by
  have h := height_bound U upper_heights ((domainHomeo U.n).symm w)
  change 1<(polygonMap U ((domainHomeo U.n).symm w)).2.2+4*(1:ℝ)
  linarith [h.1]

theorem lower_top (w : Circle) : above (topCore lowerModel w).val := by
  have h := height_bound D lower_heights ((domainHomeo D.n).symm w)
  change 1<(polygonMap D ((domainHomeo D.n).symm w)).2.2+4*(1:ℝ)
  linarith [h.1]

theorem upper_top_lift (F : ↥(upperModel.forbiddenᶜ) → Circle) (hF : Continuous F) :
    ∃ b : Circle → ℝ,Continuous b ∧ ∀ w,F (topCore upperModel w)=unitExp (b w) :=
  top_lift upperModel F hF (above_avoids D lower_heights) upper_top

theorem lower_top_lift (F : ↥(lowerModel.forbiddenᶜ) → Circle) (hF : Continuous F) :
    ∃ b : Circle → ℝ,Continuous b ∧ ∀ w,F (topCore lowerModel w)=unitExp (b w) :=
  top_lift lowerModel F hF (above_avoids U upper_heights) lower_top

#print axioms upperModel
#print axioms lowerModel
#print axioms top_lift
#print axioms upper_top_lift
#print axioms lower_top_lift
end KnotGeometry.ActualMixedGrid
