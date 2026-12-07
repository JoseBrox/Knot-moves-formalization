import KnotGeometry.MixedCurtain
import KnotGeometry.MiterTube
import KnotGeometry.PuncturedGridDegree

/-! A cyclic subdivision of a polygonal annulus into vertex-centered
cells. The cut is at the midpoint of the final edge, so every marked
vertex puncture is strictly inside a cell rather than on a grid edge. -/
noncomputable section
namespace KnotGeometry.CurtainCells
open Set PolygonCycle PolygonRealization MixedCurtain BoundaryDegree GlobalFraming
open scoped BigOperators
set_option maxHeartbeats 1500000

variable (n : ℕ)

def index (i : ℕ) : Edge n := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩
def longitude (i : ℕ) (s : Interval) : Circle := unitExp (2*Real.pi*((i:ℝ)+s.val-1/2)/period n)
def parameter (i : ℕ) (s : Interval) : Domain n := (domainHomeo n).symm (longitude n i s)

theorem longitude_continuous (i : ℕ) : Continuous (longitude n i) := by unfold longitude; exact unitExp_continuous.comp (by fun_prop)
theorem parameter_continuous (i : ℕ) : Continuous (parameter n i) := (domainHomeo n).symm.continuous.comp (longitude_continuous n i)

theorem parameter_join (i : ℕ) : parameter n i hi=parameter n (i+1) lo := by
  unfold parameter longitude
  congr 2
  simp [hi,lo,Nat.cast_add] <;> ring

theorem parameter_closed : parameter n 0 lo=parameter n (n+1) lo := by
  apply (domainHomeo n).injective
  simp only [parameter,Homeomorph.apply_symm_apply,longitude]
  apply Circle.exp_eq_exp.mpr
  refine ⟨-1,?_⟩
  push_cast
  have hp := (period_pos n).ne'
  unfold period at hp ⊢
  simp [lo] at *
  field_simp [hp] <;> ring

theorem longitude_sample (i : Edge n) (t : Time) :
    domainHomeo n (sample i t)=unitExp (2*Real.pi*timeCoord i t/period n) := by
  change AddCircle.homeomorphCircle (period_pos n).ne' (↑(timeCoord i t):AddCircle (period n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  congr 1 <;> ring

def firstTime (s : Interval) (h : s.val≤1/2) : Time := ⟨s.val+1/2,by constructor <;> linarith [s.property.1]⟩
def secondTime (s : Interval) (h : 1/2≤s.val) : Time := ⟨s.val-1/2,by constructor <;> linarith [s.property.2]⟩

theorem parameter_first (i : Edge n) (s : Interval) (h : s.val≤1/2) :
    parameter n i.val s=sample (MiterTube.prev i) (firstTime s h) := by
  apply (domainHomeo n).injective
  rw [parameter,Homeomorph.apply_symm_apply,longitude_sample,longitude]
  by_cases hi : (0 : Nat) < i.val
  · have hv : ((MiterTube.prev i).val:ℝ)=(i.val:ℝ)-1 := by
      simp [MiterTube.prev,hi,Nat.cast_sub (show 1≤i.val by omega)]
    congr 1
    unfold timeCoord firstTime
    simp only
    rw [hv]
    ring
  · have hv : i.val=0 := by omega
    have hp : (MiterTube.prev i).val=n := by simp [MiterTube.prev,hi]
    apply Circle.exp_eq_exp.mpr
    refine ⟨-1,?_⟩
    unfold timeCoord firstTime
    simp only
    rw [hv,hp]
    push_cast
    have hper := period_pos n
    unfold period at hper ⊢
    push_cast at hper ⊢
    field_simp [ne_of_gt hper] <;> ring

theorem parameter_second (i : Edge n) (s : Interval) (h : 1/2≤s.val) :
    parameter n i.val s=sample i (secondTime s h) := by
  apply (domainHomeo n).injective
  rw [parameter,Homeomorph.apply_symm_apply,longitude_sample,longitude]
  congr 1
  unfold timeCoord secondTime
  simp only
  ring

theorem parameter_vertex (i j : Edge n) (s : Interval) :
    parameter n i.val s=vertex j ↔ i=j ∧ s=mid := by
  constructor
  · intro h
    by_cases hs : s.val<1/2
    · rw [parameter_first n i s hs.le] at h
      have hh := MiterTube.half_sample_injective (by change s.val+1/2<1; linarith) (by norm_num [zeroTime]) h
      have hv := congrArg Subtype.val hh.2
      change s.val+1/2=0 at hv
      linarith [s.property.1]
    · rw [parameter_second n i s (le_of_not_gt hs)] at h
      have hh := MiterTube.half_sample_injective (by change s.val-1/2<1; linarith [s.property.2]) (by norm_num [zeroTime]) h
      have hv := congrArg Subtype.val hh.2
      exact ⟨hh.1,Subtype.ext (by change s.val=1/2; change s.val-1/2=0 at hv; linarith)⟩
  · rintro ⟨rfl,rfl⟩
    rw [parameter_second n i mid (by norm_num [mid])]
    congr 1
    apply Subtype.ext
    norm_num [secondTime,mid,zeroTime]

/-- The circulation along each lower edge may be computed directly
from an integral longitude power and a single-valued real correction.
Summing a complete cycle cancels every correction term. -/
theorem longitude_sum (f : Circle → Circle) (hf : Continuous f) (k : ℤ)
    (a : Circle → ℝ) (ha : Continuous a) (h : ∀ w,f w=w^k*unitExp (a w)) :
    (∑ i ∈ Finset.range (n+1), PuncturedGridDegree.phaseChange (f ∘ longitude n i)
      (hf.comp (longitude_continuous n i)))=(k:ℝ)*(2*Real.pi) := by
  have he (i : ℕ) : PuncturedGridDegree.phaseChange (f ∘ longitude n i)
      (hf.comp (longitude_continuous n i)) =
      (k:ℝ)*(2*Real.pi/period n)+a (longitude n (i+1) lo)-a (longitude n i lo) := by
    let b (s : Interval) := (k:ℝ)*(2*Real.pi*((i:ℝ)+s.val-1/2)/period n)+a (longitude n i s)
    have hb : Continuous b := by unfold b; exact (by fun_prop : Continuous (fun s : Interval => (k:ℝ)*(2*Real.pi*((i:ℝ)+s.val-1/2)/period n))).add (ha.comp (longitude_continuous n i))
    have hb' (s : Interval) : unitExp (b s)=(f ∘ longitude n i) s := by
      rw [Function.comp_apply,h,show b s=(k:ℝ)*(2*Real.pi*((i:ℝ)+s.val-1/2)/period n)+a (longitude n i s) from rfl,unitExp_add,unitExp_zpow]
      rfl
    rw [PuncturedGridDegree.phaseChange_eq _ _ b hb hb']
    have hj : longitude n i hi=longitude n (i+1) lo := by
      have hp := congrArg (domainHomeo n) (parameter_join n i)
      simpa only [parameter,Homeomorph.apply_symm_apply] using hp
    unfold b
    rw [hj]
    simp [hi,lo] <;> ring
  simp only [he]
  have hc : longitude n 0 lo=longitude n (n+1) lo := by
    have hp := congrArg (domainHomeo n) (parameter_closed n)
    simpa only [parameter,Homeomorph.apply_symm_apply] using hp
  have htel := PuncturedGridDegree.telescope (fun i => -(a (longitude n i lo))) (n+1)
  simp only [neg_sub_neg] at htel
  calc
    _ = (∑ i ∈ Finset.range (n+1), ((k:ℝ)*(2*Real.pi/period n)))+
        ∑ i ∈ Finset.range (n+1), (a (longitude n (i+1) lo)-a (longitude n i lo)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [htel,hc,sub_self,add_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hp := (period_pos n).ne'
      unfold period at hp ⊢
      push_cast at hp ⊢
      field_simp [hp] <;> ring

#print axioms parameter_join
#print axioms parameter_closed
#print axioms parameter_first
#print axioms parameter_second
#print axioms parameter_vertex
#print axioms longitude_sum
end KnotGeometry.CurtainCells
