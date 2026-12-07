import KnotGeometry.PerimeterHomotopy
import KnotGeometry.CurtainCells
import KnotGeometry.IntrinsicLongitude

/-! Degree accounting on a punctured annulus with the exact cyclic
polygonal longitude subdivision. Every missing local calculation is
isolated as the circulation of a single actual punctured cell. -/
noncomputable section
namespace KnotGeometry.AnnularDegreeGrid
open Set PolygonCycle BoundaryDegree GlobalFraming PuncturedGridDegree MixedCurtain CurtainCells
open scoped BigOperators
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

structure Model (X : Type*) [TopologicalSpace X] (n : ℕ) where
  sweep : Domain n × Interval → X
  continuous_sweep : Continuous sweep
  forbidden : Set X
  holes : Edge n → Bool
  hits : ∀ q t, sweep (q,t)∈forbidden ↔ ∃ i : Edge n, holes i=true ∧ q=vertex i ∧ t=mid

variable (A : Model X n)
variable (F : ↥(A.forbiddenᶜ) → Circle) (hF : Continuous F)

def cell (i : ℕ) (s t : Interval) : X := A.sweep (parameter n (index n i).val s,t)

theorem cell_hit (i : ℕ) (s t : Interval) : cell A i s t∈A.forbidden ↔
    A.holes (index n i)=true ∧ s=mid ∧ t=mid := by
  unfold cell
  rw [A.hits]
  constructor
  · rintro ⟨j,hj,hq,ht⟩
    obtain ⟨rfl,hs⟩ := (parameter_vertex n (index n i) j s).mp hq
    exact ⟨hj,hs,ht⟩
  · rintro ⟨hh,hs,ht⟩
    exact ⟨index n i,hh,(parameter_vertex n _ _ s).mpr ⟨rfl,hs⟩,ht⟩

theorem cell_continuous (i : ℕ) : Continuous (fun p : Interval × Interval => cell A i p.1 p.2) :=
  A.continuous_sweep.comp (((parameter_continuous n (index n i).val).comp continuous_fst).prodMk continuous_snd)

def horizontal (i j : ℕ) (s : Interval) : ↥(A.forbiddenᶜ) :=
  ⟨cell A i s (if j=0 then lo else hi),by
    intro h
    have hh := ((cell_hit A i s _).mp h).2.2
    split at hh <;> have he := congrArg Subtype.val hh <;> norm_num [lo,hi,mid] at he⟩

def vertical (i : ℕ) (t : Interval) : ↥(A.forbiddenᶜ) :=
  ⟨cell A i lo t,by
    intro h
    have hh := congrArg Subtype.val ((cell_hit A i lo t).mp h).2.1
    norm_num [lo,mid] at hh⟩

theorem horizontal_continuous (i j : ℕ) : Continuous (horizontal A i j) :=
  ((cell_continuous A i).comp (continuous_id.prodMk continuous_const)).subtype_mk _

theorem vertical_continuous (i : ℕ) : Continuous (vertical A i) :=
  ((cell_continuous A i).comp (continuous_const.prodMk continuous_id)).subtype_mk _

def grid : Grid where
  horizontal := fun i j => F ∘ horizontal A i j
  vertical := fun i _ => F ∘ vertical A i
  hContinuous := fun i j => hF.comp (horizontal_continuous A i j)
  vContinuous := fun i _ => hF.comp (vertical_continuous A i)

theorem index_val (i : ℕ) (hi : i<n+1) : (index n i).val=i := Nat.mod_eq_of_lt hi

theorem cell_join (i : ℕ) (hi' : i<n+1) (t : Interval) : cell A i hi t=cell A (i+1) lo t := by
  unfold cell
  rw [index_val (n:=n) i hi']
  by_cases h : i+1<n+1
  · rw [index_val (n:=n) (i+1) h,parameter_join]
  · have he : i+1=n+1 := by omega
    have hx : (index n (i+1)).val=0 := by simp [index,he]
    rw [hx,parameter_join,he,parameter_closed]

def face (i : ℕ) (h : A.holes (index n i)=false) (p : Interval × Interval) : ↥(A.forbiddenᶜ) :=
  ⟨cell A i p.1 p.2,by
    intro hh
    have he := ((cell_hit A i p.1 p.2).mp hh).1
    rw [h] at he
    contradiction⟩

theorem filled (i : ℕ) (hi' : i<n+1) (h : A.holes (index n i)=false) : Fills (grid A F hF) i 0 := by
  refine ⟨F ∘ face A i h,hF.comp ((cell_continuous A i).subtype_mk _),?_,?_,?_,?_⟩
  · intro t; rfl
  · intro t
    apply congrArg F
    apply Subtype.ext
    exact cell_join A i hi' t
  · intro t; rfl
  · intro t; rfl

theorem vertical_closed : vertical A (n+1)=vertical A 0 := by
  funext t
  apply Subtype.ext
  change cell A (n+1) lo t=cell A 0 lo t
  unfold cell index
  simp

/-- The upper edge has a real lift, while the actual bottom longitude
has exponent k. The total annular circulation is exactly 2π k. -/
theorem outer_degree (f : Circle → Circle) (hf : Continuous f) (k : ℤ)
    (a : Circle → ℝ) (ha : Continuous a) (hf' : ∀ w,f w=w^k*unitExp (a w))
    (hb : ∀ i s,F (horizontal A i 0 s)=f (longitude n (index n i).val s))
    (b : Circle → ℝ) (hb' : Continuous b)
    (ht : ∀ i s,F (horizontal A i 1 s)=unitExp (b (longitude n (index n i).val s))) :
    outerChange (grid A F hF) (n+1) 1=(k:ℝ)*(2*Real.pi) := by
  have hbottom : (∑ i ∈ Finset.range (n+1),H (grid A F hF) i 0)=
      ∑ i ∈ Finset.range (n+1),phaseChange (f ∘ longitude n i) (hf.comp (longitude_continuous n i)) := by
    apply Finset.sum_congr rfl
    intro i hi'
    apply PerimeterHomotopy.phaseChange_congr
    intro t
    change F (horizontal A i 0 t)=f (longitude n i t)
    rw [hb,index_val (n:=n) i (Finset.mem_range.mp hi')]
  have htop : (∑ i ∈ Finset.range (n+1),H (grid A F hF) i 1)=0 := by
    have hh (i : ℕ) (hi' : i<n+1) : H (grid A F hF) i 1=
        phaseChange ((fun w => unitExp (b w)) ∘ longitude n i)
          ((unitExp_continuous.comp hb').comp (longitude_continuous n i)) := by
      apply PerimeterHomotopy.phaseChange_congr
      intro t
      change F (horizontal A i 1 t)=unitExp (b (longitude n i t))
      rw [ht,index_val (n:=n) i hi']
    calc
      _ = ∑ i ∈ Finset.range (n+1),phaseChange ((fun w => unitExp (b w)) ∘ longitude n i)
          ((unitExp_continuous.comp hb').comp (longitude_continuous n i)) := by
        apply Finset.sum_congr rfl
        intro i hi'
        exact hh i (Finset.mem_range.mp hi')
      _ = 0 := by
        rw [longitude_sum n (fun w => unitExp (b w)) (unitExp_continuous.comp hb') 0 b hb' (fun w => by simp)]
        norm_num
  have hV : V (grid A F hF) (n+1) 0=V (grid A F hF) 0 0 := by
    apply PerimeterHomotopy.phaseChange_congr
    intro t
    change F (vertical A (n+1) t)=F (vertical A 0 t)
    rw [vertical_closed]
  unfold outerChange
  rw [Finset.sum_sub_distrib,hbottom,longitude_sum n f hf k a ha hf',htop,Finset.sum_range_one,hV]
  ring

/-- Only the actual punctured cells contribute to the annular degree. -/
theorem puncture_sum : outerChange (grid A F hF) (n+1) 1=
    ∑ i ∈ Finset.range (n+1),if A.holes (index n i) then circulation (grid A F hF) i 0 else 0 := by
  rw [punctured_grid (grid A F hF) (n+1) 1 (fun i _ => A.holes (index n i))]
  · simp
  · intro i hi' j hj' hh
    have he : j=0 := by omega
    subst j
    exact filled A F hF i hi' hh

#print axioms cell_hit
#print axioms cell_join
#print axioms filled
#print axioms outer_degree
#print axioms puncture_sum
end KnotGeometry.AnnularDegreeGrid
