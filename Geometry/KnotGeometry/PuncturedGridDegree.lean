import KnotGeometry.BoundaryDegree

/-! Degree additivity on a punctured rectangular grid, derived from
actual continuous circle-valued edge paths and continuous extensions on
unpunctured cells. This will compute the reciprocal black character on
the actual red graph disk once the puncture meridians are identified.
No linking symmetry or winding additivity axiom is used. -/
noncomputable section
namespace KnotGeometry.PuncturedGridDegree
open Set BoundaryDegree GlobalFraming FramingWinding
open TubeBoundaryCharacter (homotopy_correction)
open scoped BigOperators

theorem path_lift (p : Interval → Circle) (hp : Continuous p) :
    ∃ a : Interval → ℝ, Continuous a ∧ ∀ t, unitExp (a t)=p t := by
  let H (q : Interval × Interval) := p (intervalScale q.1 q.2)
  have hH : Continuous H := hp.comp intervalScale_joint
  obtain ⟨a,ha,he⟩ := homotopy_correction H hH
  let c := Complex.arg (p lo : ℂ)
  refine ⟨fun t => c+a t,continuous_const.add ha,?_⟩
  intro t
  have hh := he t
  change H (hi,t)=H (lo,t)*unitExp (a t) at hh
  unfold H at hh
  rw [intervalScale_hi,intervalScale_lo] at hh
  rw [unitExp_add,hh]
  congr 1
  exact Circle.exp_arg _

theorem rectangle_lift (F : Interval × Interval → Circle) (hF : Continuous F) :
    ∃ a : Interval × Interval → ℝ, Continuous a ∧ ∀ p, unitExp (a p)=F p := by
  let H (p : Interval × (Interval × Interval)) :=
    F (intervalScale p.1 p.2.1,intervalScale p.1 p.2.2)
  have hH : Continuous H := hF.comp
    ((intervalScale_joint.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (intervalScale_joint.comp (continuous_fst.prodMk continuous_snd.snd)))
  obtain ⟨a,ha,he⟩ := homotopy_correction H hH
  let c := Complex.arg (F (lo,lo):ℂ)
  refine ⟨fun p => c+a p,continuous_const.add ha,?_⟩
  intro p
  have hh := he p
  change H (hi,p)=H (lo,p)*unitExp (a p) at hh
  unfold H at hh
  rw [intervalScale_hi,intervalScale_hi,intervalScale_lo,intervalScale_lo] at hh
  rw [unitExp_add,hh]
  congr 1
  exact Circle.exp_arg _

theorem lift_change_unique (p : Interval → Circle) (a b : Interval → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (ha' : ∀ t, unitExp (a t)=p t) (hb' : ∀ t, unitExp (b t)=p t) :
    a hi-a lo=b hi-b lo := by
  let f (t : Interval) := (a t-b t)/(2*Real.pi)
  have hf : Continuous f := (ha.sub hb).div_const _
  have hn (t : Interval) : ∃ k : ℤ, f t=(k:ℝ) := by
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp ((ha' t).trans (hb' t).symm)
    refine ⟨k,?_⟩
    dsimp [f]
    rw [hk]
    field_simp [Real.pi_ne_zero] <;> ring
  have he := integer_constant f hf hn hi
  change (a hi-b hi)/(2*Real.pi)=(a lo-b lo)/(2*Real.pi) at he
  field_simp [Real.pi_ne_zero] at he
  linarith

/-- The oriented real angle change in radians (not yet divided by 2π).
Independence of the chosen lift is the next theorem. -/
def phaseChange (p : Interval → Circle) (hp : Continuous p) : ℝ :=
  let a := Classical.choose (path_lift p hp)
  a hi-a lo

theorem phaseChange_eq (p : Interval → Circle) (hp : Continuous p)
    (a : Interval → ℝ) (ha : Continuous a) (he : ∀ t, unitExp (a t)=p t) :
    phaseChange p hp=a hi-a lo := by
  let b := Classical.choose (path_lift p hp)
  have hb := Classical.choose_spec (path_lift p hp)
  exact lift_change_unique p b a hb.1 ha hb.2 he

/-- Each directed grid edge has an actual continuous circle-valued
path; indices outside the grid are harmless and not used. -/
structure Grid where
  horizontal : ℕ → ℕ → Interval → Circle
  vertical : ℕ → ℕ → Interval → Circle
  hContinuous : ∀ i j, Continuous (horizontal i j)
  vContinuous : ∀ i j, Continuous (vertical i j)

def H (G : Grid) (i j : ℕ) : ℝ :=
  phaseChange (G.horizontal i j) (G.hContinuous i j)
def V (G : Grid) (i j : ℕ) : ℝ :=
  phaseChange (G.vertical i j) (G.vContinuous i j)

def circulation (G : Grid) (i j : ℕ) : ℝ :=
  H G i j+V G (i+1) j-H G i (j+1)-V G i j

/-- The four edge paths are exactly the restriction of a continuous
map on an unpunctured square, with compatible parametrizations. -/
def Fills (G : Grid) (i j : ℕ) : Prop :=
  ∃ F : Interval × Interval → Circle, Continuous F ∧
    (∀ t, F (t,lo)=G.horizontal i j t) ∧
    (∀ t, F (hi,t)=G.vertical (i+1) j t) ∧
    (∀ t, F (t,hi)=G.horizontal i (j+1) t) ∧
    (∀ t, F (lo,t)=G.vertical i j t)

theorem filled_cell_zero (G : Grid) (i j : ℕ) (h : Fills G i j) :
    circulation G i j=0 := by
  obtain ⟨F,hF,hb,hr,ht,hl⟩ := h
  obtain ⟨a,ha,he⟩ := rectangle_lift F hF
  have hB : H G i j=a (hi,lo)-a (lo,lo) :=
    phaseChange_eq _ _ (fun t => a (t,lo))
      (ha.comp (continuous_id.prodMk continuous_const))
      (fun t => (he (t,lo)).trans (hb t))
  have hR : V G (i+1) j=a (hi,hi)-a (hi,lo) :=
    phaseChange_eq _ _ (fun t => a (hi,t))
      (ha.comp (continuous_const.prodMk continuous_id))
      (fun t => (he (hi,t)).trans (hr t))
  have hT : H G i (j+1)=a (hi,hi)-a (lo,hi) :=
    phaseChange_eq _ _ (fun t => a (t,hi))
      (ha.comp (continuous_id.prodMk continuous_const))
      (fun t => (he (t,hi)).trans (ht t))
  have hL : V G i j=a (lo,hi)-a (lo,lo) :=
    phaseChange_eq _ _ (fun t => a (lo,t))
      (ha.comp (continuous_const.prodMk continuous_id))
      (fun t => (he (lo,t)).trans (hl t))
  unfold circulation
  rw [hB,hR,hT,hL]
  ring

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (f j-f (j+1)))=f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

def outerChange (G : Grid) (m n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range m, (H G i 0-H G i n))+
    (∑ j ∈ Finset.range n, (V G m j-V G 0 j))

/-- Internal oriented edges cancel exactly, for every rectangular grid. -/
theorem grid_stokes (G : Grid) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, circulation G i j)=
      outerChange G m n := by
  unfold outerChange
  calc
    _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, (H G i j-H G i (j+1)))+
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, (V G (i+1) j-V G i j)) := by
      simp only [circulation,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ i ∈ Finset.range m, (H G i 0-H G i n))+
        (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, (V G (i+1) j-V G i j)) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        exact telescope (H G i) n
      · exact Finset.sum_comm
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hh := telescope (fun i => -(V G i j)) m
      simpa only [neg_sub_neg] using hh

/-- The actual outer boundary angle change equals the sum of changes
around precisely the punctured cells. Every other cell has an actual
continuous extension and therefore zero circulation. -/
theorem punctured_grid (G : Grid) (m n : ℕ) (hole : ℕ → ℕ → Bool)
    (h : ∀ i<m, ∀ j<n, hole i j=false → Fills G i j) :
    outerChange G m n =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        (if hole i j then circulation G i j else 0) := by
  rw [← grid_stokes]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  cases hh : hole i j with
  | false =>
    rw [filled_cell_zero G i j (h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hh)]
    simp [hh]
  | true => simp [hh]

#print axioms path_lift
#print axioms rectangle_lift
#print axioms lift_change_unique
#print axioms phaseChange_eq
#print axioms filled_cell_zero
#print axioms telescope
#print axioms grid_stokes
#print axioms punctured_grid
end KnotGeometry.PuncturedGridDegree
