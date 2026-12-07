import KnotGeometry.PolygonRealization

/-! Reparametrize a cyclic polygon by strictly increasing marked times.
The new intervals are the arcs between marks, regardless of the
unmarked vertices in them. -/
noncomputable section
namespace KnotGeometry.MarkedCircleSubdivision
open Set PolygonCycle PolygonRealization
open scoped Topology
set_option maxHeartbeats 1500000

structure Times (k n : ℕ) where
  times : ℕ → ℝ
  zero : times 0=0
  last : times (k+1)=period n
  strict : StrictMonoOn times (Iic (k+1))

variable {k n : ℕ} (T : Times k n)

def value (i : Edge k) (t : Time) : ℝ := lerp (T.times i.val) (T.times (i.val+1)) t.val

theorem interval_strict (i : Edge k) : T.times i.val<T.times (i.val+1) :=
  T.strict (by exact i.isLt.le) (by exact i.isLt) (Nat.lt_succ_self _)

theorem value_start (i : Edge k) : value T i zeroTime=T.times i.val := by simp [value,lerp,zeroTime]
theorem value_end (i : Edge k) : value T i oneTime=T.times (i.val+1) := by simp [value,lerp,oneTime]

theorem value_bounds (i : Edge k) (t : Time) : T.times i.val≤value T i t ∧ value T i t≤T.times (i.val+1) := by
  have h := interval_strict T i
  unfold value lerp
  constructor
  · nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h.le)]

theorem value_lt_end (i : Edge k) (t : Time) (ht : t.val<1) : value T i t<T.times (i.val+1) := by
  unfold value lerp
  nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (interval_strict T i))]

theorem value_mem (i : Edge k) (t : Time) (ht : t.val<1) : value T i t∈Ico 0 (0+period n) := by
  have ha : T.times 0≤T.times i.val := T.strict.monotoneOn (by simp) (by exact i.isLt.le) (Nat.zero_le _)
  have hb : T.times (i.val+1)≤T.times (k+1) := T.strict.monotoneOn (by exact i.isLt) (by simp) i.isLt
  rw [T.zero] at ha
  rw [T.last] at hb
  exact ⟨ha.trans (value_bounds T i t).1,by simpa using (value_lt_end T i t ht).trans_le hb⟩

theorem value_injective {i j : Edge k} {t u : Time} (ht : t.val<1) (hu : u.val<1)
    (he : value T i t=value T j u) : i=j ∧ t=u := by
  have hi : i=j := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · have h' : T.times (i.val+1)≤T.times j.val := T.strict.monotoneOn (by exact i.isLt) (by exact j.isLt.le) (Nat.succ_le_of_lt h)
      have hn := (value_lt_end T i t ht).trans_le (h'.trans (value_bounds T j u).1)
      exact (False.elim ((ne_of_lt hn) he))
    · exact Fin.ext h
    · have h' : T.times (j.val+1)≤T.times i.val := T.strict.monotoneOn (by exact j.isLt) (by exact i.isLt.le) (Nat.succ_le_of_lt h)
      have hn := (value_lt_end T j u hu).trans_le (h'.trans (value_bounds T i t).1)
      exact (False.elim ((ne_of_lt hn) he.symm))
  subst j
  exact ⟨rfl,lerp_injective (ne_of_lt (interval_strict T i)) he⟩

theorem value_surjective (x : ℝ) (hx : x∈Ico 0 (0+period n)) :
    ∃ (i : Edge k) (t : Time), t.val<1 ∧ value T i t=x := by
  classical
  have h : ∃ j : ℕ,x<T.times j := ⟨k+1,by rw [T.last]; simpa using hx.2⟩
  let j := Nat.find h
  have hj : x<T.times j := Nat.find_spec h
  have hjle : j≤k+1 := Nat.find_min' h (by rw [T.last]; simpa using hx.2)
  have hjpos : 0<j := by
    by_contra! h0
    have hz : j=0 := by omega
    rw [hz,T.zero] at hj
    exact (not_lt_of_ge hx.1) hj
  let i : Edge k := ⟨j-1,by omega⟩
  have hij : i.val+1=j := by dsimp [i]; omega
  have hi : T.times i.val≤x := le_of_not_gt (Nat.find_min h (show i.val<j by omega))
  have hend : x<T.times (i.val+1) := by rw [hij]; exact hj
  have hd : 0<T.times (i.val+1)-T.times i.val := sub_pos.mpr (interval_strict T i)
  let t : Time := ⟨(x-T.times i.val)/(T.times (i.val+1)-T.times i.val),
    div_nonneg (sub_nonneg.mpr hi) hd.le,(div_le_one hd).mpr (by linarith)⟩
  refine ⟨i,t,(div_lt_one hd).mpr (by linarith),?_⟩
  unfold value lerp
  dsimp [t]
  field_simp [hd.ne'] <;> ring

def toTarget : Domain k → AddCircle (period n) :=
  Quot.lift (fun s : Sample k => (value T s.1 s.2 : AddCircle (period n))) (by
    intro a b h
    cases h with
    | join i =>
      change (↑(value T i oneTime) : AddCircle (period n))=↑(value T (next i) zeroTime)
      rw [value_end,value_start]
      unfold next
      split
      · rfl
      · rename_i h
        have he : i.val+1=k+1 := by omega
        rw [he,T.last]
        change (↑(period n) : AddCircle (period n))=(↑(T.times 0) : AddCircle (period n))
        rw [T.zero,AddCircle.coe_period]
        rfl)

theorem toTarget_sample (i : Edge k) (t : Time) : toTarget T (sample i t)=(value T i t : AddCircle (period n)) := rfl

theorem toTarget_continuous : Continuous (toTarget T) := by
  apply continuous_quot_lift
  apply (AddCircle.continuous_mk' (period n)).comp
  have h₀ : Continuous (fun p : Sample k => T.times p.1.val) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge k => T.times i.val)).comp continuous_fst
  have h₁ : Continuous (fun p : Sample k => T.times (p.1.val+1)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge k => T.times (i.val+1))).comp continuous_fst
  have ht : Continuous (fun p : Sample k => p.2.val) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).mul h₀).add (ht.mul h₁)

theorem toTarget_injective : Function.Injective (toTarget T) := by
  intro x y he
  obtain ⟨i,t,ht,rfl⟩ := halfOpen x
  obtain ⟨j,u,hu,rfl⟩ := halfOpen y
  rw [toTarget_sample,toTarget_sample] at he
  have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (value_mem T i t ht) (value_mem T j u hu)).mp he
  obtain ⟨rfl,rfl⟩ := value_injective T ht hu he'
  rfl

theorem toTarget_surjective : Function.Surjective (toTarget T) := by
  intro x
  obtain ⟨a,ha,he⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨i,t,_,hv⟩ := value_surjective T a (by simpa using ha)
  exact ⟨sample i t,by rw [toTarget_sample,hv,he]⟩

def targetHomeo : Domain k ≃ₜ AddCircle (period n) :=
  (Equiv.ofBijective _ ⟨toTarget_injective T,toTarget_surjective T⟩).toHomeomorphOfContinuousClosed
    (toTarget_continuous T) (toTarget_continuous T).isClosedMap

def ordinary (n : ℕ) : Domain n ≃ₜ AddCircle (period n) :=
  (Equiv.ofBijective _ ⟨toAddCircle_injective n,toAddCircle_surjective n⟩).toHomeomorphOfContinuousClosed
    (continuous_toAddCircle n) (continuous_toAddCircle n).isClosedMap

def reparam : Domain k ≃ₜ Domain n := (targetHomeo T).trans (ordinary n).symm

theorem reparam_vertex (i : Edge k) (j : Edge n) (hj : T.times i.val=j.val) : reparam T (vertex i)=vertex j := by
  apply (ordinary n).injective
  change ordinary n ((ordinary n).symm (toTarget T (vertex i)))=ordinary n (vertex j)
  rw [Homeomorph.apply_symm_apply,vertex,toTarget_sample,value_start,hj]
  change ((j.val : ℝ) : AddCircle (period n))=↑(timeCoord j zeroTime)
  simp [timeCoord,zeroTime]

#print axioms value_injective
#print axioms value_surjective
#print axioms toTarget_continuous
#print axioms reparam
#print axioms reparam_vertex
end KnotGeometry.MarkedCircleSubdivision
