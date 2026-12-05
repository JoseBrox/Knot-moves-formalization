import KnotGeometry.SphereFilling
import KnotGeometry.HeightIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic

/-!
The domain of a polygonal circle is independently the quotient of
n+1 closed unit intervals with consecutive endpoints glued cyclically.
We prove that this domain is homeomorphic to the ordinary unit circle.
This does not use a polygon's spatial image or an assumed embedding.
-/

noncomputable section

open Set

namespace KnotGeometry.PolygonCycle

def zeroTime : Time := ⟨0,by simp⟩
def oneTime : Time := ⟨1,by simp⟩

abbrev Edge (n : Nat) := Fin (n+1)
abbrev Sample (n : Nat) := Edge n × Time

def next {n : Nat} (i : Edge n) : Edge n :=
  if h : i.val+1 < n+1 then ⟨i.val+1,h⟩ else 0

inductive Seam (n : Nat) : Sample n → Sample n → Prop where
  | join (i : Edge n) : Seam n (i,oneTime) (next i,zeroTime)

abbrev Domain (n : Nat) := Quot (Seam n)

def sample {n : Nat} (i : Edge n) (t : Time) : Domain n :=
  Quot.mk _ (i,t)

def vertex {n : Nat} (i : Edge n) : Domain n := sample i zeroTime

theorem sample_end {n : Nat} (i : Edge n) :
    sample i oneTime = vertex (next i) :=
  Quot.sound (Seam.join i)

theorem halfOpen {n : Nat} (q : Domain n) :
    ∃ (i : Edge n) (t : Time), t.val < 1 ∧ q = sample i t := by
  refine Quot.inductionOn q ?_
  rintro ⟨i,t⟩
  rcases lt_or_eq_of_le t.property.2 with h | h
  · exact ⟨i,t,h,rfl⟩
  · have e : t = oneTime := Subtype.ext h
    subst t
    exact ⟨next i,zeroTime,by norm_num [zeroTime],sample_end i⟩

def period (n : Nat) : ℝ := (n+1 : Nat)

theorem period_pos (n : Nat) : 0 < period n := by
  unfold period
  positivity

instance periodFact (n : Nat) : Fact (0 < period n) := ⟨period_pos n⟩

def timeCoord {n : Nat} (i : Edge n) (t : Time) : ℝ := (i.val : ℝ)+t.val

theorem time_seam {n : Nat} (i : Edge n) :
    (↑(timeCoord i oneTime) : AddCircle (period n)) =
      (↑(timeCoord (next i) zeroTime) : AddCircle (period n)) := by
  unfold next
  split
  · simp [timeCoord,oneTime,zeroTime,Nat.cast_add]
  · rename_i h
    have e : i.val+1 = n+1 := by omega
    have e' : (i.val : ℝ)+1 = period n := by
      unfold period
      exact_mod_cast e
    simpa [timeCoord,oneTime,zeroTime,e'] using
      (AddCircle.coe_period (p := period n))

def toAddCircle (n : Nat) : Domain n → AddCircle (period n) :=
  Quot.lift (fun s : Sample n => ↑(timeCoord s.1 s.2)) (by
    intro x y h
    cases h with
    | join i => exact time_seam i)

theorem continuous_toAddCircle (n : Nat) : Continuous (toAddCircle n) := by
  apply continuous_quot_lift
  have hi : Continuous (fun i : Edge n => (i.val : ℝ)) :=
    continuous_of_discreteTopology
  exact (AddCircle.continuous_mk' (period n)).comp
    ((hi.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))

theorem time_mem {n : Nat} (i : Edge n) (t : Time) (ht : t.val < 1) :
    timeCoord i t ∈ Ico 0 (0+period n) := by
  have hi : (i.val : ℝ)+1 ≤ period n := by
    have : i.val+1 ≤ n+1 := i.isLt
    unfold period
    exact_mod_cast this
  have hnon : 0 ≤ (i.val : ℝ) := by positivity
  unfold timeCoord
  exact ⟨by linarith [t.property.1],by linarith⟩

theorem time_inj {n : Nat} {i j : Edge n} {t u : Time}
    (ht : t.val < 1) (hu : u.val < 1) (h : timeCoord i t = timeCoord j u) :
    i = j ∧ t = u := by
  have hij : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · have h' : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      unfold timeCoord at h
      linarith [u.property.1]
    · exact he
    · have h' : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hgt
      unfold timeCoord at h
      linarith [t.property.1]
  have e : i = j := Fin.ext hij
  subst j
  refine ⟨rfl,Subtype.ext ?_⟩
  unfold timeCoord at h
  linarith

theorem toAddCircle_injective (n : Nat) : Function.Injective (toAddCircle n) := by
  intro x y h
  obtain ⟨i,t,ht,rfl⟩ := halfOpen x
  obtain ⟨j,u,hu,rfl⟩ := halfOpen y
  have he : timeCoord i t = timeCoord j u :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (time_mem i t ht) (time_mem j u hu)).mp h
  obtain ⟨rfl,rfl⟩ := time_inj ht hu he
  rfl

theorem toAddCircle_surjective (n : Nat) : Function.Surjective (toAddCircle n) := by
  intro x
  obtain ⟨a,ha,he⟩ := AddCircle.eq_coe_Ico x
  have hf₀ : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha.1
  have hf : (⌊a⌋ : ℝ) < period n := (Int.floor_le a).trans_lt ha.2
  have hf' : ⌊a⌋ < (n+1 : Nat) := by
    unfold period at hf
    exact_mod_cast hf
  let i : Edge n := ⟨⌊a⌋.toNat,by omega⟩
  have hi : (i.val : ℝ) = (⌊a⌋ : ℝ) := by
    change (↑(⌊a⌋.toNat) : ℝ) = _
    exact_mod_cast Int.toNat_of_nonneg hf₀
  let t : Time := ⟨a-(i.val : ℝ),by
    constructor
    · rw [hi]
      exact sub_nonneg.mpr (Int.floor_le a)
    · rw [hi]
      linarith [Int.lt_floor_add_one a]⟩
  refine ⟨sample i t,?_⟩
  change (↑(timeCoord i t) : AddCircle (period n)) = x
  have e : timeCoord i t = a := by
    unfold timeCoord t
    simp only
    ring
  rw [e,he]

/-- The parameter polygon is an actual topological circle. -/
def domainHomeo (n : Nat) : Domain n ≃ₜ Circle :=
  ((Equiv.ofBijective (toAddCircle n)
    ⟨toAddCircle_injective n,toAddCircle_surjective n⟩).toHomeomorphOfContinuousClosed
      (continuous_toAddCircle n) (continuous_toAddCircle n).isClosedMap).trans
    (AddCircle.homeomorphCircle (period_pos n).ne')

theorem vertex_injective (n : Nat) : Function.Injective (@vertex n) := by
  intro i j h
  have e := congrArg (toAddCircle n) h
  have ht : zeroTime.val < 1 := by norm_num [zeroTime]
  exact (time_inj ht ht
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (time_mem i zeroTime ht)
      (time_mem j zeroTime ht)).mp e)).1

#print axioms domainHomeo
#print axioms vertex_injective

end KnotGeometry.PolygonCycle
