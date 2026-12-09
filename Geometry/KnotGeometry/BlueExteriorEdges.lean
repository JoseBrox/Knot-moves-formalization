import KnotGeometry.BlueLocalArcAmbient
import KnotGeometry.BlueSpliceData

/-! Read selected polygon edges as finite lists of integer endpoint pairs
in common doubled-height coordinates. A finite equality of endpoint
lists up to membership implies equality of the entire real edge sets. -/
noncomputable section
namespace KnotGeometry.BlueExteriorEdges
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSpliceData BlueLocalMeshAmbient
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev Z3 := ℤ × ℤ × ℤ
abbrev Pair := Z3 × Z3

def coord (k : ℤ) (v : V) : Z3 := (v.x,v.y,k*v.z)
def pair (L : Link) (k : ℤ) (e : E L) : Pair := (coord k (start L e),coord k (finish L e))
def rows (L : Link) (k : ℤ) (sel : ℕ → ℕ → Bool) : List Pair :=
  ((edgeList L).filter (fun e => sel e.1.val e.2.val)).map (pair L k)

def val (p : Z3) : R3 := (p.1,p.2.1,(p.2.2:ℝ)/2)
def arc (e : Pair) (t : Time) : R3 :=
  (lerp (val e.1).1 (val e.2).1 t.val,lerp (val e.1).2.1 (val e.2).2.1 t.val,
    lerp (val e.1).2.2 (val e.2).2.2 t.val)
def geom (es : List Pair) : Set R3 := {p | ∃ e∈es,∃ t : Time,arc e t=p}

def half (p : R3) : R3 := (p.1,p.2.1,p.2.2/2)

theorem arc_source (L : Link) (e : E L) (t : Time) :
    arc (pair L 2 e) t=linkMap L (sampleLink L e t) := by
  rw [sample_value]
  simp [arc,pair,coord,val,PolygonRealization.segment,lerp]

theorem arc_target (L : Link) (e : E L) (t : Time) :
    arc (pair L 1 e) t=half (linkMap L (sampleLink L e t)) := by
  rw [sample_value]
  simp [arc,pair,coord,val,PolygonRealization.segment,half,lerp]
  ring

theorem mem_rows (L : Link) (k : ℤ) (sel : ℕ → ℕ → Bool) (x : Pair) :
    x∈rows L k sel ↔ ∃ e : E L,sel e.1.val e.2.val=true ∧ pair L k e=x := by
  unfold rows
  simp only [List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨e,⟨_,h⟩,rfl⟩; exact ⟨e,h,rfl⟩
  · rintro ⟨e,h,rfl⟩; exact ⟨e,⟨edgeList_complete L e,h⟩,rfl⟩

theorem geom_congr (es fs : List Pair) (h : es.toFinset=fs.toFinset) : geom es=geom fs := by
  ext p
  simp only [geom,mem_setOf_eq,← List.mem_toFinset]
  rw [h]

def sourceBlack (c i : ℕ) : Bool := (c==0 && i != 44) || (c==1 && i != 68 && i != 69)
def targetBlack (c i : ℕ) : Bool := decide (c = 0 ∧ (i < 11 ∨ 14 < i) ∧ (i < 85 ∨ 91 < i))
def sourceRed (c _ : ℕ) : Bool := c==3
def targetRed (c _ : ℕ) : Bool := c==1

def blackOuter := rows panelA 2 sourceBlack
def redOuter := rows panelA 2 sourceRed

theorem black_equal : blackOuter.toFinset=(rows splice 1 targetBlack).toFinset := by decide +kernel

theorem red_equal : redOuter.toFinset=(rows splice 1 targetRed).toFinset := by decide +kernel

theorem black_geom : geom blackOuter=geom (rows splice 1 targetBlack) := geom_congr _ _ black_equal
theorem red_geom : geom redOuter=geom (rows splice 1 targetRed) := geom_congr _ _ red_equal

/-- Every exterior edge is entirely on one closed side of the open
comparison rectangle, as certified from its two integer endpoints. -/
def off (e : Pair) : Prop :=
  (e.1.1≤20 ∧ e.2.1≤20) ∨ (40≤e.1.1 ∧ 40≤e.2.1) ∨
    (e.1.2.1≤90 ∧ e.2.2.1≤90) ∨ (210≤e.1.2.1 ∧ 210≤e.2.2.1)
instance (e : Pair) : Decidable (off e) := by unfold off; infer_instance

theorem off_sound (e : Pair) (h : off e) (t : Time) : projection (arc e t)∉boxInterior := by
  rintro ⟨⟨hx,hx'⟩,hy,hy'⟩
  change 20<lerp (e.1.1:ℝ) (e.2.1:ℝ) t.val at hx
  change lerp (e.1.1:ℝ) (e.2.1:ℝ) t.val<40 at hx'
  change 90<lerp (e.1.2.1:ℝ) (e.2.2.1:ℝ) t.val at hy
  change lerp (e.1.2.1:ℝ) (e.2.2.1:ℝ) t.val<210 at hy'
  rcases h with h|h|h|h
  · have hh := (lerp_bounds (e.1.1:ℝ) (e.2.1:ℝ) t).2
    exact (not_lt_of_ge (hh.trans (max_le (by exact_mod_cast h.1) (by exact_mod_cast h.2)))) hx
  · have hh := (lerp_bounds (e.1.1:ℝ) (e.2.1:ℝ) t).1
    exact (not_lt_of_ge ((le_min (by exact_mod_cast h.1) (by exact_mod_cast h.2)).trans hh)) hx'
  · have hh := (lerp_bounds (e.1.2.1:ℝ) (e.2.2.1:ℝ) t).2
    exact (not_lt_of_ge (hh.trans (max_le (by exact_mod_cast h.1) (by exact_mod_cast h.2)))) hy
  · have hh := (lerp_bounds (e.1.2.1:ℝ) (e.2.2.1:ℝ) t).1
    exact (not_lt_of_ge ((le_min (by exact_mod_cast h.1) (by exact_mod_cast h.2)).trans hh)) hy'

theorem black_off_cert : blackOuter.all (fun e=>decide (off e))=true := by decide +kernel
theorem red_off_cert : redOuter.all (fun e=>decide (off e))=true := by decide +kernel

theorem black_off (p : R3) (hp : p∈geom blackOuter) : projection p∉boxInterior := by
  obtain ⟨e,he,t,rfl⟩ := hp
  exact off_sound e (of_decide_eq_true (List.all_eq_true.mp black_off_cert e he)) t

theorem red_off (p : R3) (hp : p∈geom redOuter) : projection p∉boxInterior := by
  obtain ⟨e,he,t,rfl⟩ := hp
  exact off_sound e (of_decide_eq_true (List.all_eq_true.mp red_off_cert e he)) t

#print axioms arc_source
#print axioms arc_target
#print axioms mem_rows
#print axioms black_equal
#print axioms red_equal
#print axioms black_geom
#print axioms red_geom
#print axioms off_sound
#print axioms black_off
#print axioms red_off
end KnotGeometry.BlueExteriorEdges
