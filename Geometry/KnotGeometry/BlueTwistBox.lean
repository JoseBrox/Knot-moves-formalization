import KnotGeometry.BlueTwistSlotMarks
import KnotGeometry.GeometricBraidBox

/-! A small oblique three-strand box for the marked A intervals.
The box is away from the band replacement. Its compatible B chart is
obtained by transporting this chart with the actual marked homeomorphism. -/
noncomputable section
namespace KnotGeometry.BlueTwistBox
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistSlotMarks BlueSourceExhaustion BlueSeparatedCore BlueExteriorEdges
open SlabMoves CollarStraightening VerticalHeightShear
open GeometricBraid GeometricBraidBox
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def u (p : R3) : ℝ := (5*p.1-3*p.2.1-734)/2
def strip : Set R3 := {p | u p∈Icc 0 1 ∧ p.2.1∈Icc 39 57}

def rawU (v : V) : ℤ := 5*v.x-3*v.y

def excluded (e : E panelA) : Prop :=
  (rawU (start panelA e)<734 ∧ rawU (finish panelA e)<734) ∨
  (736<rawU (start panelA e) ∧ 736<rawU (finish panelA e)) ∨
  ((start panelA e).y<39 ∧ (finish panelA e).y<39) ∨
  (57<(start panelA e).y ∧ 57<(finish panelA e).y) ∨
  ((start panelA e).x≤170 ∧ (finish panelA e).x≤170)
instance (e : E panelA) : Decidable (excluded e) := by unfold excluded; infer_instance

theorem edge_certificate : (edgeList panelA).all (fun e => decide
    (e=slotA 0 ∨ e=slotA 1 ∨ e=slotA 2 ∨ excluded e))=true := by decide +kernel

private theorem lerp_lt {a b k : ℝ} (ha : a<k) (hb : b<k) (t : Time) : lerp a b t.val<k :=
  (lerp_bounds a b t).2.trans_lt (max_lt ha hb)
private theorem lt_lerp {a b k : ℝ} (ha : k<a) (hb : k<b) (t : Time) : k<lerp a b t.val :=
  (lt_min ha hb).trans_le (lerp_bounds a b t).1

/-- The finite certificate excludes every other edge on the entire
closed strip, including its boundary. -/
theorem strip_slot (e : E panelA) (t : Time) (h : linkMap panelA (sampleLink panelA e t)∈strip) :
    ∃ i : Slot,e=slotA i := by
  have he := of_decide_eq_true (List.all_eq_true.mp edge_certificate e (edgeList_complete _ e))
  rcases he with he|he|he|he
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩
  · exact ⟨2,he⟩
  exfalso
  rw [sample_value] at h
  have hx : (segment (start panelA e) (finish panelA e) t).1=lerp (start panelA e).x (finish panelA e).x t.val := rfl
  have hy : (segment (start panelA e) (finish panelA e) t).2.1=lerp (start panelA e).y (finish panelA e).y t.val := rfl
  have hu : 5*(segment (start panelA e) (finish panelA e) t).1-3*(segment (start panelA e) (finish panelA e) t).2.1=
      lerp (rawU (start panelA e):ℝ) (rawU (finish panelA e):ℝ) t.val := by rw [hx,hy]; simp [rawU,lerp]; ring
  have h₀ : 734≤lerp (rawU (start panelA e):ℝ) (rawU (finish panelA e):ℝ) t.val := by rw [← hu]; exact (by have := h.1.1; dsimp [u] at this; linarith)
  have h₁ : lerp (rawU (start panelA e):ℝ) (rawU (finish panelA e):ℝ) t.val≤736 := by rw [← hu]; exact (by have := h.1.2; dsimp [u] at this; linarith)
  rcases he with he|he|he|he|he
  · exact (not_lt_of_ge h₀) (lerp_lt (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · exact (not_lt_of_ge h₁) (lt_lerp (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · exact (not_lt_of_ge h.2.1) (lerp_lt (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · exact (not_lt_of_ge h.2.2) (lt_lerp (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · have hh := (lerp_bounds (start panelA e).x (finish panelA e).x t).2.trans (max_le (by exact_mod_cast he.1) (by exact_mod_cast he.2) : max ((start panelA e).x:ℝ) (finish panelA e).x≤170)
    rw [← hx] at hh
    rw [← hu] at h₀
    linarith [h.2.1]

def time (i : Slot) (s : Time) : Time := ⟨[ (8-s.val)/15, (2+s.val)/25, (8-s.val)/25 ].getD i.val 0, by
  have h := s.property
  fin_cases i <;> simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;> constructor <;> linarith [h.1,h.2]⟩

def physical (i : Slot) (s : Time) : R3 := linkMap panelA (sampleLink panelA (slotA i) (time i s))

def laneOf (i : Slot) : Lane := ![2,0,1] i

theorem lane_surjective : Function.Surjective laneOf := by decide +kernel

/-- The three isolated intervals in oblique coordinates. -/
theorem slot_formula (i : Slot) (t : Time) :
    linkMap panelA (sampleLink panelA (slotA i) t)=
      [(180,50+10*t.val,-1+2*t.val),(170+10*t.val,40,1),(180-10*t.val,50,1)].getD i.val (0,0,0) := by
  have hs : start panelA (slotA i)=[⟨180,50,-1,-8,false⟩,⟨170,40,1,10,false⟩,⟨180,50,1,8,false⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  have hf : finish panelA (slotA i)=[⟨180,60,1,1,false⟩,⟨180,40,1,9,true⟩,⟨170,50,1,11,true⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  rw [sample_value,hs,hf]
  fin_cases i <;> norm_num [PolygonRealization.segment,lerp,List.getD] <;> ring_nf <;> simp

theorem physical_formula (i : Slot) (s : Time) :
    physical i s=[(180,(166-2*s.val)/3,(1-2*s.val)/15),((854+2*s.val)/5,40,1),((884+2*s.val)/5,50,1)].getD i.val (0,0,0) := by
  rw [physical,slot_formula]
  fin_cases i <;> norm_num [time,List.getD] <;> ring_nf <;> simp

theorem physical_u (i : Slot) (s : Time) : u (physical i s)=s.val := by
  rw [physical_formula]
  fin_cases i <;> norm_num [u,List.getD] <;> ring

theorem physical_strip (i : Slot) (s : Time) : physical i s∈strip := by
  refine ⟨physical_u i s ▸ s.property,?_⟩
  rw [physical_formula]
  have h := s.property
  fin_cases i <;> simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;> constructor <;> linarith [h.1,h.2]

theorem strip_parameter (i : Slot) (t : Time) (h : linkMap panelA (sampleLink panelA (slotA i) t)∈strip) :
    ∃ s : Time, linkMap panelA (sampleLink panelA (slotA i) t)=physical i s := by
  let s : Time := ⟨u (linkMap panelA (sampleLink panelA (slotA i) t)),h.1⟩
  refine ⟨s,?_⟩
  have he : time i s=t := by
    apply Subtype.ext
    have hs : s.val=u (linkMap panelA (sampleLink panelA (slotA i) t)) := rfl
    rw [slot_formula] at hs
    fin_cases i <;> norm_num [time,u,List.getD] at hs ⊢ <;> linarith
  rw [physical,he]

theorem physical_black (i : Slot) (s : Time) : physical i s∈physicalBlack := by
  apply exterior_subset
  refine ⟨pair panelA 2 (slotA i),(mem_rows _ _ _ _).mpr ⟨slotA i,slot_outer i,rfl⟩,time i s,arc_source _ _ _⟩

-- All local band-sum mesh points have x at most 40, so the strip
-- cannot meet the new band or its local attachments.
theorem local_off (p : R3) (hp : p∈BlueLocalArcPaths.sourceLocal) : p∉strip := by
  rintro h
  obtain ⟨⟨i,t⟩,rfl⟩ := hp
  have hvertex (v : BlueLocalMeshData.V) : (BlueLocalArcPaths.sourcePoint v).1≤40 := by
    rw [BlueLocalArcPaths.source_point]
    fin_cases v <;> norm_num [BlueLocalArcPaths.sourceCoords,List.getD]
  have hx : (BlueLocalArcPaths.sourceArc i t).1≤40 := by
    change lerp (BlueLocalArcPaths.sourcePoint (BlueLocalArcPaths.a i)).1 (BlueLocalArcPaths.sourcePoint (BlueLocalArcPaths.b i)).1 t.val≤40
    exact (lerp_bounds _ _ t).2.trans (max_le (hvertex _) (hvertex _))
  have hu := h.1.1
  change 0≤(5*(BlueLocalArcPaths.sourceArc i t).1-3*(BlueLocalArcPaths.sourceArc i t).2.1-734)/2 at hu
  linarith [h.2.1]

def allSource : Set R3 := physicalBlack ∪ original 2

theorem strip_exhaustion : allSource ∩ strip=range (fun q : Slot×Time => physical q.1 q.2) := by
  ext p
  constructor
  · rintro ⟨hp,hp'⟩
    have hp : p∈geom blackOuter ∪ geom redOuter := by
      change p∈physicalBlack ∪ original 2 at hp
      rw [black_exhaustion,red_exhaustion] at hp
      rcases hp with (h|h)|h
      · exact Or.inl h
      · exact (local_off p h hp').elim
      · exact Or.inr h
    have he : ∃ e : E panelA,∃ t : Time,linkMap panelA (sampleLink panelA e t)=p := by
      rcases hp with hp|hp <;> obtain ⟨v,hv,t,rfl⟩ := hp <;> obtain ⟨e,_,rfl⟩ := (mem_rows _ _ _ _).mp hv <;> exact ⟨e,t,(arc_source _ _ _).symm⟩
    obtain ⟨e,t,rfl⟩ := he
    obtain ⟨i,rfl⟩ := strip_slot e t hp'
    obtain ⟨s,hs⟩ := strip_parameter i t hp'
    exact ⟨(i,s),hs.symm⟩
  · rintro ⟨⟨i,s⟩,rfl⟩
    exact ⟨Or.inl (physical_black i s),physical_strip i s⟩

#print axioms strip_slot
#print axioms physical_formula
#print axioms strip_parameter
#print axioms strip_exhaustion
end KnotGeometry.BlueTwistBox
