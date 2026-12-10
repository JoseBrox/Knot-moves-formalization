import KnotGeometry.BlueIndependentStripCharts

/-! Exact whole-edge exclusion for the wider independent planar strips.
 The certificate is finite, but its soundness uses affine interpolation
 on every real edge parameter. The strips contain just the three marked
 lanes, including their two complete transverse end cuts. -/
noncomputable section
namespace KnotGeometry.IndependentWideStrips
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueIndependentStripCharts SmoothStripChart
open BlueTwistSlotMarks BlueSpliceData GeometricBraid SmoothThreeLane
open BlueTwistBox (laneOf lane_surjective)
set_option maxHeartbeats 1500000

structure Test where
  a : ℤ
  b : ℤ
  c : ℤ

def Test.z (T : Test) (p : V) : ℤ := T.a*p.x+T.b*p.y+T.c
def Test.real (T : Test) (p : R2) : ℝ := T.a*p.1+T.b*p.2+T.c

theorem test_segment (T : Test) (p q : V) (t : Time) :
    T.real (projection (segment p q t))=lerp (T.z p:ℝ) (T.z q:ℝ) t.val := by
  simp [Test.real,Test.z,projection,PolygonRealization.segment,lerp]; ring

def testsA : Fin 5 → Test := ![⟨10,-6,-1467⟩,⟨-10,6,1473⟩,⟨0,1,-39⟩,⟨0,-1,57⟩,⟨10,0,-1701⟩]
def testsB : Fin 5 → Test := ![⟨2,4,-313⟩,⟨-2,-4,321⟩,⟨2,0,-79⟩,⟨-1,0,61⟩,⟨0,-20,1199⟩]

def excluded (L : Link) (tests : Fin 5 → Test) (e : E L) : Prop :=
  ∃ i : Fin 5,(tests i).z (start L e)<0 ∧ (tests i).z (finish L e)<0
instance (L : Link) (tests : Fin 5 → Test) (e : E L) : Decidable (excluded L tests e) := by unfold excluded Test.z; infer_instance

theorem A_certificate : (edgeList splice).all (fun e => decide
    (e=slotSplice 0 ∨ e=slotSplice 1 ∨ e=slotSplice 2 ∨ excluded splice testsA e))=true := by decide +kernel

theorem B_certificate : (edgeList panelB).all (fun e => decide
    (e=slotB 0 ∨ e=slotB 1 ∨ e=slotB 2 ∨ excluded panelB testsB e))=true := by decide +kernel

theorem insideA (p : R2) (hp : p∈stripA) (i : Fin 5) : 0≤(testsA i).real p := by
  have hu : (-1/40:ℝ)≤uA p ∧ uA p≤41/40 := hp.1
  have hv : (39:ℝ)≤p.2 ∧ p.2≤57 := hp.2
  unfold uA at hu
  fin_cases i <;> norm_num [testsA,Test.real,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem insideB (p : R2) (hp : p∈stripB) (i : Fin 5) : 0≤(testsB i).real p := by
  have hu : (-1/40:ℝ)≤uB p ∧ uB p≤41/40 := hp.1
  have hv : (79/2:ℝ)≤p.1 ∧ p.1≤61 := hp.2
  unfold uB at hu
  fin_cases i <;> norm_num [testsB,Test.real,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem excludes_segment (L : Link) (tests : Fin 5 → Test) (S : Set R2)
    (hS : ∀ p∈S,∀ i,0≤(tests i).real p) (e : E L) (he : excluded L tests e) (t : Time) :
    projection (linkMap L (sampleLink L e t))∉S := by
  intro h
  obtain ⟨i,h₁,h₂⟩ := he
  have hz := hS _ h i
  rw [sample_value,test_segment] at hz
  have hp : ((tests i).z (start L e):ℝ)<0 := by exact_mod_cast h₁
  have hq : ((tests i).z (finish L e):ℝ)<0 := by exact_mod_cast h₂
  exact (not_lt_of_ge hz) ((lerp_bounds _ _ t).2.trans_lt (max_lt hp hq))

theorem A_slot (e : E splice) (t : Time) (h : projection (linkMap splice (sampleLink splice e t))∈stripA) :
    ∃ i : Slot,e=slotSplice i := by
  rcases of_decide_eq_true (List.all_eq_true.mp A_certificate e (edgeList_complete _ e)) with h₀|h₁|h₂|he
  · exact ⟨0,h₀⟩
  · exact ⟨1,h₁⟩
  · exact ⟨2,h₂⟩
  · exact (excludes_segment splice testsA stripA insideA e he t h).elim

theorem B_slot (e : E panelB) (t : Time) (h : projection (linkMap panelB (sampleLink panelB e t))∈stripB) :
    ∃ i : Slot,e=slotB i := by
  rcases of_decide_eq_true (List.all_eq_true.mp B_certificate e (edgeList_complete _ e)) with h₀|h₁|h₂|he
  · exact ⟨0,h₀⟩
  · exact ⟨1,h₁⟩
  · exact ⟨2,h₂⟩
  · exact (excludes_segment panelB testsB stripB insideB e he t h).elim

def timeA (i : Slot) (s : Base) : Time := ⟨[(8-s.val)/15,(2+s.val)/25,(8-s.val)/25].getD i.val 0,by
  have hs : (-1/40:ℝ)≤s.val ∧ s.val≤41/40 := s.property
  fin_cases i <;> simp only [List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] <;> constructor <;> linarith [hs.1,hs.2]⟩
def timeB (i : Slot) (s : Base) : Time := ⟨[(9-2*s.val)/20,(1+2*s.val)/20,(9-2*s.val)/20].getD i.val 0,by
  have hs : (-1/40:ℝ)≤s.val ∧ s.val≤41/40 := s.property
  fin_cases i <;> simp only [List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] <;> constructor <;> linarith [hs.1,hs.2]⟩

def lanePoint (i : Slot) (s : Base) : Rect := (s,⟨lane (laneOf i)-SmoothStripChart.center,by fin_cases i <;> norm_num [laneOf,lane,Matrix.cons_val_zero,Matrix.cons_val_succ]⟩)
theorem lane_middle (i : Slot) (s : Base) : (lanePoint i s).2.val∈Icc (-a) a := by
  fin_cases i <;> norm_num [lanePoint,laneOf,lane,Matrix.cons_val_zero,Matrix.cons_val_succ]

/-- The spatial lane formula uses the actual splice height divided by
 two; its projection is exactly the independent A strip chart. -/
theorem splice_formula (i : Slot) (t : Time) : linkMap splice (sampleLink splice (slotSplice i) t)=
    [(180,50+10*t.val,-2+4*t.val),(170+10*t.val,40,2),(180-10*t.val,50,2)].getD i.val (0,0,0) := by
  have hs : start splice (slotSplice i)=[⟨180,50,-2,-8,false⟩,⟨170,40,2,10,false⟩,⟨180,50,2,8,false⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  have hf : finish splice (slotSplice i)=[⟨180,60,2,1,false⟩,⟨180,40,2,9,true⟩,⟨170,50,2,11,true⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  rw [sample_value,hs,hf]
  fin_cases i <;> norm_num [PolygonRealization.segment,lerp,List.getD] <;> ring_nf <;> simp

theorem chartA_lane (i : Slot) (s : Base) :
    chartA.map (lanePoint i s)=projection (linkMap splice (sampleLink splice (slotSplice i) (timeA i s))) := by
  rw [germA _ (lane_middle i s) 0,splice_formula]
  change projection (BlueSmoothBoxes.coordA (forward BlueSmoothBoxes.kA BlueSmoothBoxes.hA (s.val,(lanePoint i s).2.val+SmoothStripChart.center,0)))=_
  rw [show (lanePoint i s).2.val+SmoothStripChart.center=lane (laneOf i) by change lane (laneOf i)-SmoothStripChart.center+SmoothStripChart.center=_; ring,lane_forward]
  fin_cases i <;> norm_num [laneOf,BlueSmoothBoxes.coordA,BlueSmoothBoxes.kA,BlueSmoothBoxes.hA,timeA,List.getD,projection] <;> ring_nf <;> simp

theorem chartB_lane (i : Slot) (s : Base) :
    chartB.map (lanePoint i s)=projection (linkMap panelB (sampleLink panelB (slotB i) (timeB i s))) := by
  rw [germB _ (lane_middle i s) 0,IndependentBStrip.slot_formula]
  change projection (BlueSmoothBoxes.coordB (forward BlueSmoothBoxes.kB BlueSmoothBoxes.hB (s.val,(lanePoint i s).2.val+SmoothStripChart.center,0)))=_
  rw [show (lanePoint i s).2.val+SmoothStripChart.center=lane (laneOf i) by change lane (laneOf i)-SmoothStripChart.center+SmoothStripChart.center=_; ring,lane_forward]
  fin_cases i <;> norm_num [laneOf,BlueSmoothBoxes.coordB,BlueSmoothBoxes.kB,BlueSmoothBoxes.hB,timeB,List.getD,projection] <;> ring_nf <;> simp

theorem A_parameter (i : Slot) (t : Time) (h : projection (linkMap splice (sampleLink splice (slotSplice i) t))∈stripA) :
    ∃ s : Base,t=timeA i s := by
  let s : Base := ⟨uA (projection (linkMap splice (sampleLink splice (slotSplice i) t))),h.1⟩
  refine ⟨s,Subtype.ext ?_⟩
  have he : s.val=uA (projection (linkMap splice (sampleLink splice (slotSplice i) t))) := rfl
  rw [splice_formula] at he
  fin_cases i <;> norm_num [uA,projection,timeA,List.getD] at he ⊢ <;> linarith

theorem B_parameter (i : Slot) (t : Time) (h : projection (linkMap panelB (sampleLink panelB (slotB i) t))∈stripB) :
    ∃ s : Base,t=timeB i s := by
  let s : Base := ⟨uB (projection (linkMap panelB (sampleLink panelB (slotB i) t))),h.1⟩
  refine ⟨s,Subtype.ext ?_⟩
  have he : s.val=uB (projection (linkMap panelB (sampleLink panelB (slotB i) t))) := rfl
  rw [IndependentBStrip.slot_formula] at he
  fin_cases i <;> norm_num [uB,projection,timeB,List.getD] at he ⊢ <;> linarith

def lanes : Set Rect := range (fun q : Slot×Base => lanePoint q.1 q.2)
def projected (L : Link) : Set R2 := range (projection ∘ linkMap L)

theorem A_exhaustion : projected splice∩stripA=chartA.map '' lanes := by
  ext p; constructor
  · rintro ⟨⟨q,rfl⟩,hp⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink splice q
    obtain ⟨i,rfl⟩ := A_slot e t hp
    obtain ⟨s,rfl⟩ := A_parameter i t hp
    exact ⟨lanePoint i s,⟨(i,s),rfl⟩,chartA_lane i s⟩
  · rintro ⟨_,⟨⟨i,s⟩,rfl⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [chartA_lane]; exact ⟨sampleLink splice (slotSplice i) (timeA i s),rfl⟩
    · rw [← rangeA]; exact ⟨_,rfl⟩

theorem B_exhaustion : projected panelB∩stripB=chartB.map '' lanes := by
  ext p; constructor
  · rintro ⟨⟨q,rfl⟩,hp⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink panelB q
    obtain ⟨i,rfl⟩ := B_slot e t hp
    obtain ⟨s,rfl⟩ := B_parameter i t hp
    exact ⟨lanePoint i s,⟨(i,s),rfl⟩,chartB_lane i s⟩
  · rintro ⟨_,⟨⟨i,s⟩,rfl⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [chartB_lane]; exact ⟨sampleLink panelB (slotB i) (timeB i s),rfl⟩
    · rw [← rangeB]; exact ⟨_,rfl⟩

#print axioms A_certificate
#print axioms B_certificate
#print axioms A_slot
#print axioms B_slot
#print axioms chartA_lane
#print axioms chartB_lane
#print axioms A_exhaustion
#print axioms B_exhaustion
end KnotGeometry.IndependentWideStrips
