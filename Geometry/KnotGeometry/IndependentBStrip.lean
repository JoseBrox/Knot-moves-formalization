import KnotGeometry.BlueTwistBox

/-! Independent three-strand strip in B. The exact finite exclusion
certificate includes every other edge of both original components. -/
noncomputable section
namespace KnotGeometry.IndependentBStrip
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistSlotMarks BlueSourceExhaustion
open GeometricBraid GeometricBraidBox
set_option maxHeartbeats 1500000

def u (p : R3) : ℝ := (159-p.1-2*p.2.1)/2
def strip : Set R3 := {p | u p∈Icc 0 1 ∧ p.1∈Icc (79/2) 61}
def rawU (p : V) : ℤ := p.x+2*p.y

def excluded (e : E panelB) : Prop :=
  (rawU (start panelB e)<157 ∧ rawU (finish panelB e)<157) ∨
  (159<rawU (start panelB e) ∧ 159<rawU (finish panelB e)) ∨
  (2*(start panelB e).x<79 ∧ 2*(finish panelB e).x<79) ∨
  (61<(start panelB e).x ∧ 61<(finish panelB e).x) ∨
  (60≤(start panelB e).y ∧ 60≤(finish panelB e).y)
instance (e : E panelB) : Decidable (excluded e) := by unfold excluded; infer_instance

theorem edge_certificate : (edgeList panelB).all (fun e => decide
    (e=slotB 0 ∨ e=slotB 1 ∨ e=slotB 2 ∨ excluded e))=true := by decide +kernel

private theorem lerp_lt {a b k : ℝ} (ha : a<k) (hb : b<k) (t : Time) : lerp a b t.val<k :=
  (lerp_bounds a b t).2.trans_lt (max_lt ha hb)
private theorem lt_lerp {a b k : ℝ} (ha : k<a) (hb : k<b) (t : Time) : k<lerp a b t.val :=
  (lt_min ha hb).trans_le (lerp_bounds a b t).1

/-- The finite check controls the whole affine segments, not only their vertices. -/
theorem strip_slot (e : E panelB) (t : Time) (h : linkMap panelB (sampleLink panelB e t)∈strip) :
    ∃ i : Slot,e=slotB i := by
  have he := of_decide_eq_true (List.all_eq_true.mp edge_certificate e (edgeList_complete _ e))
  rcases he with he|he|he|he
  · exact ⟨0,he⟩
  · exact ⟨1,he⟩
  · exact ⟨2,he⟩
  exfalso
  rw [sample_value] at h
  have hx : (segment (start panelB e) (finish panelB e) t).1=lerp (start panelB e).x (finish panelB e).x t.val := rfl
  have hy : (segment (start panelB e) (finish panelB e) t).2.1=lerp (start panelB e).y (finish panelB e).y t.val := rfl
  have hu : (segment (start panelB e) (finish panelB e) t).1+2*(segment (start panelB e) (finish panelB e) t).2.1=
      lerp (rawU (start panelB e):ℝ) (rawU (finish panelB e):ℝ) t.val := by rw [hx,hy]; simp [rawU,lerp]; ring
  have h₀ : 157≤lerp (rawU (start panelB e):ℝ) (rawU (finish panelB e):ℝ) t.val := by rw [← hu]; have := h.1.2; dsimp [u] at this; linarith
  have h₁ : lerp (rawU (start panelB e):ℝ) (rawU (finish panelB e):ℝ) t.val≤159 := by rw [← hu]; have := h.1.1; dsimp [u] at this; linarith
  rcases he with he|he|he|he|he
  · exact (not_lt_of_ge h₀) (lerp_lt (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · exact (not_lt_of_ge h₁) (lt_lerp (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · have ha : 2*((start panelB e).x:ℝ)<79 := by exact_mod_cast he.1
    have hb : 2*((finish panelB e).x:ℝ)<79 := by exact_mod_cast he.2
    exact (not_lt_of_ge h.2.1) (lerp_lt (by linarith) (by linarith) t)
  · exact (not_lt_of_ge h.2.2) (lt_lerp (by exact_mod_cast he.1) (by exact_mod_cast he.2) t)
  · have hh := (le_min (by exact_mod_cast he.1) (by exact_mod_cast he.2) : (60:ℝ)≤min ((start panelB e).y:ℝ) (finish panelB e).y).trans (lerp_bounds _ _ t).1
    rw [← hy] at hh
    rw [← hu] at h₁
    linarith [h.2.1]

def time (i : Slot) (s : Time) : Time := ⟨[(9-2*s.val)/20,(1+2*s.val)/20,(9-2*s.val)/20].getD i.val 0, by
  have h := s.property
  fin_cases i <;> simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] <;> constructor <;> linarith [h.1,h.2]⟩

def physical (i : Slot) (s : Time) : R3 := linkMap panelB (sampleLink panelB (slotB i) (time i s))

theorem slot_formula (i : Slot) (t : Time) :
    linkMap panelB (sampleLink panelB (slotB i) t)=
      [(50+20*t.val,50,-1+2*t.val),(40,60-10*t.val,1),(50,50+10*t.val,1)].getD i.val (0,0,0) := by
  have hs : start panelB (slotB i)=[⟨50,50,-1,-8,false⟩,⟨40,60,1,10,false⟩,⟨50,50,1,8,false⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  have hf : finish panelB (slotB i)=[⟨70,50,1,1,false⟩,⟨40,50,1,9,true⟩,⟨50,60,1,11,true⟩].getD i.val ⟨0,0,0,0,false⟩ := by fin_cases i <;> decide +kernel
  rw [sample_value,hs,hf]
  fin_cases i <;> norm_num [PolygonRealization.segment,lerp,List.getD] <;> ring_nf <;> simp

theorem physical_formula (i : Slot) (s : Time) :
    physical i s=[(59-2*s.val,50,(-1-2*s.val)/10),(40,119/2-s.val,1),(50,109/2-s.val,1)].getD i.val (0,0,0) := by
  rw [physical,slot_formula]
  fin_cases i <;> norm_num [time,List.getD] <;> ring_nf <;> simp

theorem physical_u (i : Slot) (s : Time) : u (physical i s)=s.val := by
  rw [physical_formula]
  fin_cases i <;> norm_num [u,List.getD] <;> ring

theorem physical_strip (i : Slot) (s : Time) : physical i s∈strip := by
  refine ⟨physical_u i s ▸ s.property,?_⟩
  rw [physical_formula]
  have h := s.property
  fin_cases i <;> simp only [List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] <;> constructor <;> linarith [h.1,h.2]

theorem strip_parameter (i : Slot) (t : Time) (h : linkMap panelB (sampleLink panelB (slotB i) t)∈strip) :
    ∃ s : Time,linkMap panelB (sampleLink panelB (slotB i) t)=physical i s := by
  let s : Time := ⟨u (linkMap panelB (sampleLink panelB (slotB i) t)),h.1⟩
  refine ⟨s,?_⟩
  have he : time i s=t := by
    apply Subtype.ext
    have hs : s.val=u (linkMap panelB (sampleLink panelB (slotB i) t)) := rfl
    rw [slot_formula] at hs
    fin_cases i <;> norm_num [time,u,List.getD] at hs ⊢ <;> linarith
  rw [physical,he]

def allB : Set R3 := component panelB ⟨0,by decide⟩ ∪ component panelB ⟨1,by decide⟩

theorem physical_black (i : Slot) (s : Time) : physical i s∈component panelB ⟨0,by decide⟩ :=
  (component_iff _ _ _).mpr ⟨slotB i,rfl,time i s,rfl⟩

theorem strip_exhaustion : allB ∩ strip=range (fun q : Slot×Time => physical q.1 q.2) := by
  ext p
  constructor
  · rintro ⟨hp,hp'⟩
    have he : ∃ e : E panelB,∃ t : Time,linkMap panelB (sampleLink panelB e t)=p := by
      rcases hp with hp|hp <;> obtain ⟨e,_,t,h⟩ := (component_iff _ _ _).mp hp <;> exact ⟨e,t,h⟩
    obtain ⟨e,t,rfl⟩ := he
    obtain ⟨i,rfl⟩ := strip_slot e t hp'
    obtain ⟨s,hs⟩ := strip_parameter i t hp'
    exact ⟨(i,s),hs.symm⟩
  · rintro ⟨⟨i,s⟩,rfl⟩
    exact ⟨Or.inl (physical_black i s),physical_strip i s⟩

#print axioms edge_certificate
#print axioms strip_slot
#print axioms physical_formula
#print axioms strip_exhaustion
end KnotGeometry.IndependentBStrip
