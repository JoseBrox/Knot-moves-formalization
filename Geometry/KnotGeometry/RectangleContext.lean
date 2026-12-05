import KnotGeometry.SourcePassages

/-! Exact projected rectangle context for both surgery disks, including
the parts of each marked arc outside the small crossing bicollar.
The finite test treats every non-boundary edge of the source polygon.
The theorem is a complete real-parameter classification on half-open
edges, so that a vertex is counted precisely once. This does not yet
identify the checker replacement or band with these projected paths. -/
noncomputable section
namespace KnotGeometry.RectangleContext
open Set PolygonCycle PolygonRealization GraphDisks PanelDisks Figure2Realizations

inductive Claim where
  | full
  | startOnly
  | outside
  deriving DecidableEq, Repr

def Claim.ok (g : Rectangle) (a b : V) : Claim → Prop
  | .full => g.insideQ (vQ a) ∧ g.insideQ (vQ b)
  | .startOnly => g.insideQ (vQ a) ∧ strictlyOutside g (vQ a) (vQ b)
  | .outside => ¬g.insideQ (vQ a) ∧ strictlyOutside g (vQ a) (vQ b)

instance (g : Rectangle) (a b : V) (c : Claim) : Decidable (c.ok g a b) := by
  cases c <;> unfold Claim.ok <;> infer_instance

def Claim.holds (t : Time) : Claim → Prop
  | .full => True
  | .startOnly => t.val=0
  | .outside => False

theorem point_inside (g : Rectangle) (a : V) :
    g.insideR (point a) ↔ g.insideQ (vQ a) := by
  have he : castP (vQ a)=point a := by simp [castP,vQ,point]
  rw [← he,inside_cast]

theorem full_sound (g : Rectangle) (a b : V)
    (ha : g.insideQ (vQ a)) (hb : g.insideQ (vQ b)) (t : Time) :
    g.insideR (segment a b t) := by
  have ha' := (point_inside g a).mpr ha
  have hb' := (point_inside g b).mpr hb
  change g.insideR (mixP (point a) (point b) t.val)
  exact ⟨mix_ge ha'.1 hb'.1 t.property.1 t.property.2,
    mix_le ha'.2.1 hb'.2.1 t.property.1 t.property.2,
    mix_ge ha'.2.2.1 hb'.2.2.1 t.property.1 t.property.2,
    mix_le ha'.2.2.2 hb'.2.2.2 t.property.1 t.property.2⟩

theorem outside_segment (g : Rectangle) (a b : V)
    (h : strictlyOutside g (vQ a) (vQ b)) (t : Time)
    (ht : 0<t.val) (ht' : t.val<1) : ¬g.insideR (segment a b t) := by
  have ha : castP (vQ a)=point a := by simp [castP,vQ,point]
  have hb : castP (vQ b)=point b := by simp [castP,vQ,point]
  have he := outside_sound g (vQ a) (vQ b) h t.val ht ht'
  rw [ha,hb] at he
  exact he

theorem claim_sound (g : Rectangle) (a b : V) (c : Claim)
    (hc : c.ok g a b) (t : Time) (ht : t.val<1) :
    g.insideR (segment a b t) ↔ c.holds t := by
  cases c with
  | full =>
    exact iff_true_intro (full_sound g a b hc.1 hc.2 t)
  | startOnly =>
    constructor
    · intro hi
      by_contra hn
      have hp : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm hn)
      exact outside_segment g a b hc.2 t hp ht hi
    · intro hz
      have he : t=zeroTime := Subtype.ext hz
      rw [he,segment_zero]
      exact (point_inside g a).mpr hc.1
  | outside =>
    constructor
    · intro hi
      by_cases hz : t.val=0
      · have he : t=zeroTime := Subtype.ext hz
        rw [he,segment_zero] at hi
        exact hc.1 ((point_inside g a).mp hi)
      · exact outside_segment g a b hc.2 t
          (lt_of_le_of_ne t.property.1 (Ne.symm hz)) ht hi
    · exact False.elim

def checkContext (L : Link) (g : Rectangle) (boundary : Nat)
    (marks : Nat → Nat → Claim) : Bool :=
  (edgeList L).all fun e =>
    if e.1.val == boundary then true
    else decide ((marks e.1.val e.2.val).ok g (start L e) (finish L e))

theorem context_sound (L : Link) (g : Rectangle) (boundary : Nat)
    (marks : Nat → Nat → Claim) (h : checkContext L g boundary marks=true)
    (e : E L) (he : e.1.val≠boundary) (t : Time) (ht : t.val<1) :
    g.insideR (linkMap L (sampleLink L e t)) ↔ (marks e.1.val e.2.val).holds t := by
  unfold checkContext at h
  have hc := List.all_eq_true.mp h e (edgeList_complete L e)
  simp only [beq_iff_eq,he,if_false,decide_eq_true_eq] at hc
  rw [sample_value]
  exact claim_sound g _ _ _ hc t ht

def marksA (c e : Nat) : Claim :=
  if (c=0 ∧ e=44) ∨ (c=1 ∧ e∈[68,69,70]) then .full
  else if (c=0 ∧ e=45) ∨ (c=1 ∧ e=71) then .startOnly
  else .outside

def marksC (c e : Nat) : Claim :=
  if c=0 ∧ e∈[32,33,34,58,66,67] then .full
  else if c=0 ∧ e∈[35,59,68] then .startOnly
  else .outside

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem A_context_check : checkContext panelA gridA 2 marksA=true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem C_context_check : checkContext panelC gridC 1 marksC=true := by decide +kernel

/-- All of the blue-disk projected context: the four actual oriented
full edges, their final vertices, and no part of the red component. -/
theorem A_context (e : E panelA) (he : e.1.val≠2) (t : Time) (ht : t.val<1) :
    gridA.insideR (linkMap panelA (sampleLink panelA e t)) ↔
      (e.1.val=0 ∧ (e.2.val=44 ∨ (e.2.val=45 ∧ t.val=0))) ∨
      (e.1.val=1 ∧ (e.2.val∈[68,69,70] ∨ (e.2.val=71 ∧ t.val=0))) := by
  rw [context_sound _ _ _ _ A_context_check e he t ht]
  unfold marksA
  split_ifs with h h'
  · simp only [Claim.holds,true_iff]
    rcases h with h | h
    · exact Or.inl ⟨h.1,Or.inl h.2⟩
    · exact Or.inr ⟨h.1,Or.inl h.2⟩
  · simp only [Claim.holds]
    constructor
    · intro hz
      rcases h' with hh | hh
      · exact Or.inl ⟨hh.1,Or.inr ⟨hh.2,hz⟩⟩
      · exact Or.inr ⟨hh.1,Or.inr ⟨hh.2,hz⟩⟩
    · rintro (⟨hc,hh|⟨hh,hz⟩⟩|⟨hc,hh|⟨hh,hz⟩⟩)
      · exact False.elim (h (Or.inl ⟨hc,hh⟩))
      · exact hz
      · exact False.elim (h (Or.inr ⟨hc,hh⟩))
      · exact hz
  · simp only [Claim.holds,false_iff]
    rintro (⟨hc,hh|⟨hh,hz⟩⟩|⟨hc,hh|⟨hh,hz⟩⟩)
    · exact h (Or.inl ⟨hc,hh⟩)
    · exact h' (Or.inl ⟨hc,hh⟩)
    · exact h (Or.inr ⟨hc,hh⟩)
    · exact h' (Or.inr ⟨hc,hh⟩)

/-- All of the red-disk projected context: the six full edges of the
three ordered arcs, their final vertices and no other edge portion. -/
theorem C_context (e : E panelC) (he : e.1.val≠1) (t : Time) (ht : t.val<1) :
    gridC.insideR (linkMap panelC (sampleLink panelC e t)) ↔
      e.1.val=0 ∧
        (e.2.val∈[32,33,34,58,66,67] ∨ (e.2.val∈[35,59,68] ∧ t.val=0)) := by
  rw [context_sound _ _ _ _ C_context_check e he t ht]
  unfold marksC
  split_ifs with h h'
  · exact iff_true_intro (show e.1.val=0 ∧ _ from ⟨h.1,Or.inl h.2⟩) |>.symm
  · simp only [Claim.holds]
    constructor
    · intro hz
      exact ⟨h'.1,Or.inr ⟨h'.2,hz⟩⟩
    · rintro ⟨hc,hh|⟨hh,hz⟩⟩
      · exact False.elim (h ⟨hc,hh⟩)
      · exact hz
  · simp only [Claim.holds,false_iff]
    rintro ⟨hc,hh|⟨hh,hz⟩⟩
    · exact h ⟨hc,hh⟩
    · exact h' ⟨hc,hh⟩

#print axioms claim_sound
#print axioms context_sound
#print axioms A_context_check
#print axioms C_context_check
#print axioms A_context
#print axioms C_context
end KnotGeometry.RectangleContext
