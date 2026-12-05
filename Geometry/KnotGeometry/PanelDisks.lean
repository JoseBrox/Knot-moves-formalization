import KnotGeometry.GraphDisks
import KnotGeometry.PolygonData

/-!
Source-specific actual graph disks for the zero-twist PL realizations.
The rational subdivision data are untrusted witnesses: the Lean
checker verifies their coverage, affine restrictions, all roots,
and the entire projected boundary in real coordinates.
-/

noncomputable section

open Set
open KnotGeometry.PolygonRealization
open KnotGeometry.GraphDisks

namespace KnotGeometry.PanelDisks

def sameSide (g : Rectangle) (a b : Q3) : Prop :=
  (a.1=g.xmin ∧ b.1=g.xmin) ∨ (a.1=g.xmax ∧ b.1=g.xmax) ∨
  (a.2.1=g.ymin ∧ b.2.1=g.ymin) ∨ (a.2.1=g.ymax ∧ b.2.1=g.ymax)
instance (g : Rectangle) (a b : Q3) : Decidable (sameSide g a b) := by
  unfold sameSide; infer_instance

def perimeter (g : Rectangle) (p : R3) : Prop :=
  onDisk g p ∧ (p.1=(g.xmin : ℝ) ∨ p.1=(g.xmax : ℝ) ∨
    p.2.1=(g.ymin : ℝ) ∨ p.2.1=(g.ymax : ℝ))

def boundaryPiece (g : Rectangle) (a b : V) (p : Piece) : Prop :=
  let u := atQ a b p.lo
  let v := atQ a b p.hi
  affineOK g.terms u v ∧ onDiskQ g u ∧ onDiskQ g v ∧ sameSide g u v
instance (g : Rectangle) (a b : V) (p : Piece) : Decidable (boundaryPiece g a b p) := by
  unfold boundaryPiece; infer_instance

def boundaryOK (g : Rectangle) (a b : V) (ps : List Piece) : Prop :=
  cover 0 1 ps ∧ ps.all (fun p => decide (boundaryPiece g a b p)) = true
instance (g : Rectangle) (a b : V) (ps : List Piece) : Decidable (boundaryOK g a b ps) := by
  unfold boundaryOK; infer_instance

theorem mix_inside (g : Rectangle) (a b : Q3)
    (ha : g.insideQ a) (hb : g.insideQ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    g.insideR (mixP (castP a) (castP b) s) := by
  have ha' := (inside_cast g a).mpr ha
  have hb' := (inside_cast g b).mpr hb
  exact ⟨mix_ge ha'.1 hb'.1 hs ht,mix_le ha'.2.1 hb'.2.1 hs ht,
    mix_ge ha'.2.2.1 hb'.2.2.1 hs ht,mix_le ha'.2.2.2 hb'.2.2.2 hs ht⟩

theorem sameSide_sound (g : Rectangle) (a b : Q3) (h : sameSide g a b) (s : ℝ) :
    let p := mixP (castP a) (castP b) s
    p.1=(g.xmin : ℝ) ∨ p.1=(g.xmax : ℝ) ∨
      p.2.1=(g.ymin : ℝ) ∨ p.2.1=(g.ymax : ℝ) := by
  dsimp [mixP,castP]
  rcases h with h | h | h | h
  · left; rw [h.1,h.2]; unfold mix; ring
  · right; left; rw [h.1,h.2]; unfold mix; ring
  · right; right; left; rw [h.1,h.2]; unfold mix; ring
  · right; right; right; rw [h.1,h.2]; unfold mix; ring

theorem cover_strict (u v : ℚ) (ps : List Piece) (h : cover u v ps)
    (p : Piece) (hp : p ∈ ps) : p.lo < p.hi := by
  induction ps generalizing u with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with he | he
    · subst p
      exact h.2.1
    · exact ih q.hi h.2.2 he

theorem boundary_sound (g : Rectangle) (a b : V) (ps : List Piece)
    (h : boundaryOK g a b ps) (t : Time) :
    perimeter g (atR a b t.val) := by
  obtain ⟨p,hp,hl,hu⟩ := cover_point 0 1 ps h.1 t.val
    (by simpa using t.property.1) (by simpa using t.property.2) (by norm_num)
  have hc : boundaryPiece g a b p := of_decide_eq_true (List.all_eq_true.mp h.2 p hp)
  have hpart := cover_strict 0 1 ps h.1 p hp
  have hlt : (p.lo : ℝ) < p.hi := by exact_mod_cast hpart
  obtain ⟨s,hs,hs',he⟩ := mix_parameter hlt hl hu
  rw [he,at_affine]
  refine ⟨⟨mix_inside _ _ _ hc.2.1.1 hc.2.2.1.1 s hs hs',?_⟩,
    sameSide_sound _ _ _ hc.2.2.2 s⟩
  rw [diff_affine _ _ _ hc.1 s hs hs',← diff_cast,← diff_cast,
    hc.2.1.2,hc.2.2.1.2]
  simp [mix]

/-! Each boundary grid interval is covered by a specified actual edge.
    The orientation of that edge is unrestricted. -/
def spans (horizontal : Bool) (k l h : ℚ) (a b : V) : Prop :=
  if horizontal then (a.y : ℚ)=k ∧ (b.y : ℚ)=k ∧
    min (a.x : ℚ) (b.x : ℚ) ≤ l ∧ h ≤ max (a.x : ℚ) (b.x : ℚ)
  else (a.x : ℚ)=k ∧ (b.x : ℚ)=k ∧
    min (a.y : ℚ) (b.y : ℚ) ≤ l ∧ h ≤ max (a.y : ℚ) (b.y : ℚ)
instance (horizontal : Bool) (k l h : ℚ) (a b : V) : Decidable (spans horizontal k l h a b) := by
  unfold spans
  split <;> infer_instance

theorem mix_exists (a b x : ℝ) (h : min a b ≤ x) (h' : x ≤ max a b) :
    ∃ t : Time, mix a b t.val=x := by
  rcases lt_trichotomy a b with hl | he | hr
  · rw [min_eq_left hl.le] at h
    rw [max_eq_right hl.le] at h'
    obtain ⟨s,hs,hs',hx⟩ := mix_parameter hl h h'
    exact ⟨⟨s,hs,hs'⟩,hx.symm⟩
  · subst b
    have hx : x=a := le_antisymm (by simpa using h') (by simpa using h)
    exact ⟨⟨0,by norm_num⟩,by simp [mix,hx]⟩
  · rw [min_eq_right hr.le] at h
    rw [max_eq_left hr.le] at h'
    obtain ⟨s,hs,hs',hx⟩ := mix_parameter hr h h'
    refine ⟨⟨1-s,by constructor <;> linarith⟩,?_⟩
    rw [hx]
    simp [mix]
    ring

theorem spans_sound (horizontal : Bool) (k l h : ℚ) (a b : V)
    (hs : spans horizontal k l h a b) (x : ℝ) (hl : (l : ℝ) ≤ x) (hh : x ≤ (h : ℝ)) :
    ∃ t : Time, projection (atR a b t.val) =
      (if horizontal then (x,(k : ℝ)) else ((k : ℝ),x)) := by
  cases horizontal
  · simp only [spans,Bool.false_eq_true,if_false] at hs ⊢
    have hm : min (a.y : ℝ) (b.y : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs.2.2.1
    have hx : (h : ℝ) ≤ max (a.y : ℝ) (b.y : ℝ) := by exact_mod_cast hs.2.2.2
    obtain ⟨t,ht⟩ := mix_exists _ _ x (hm.trans hl) (hh.trans hx)
    have h₁ : (a.x : ℝ) = k := by exact_mod_cast hs.1
    have h₂ : (b.x : ℝ) = k := by exact_mod_cast hs.2.1
    refine ⟨t,Prod.ext ?_ ht⟩
    change mix (a.x : ℝ) (b.x : ℝ) t.val = k
    rw [h₁,h₂]
    unfold mix
    ring
  · simp only [spans,if_true] at hs ⊢
    have hm : min (a.x : ℝ) (b.x : ℝ) ≤ (l : ℝ) := by exact_mod_cast hs.2.2.1
    have hx : (h : ℝ) ≤ max (a.x : ℝ) (b.x : ℝ) := by exact_mod_cast hs.2.2.2
    obtain ⟨t,ht⟩ := mix_exists _ _ x (hm.trans hl) (hh.trans hx)
    have h₁ : (a.y : ℝ) = k := by exact_mod_cast hs.1
    have h₂ : (b.y : ℝ) = k := by exact_mod_cast hs.2.1
    refine ⟨t,Prod.ext ht ?_⟩
    change mix (a.y : ℝ) (b.y : ℝ) t.val = k
    rw [h₁,h₂]
    unfold mix
    ring

def sideOK (L : Link) (c : Nat) (horizontal : Bool) (k l h : ℚ) (ps : List Piece) : Prop :=
  cover l h ps ∧ l < h ∧ ps.all (fun p =>
    (edgeList L).any (fun e => e.1.val == c &&
      decide (spans horizontal k p.lo p.hi (start L e) (finish L e)))) = true
instance (L : Link) (c : Nat) (horizontal : Bool) (k l h : ℚ) (ps : List Piece) :
    Decidable (sideOK L c horizontal k l h ps) := by
  unfold sideOK; infer_instance

theorem side_sound (L : Link) (c : Nat) (horizontal : Bool) (k l h : ℚ)
    (ps : List Piece) (hc : sideOK L c horizontal k l h ps)
    (x : ℝ) (hl : (l : ℝ) ≤ x) (hh : x ≤ (h : ℝ)) :
    ∃ (e : E L) (t : Time), e.1.val=c ∧
      projection (atR (start L e) (finish L e) t.val) =
        (if horizontal then (x,(k : ℝ)) else ((k : ℝ),x)) := by
  obtain ⟨p,hp,hl',hh'⟩ := cover_point l h ps hc.1 x hl hh hc.2.1
  obtain ⟨e,he,hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc.2.2 p hp)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hf
  obtain ⟨t,ht⟩ := spans_sound horizontal k p.lo p.hi _ _ hf.2 x hl' hh'
  exact ⟨e,t,hf.1,ht⟩

abbrev Data := List (List (List Piece))
def forEdge (ds : Data) (i j : Nat) : List Piece := (ds.getD i []).getD j []

def checkPanel (L : Link) (g : Rectangle) (c : Nat) (ds : Data)
    (expected : Nat → Nat → List ℚ) : Bool :=
  (edgeList L).all fun e =>
    let ps := forEdge ds e.1.val e.2.val
    if e.1.val == c then decide (boundaryOK g (start L e) (finish L e) ps)
    else decide (edgeOK g (start L e) (finish L e) ps) &&
      ps.flatMap Piece.root == expected e.1.val e.2.val

theorem panel_intersection (L : Link) (g : Rectangle) (c : Nat) (ds : Data)
    (expected : Nat → Nat → List ℚ) (h : checkPanel L g c ds expected = true)
    (e : E L) (hn : e.1.val ≠ c) (t : Time) :
    onDisk g (linkMap L (sampleLink L e t)) ↔
      ∃ r ∈ expected e.1.val e.2.val, t.val=(r : ℝ) := by
  unfold checkPanel at h
  have he := List.all_eq_true.mp h e (edgeList_complete L e)
  simp only [beq_iff_eq,hn,if_false,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [← he.2,sample_value]
  exact edge_sound g _ _ _ he.1 t

theorem panel_boundary (L : Link) (g : Rectangle) (c : Nat) (ds : Data)
    (expected : Nat → Nat → List ℚ) (h : checkPanel L g c ds expected = true)
    (e : E L) (he : e.1.val=c) (t : Time) :
    perimeter g (linkMap L (sampleLink L e t)) := by
  unfold checkPanel at h
  have hp := List.all_eq_true.mp h e (edgeList_complete L e)
  simp only [beq_iff_eq,he,if_true,decide_eq_true_eq] at hp
  rw [sample_value]
  exact boundary_sound g _ _ _ hp t

/-! Every point of the actual graph perimeter lies on the indicated
component, using the checked coverage of all four sides. -/
theorem panel_perimeter (L : Link) (g : Rectangle) (c : Nat) (ds : Data)
    (expected : Nat → Nat → List ℚ) (h : checkPanel L g c ds expected = true)
    (xs ys : List Piece)
    (hb : sideOK L c true g.ymin g.xmin g.xmax xs)
    (ht : sideOK L c true g.ymax g.xmin g.xmax xs)
    (hl : sideOK L c false g.xmin g.ymin g.ymax ys)
    (hr : sideOK L c false g.xmax g.ymin g.ymax ys) (p : R3) :
    perimeter g p ↔ ∃ q : Parameter L, q.1.val=c ∧ linkMap L q=p := by
  constructor
  · rintro ⟨⟨hin,hz⟩,hs⟩
    have hex : ∃ (e : E L) (t : Time), e.1.val=c ∧
        projection (atR (start L e) (finish L e) t.val) = projection p := by
      rcases hs with hs | hs | hs | hs
      · obtain ⟨e,t,he,hp⟩ := side_sound _ _ _ _ _ _ _ hl p.2.1 hin.2.2.1 hin.2.2.2
        exact ⟨e,t,he,hp.trans (by simp [projection,hs])⟩
      · obtain ⟨e,t,he,hp⟩ := side_sound _ _ _ _ _ _ _ hr p.2.1 hin.2.2.1 hin.2.2.2
        exact ⟨e,t,he,hp.trans (by simp [projection,hs])⟩
      · obtain ⟨e,t,he,hp⟩ := side_sound _ _ _ _ _ _ _ hb p.1 hin.1 hin.2.1
        exact ⟨e,t,he,hp.trans (by simp [projection,hs])⟩
      · obtain ⟨e,t,he,hp⟩ := side_sound _ _ _ _ _ _ _ ht p.1 hin.1 hin.2.1
        exact ⟨e,t,he,hp.trans (by simp [projection,hs])⟩
    obtain ⟨e,t,he,hp⟩ := hex
    refine ⟨sampleLink L e t,he,?_⟩
    have hb' := panel_boundary L g c ds expected h e he t
    rw [sample_value] at hb' ⊢
    have hq := sub_eq_zero.mp hb'.1.2
    have hz' := sub_eq_zero.mp hz
    change (atR (start L e) (finish L e) t.val).2.2 =
      heightR g.terms (projection (atR (start L e) (finish L e) t.val)) at hq
    change p.2.2 = _ at hz'
    rw [hp,← hz'] at hq
    have hx : (atR (start L e) (finish L e) t.val).1 = p.1 := congrArg (fun x : R2 => x.1) hp
    have hy : (atR (start L e) (finish L e) t.val).2.1 = p.2.1 := congrArg (fun x : R2 => x.2) hp
    exact Prod.ext hx (Prod.ext hy hq)
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink L q
    exact panel_boundary L g c ds expected h e hq t

end KnotGeometry.PanelDisks
