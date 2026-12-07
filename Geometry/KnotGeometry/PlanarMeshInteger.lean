import KnotGeometry.PlanarMeshRational

/-! Integer-scaled spatial hierarchy for exact rational mesh certificates.
Integer arithmetic avoids repeated rational normalization in kernel checks. -/
namespace KnotGeometry.PlanarMeshInteger
open PlanarMeshGluing Set

abbrev ZPoint := ℤ × ℤ
structure ZLine where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

def value (l : ZLine) (p : ZPoint) : ℤ := l.a*p.1+l.b*p.2+l.c

def Valid {V : Type*} [DecidableEq V] (p : V → ZPoint) (s t : Finset V) (l : ZLine) : Prop :=
  (∀ v∈s,0≤value l (p v)) ∧ (∀ v∈t,value l (p v)≤0) ∧
  (∀ v∈s,v∉t → 0<value l (p v)) ∧ (∀ v∈t,v∉s → value l (p v)<0)

set_option maxHeartbeats 2000000

structure Box where
  xlo : ℤ
  xhi : ℤ
  ylo : ℤ
  yhi : ℤ
  deriving DecidableEq, Repr

def InBox (b : Box) (p : ZPoint) : Prop :=
  b.xlo ≤ p.1 ∧ p.1 ≤ b.xhi ∧ b.ylo ≤ p.2 ∧ p.2 ≤ b.yhi
instance (b : Box) (p : ZPoint) : Decidable (InBox b p) := by unfold InBox; infer_instance

def SubBox (a b : Box) : Prop := b.xlo≤a.xlo ∧ a.xhi≤b.xhi ∧ b.ylo≤a.ylo ∧ a.yhi≤b.yhi
instance (a b : Box) : Decidable (SubBox a b) := by unfold SubBox; infer_instance

theorem box_mono {a b : Box} (h : SubBox a b) {p : ZPoint} (hp : InBox a p) : InBox b p :=
  ⟨h.1.trans hp.1,hp.2.1.trans h.2.1,h.2.2.1.trans hp.2.2.1,hp.2.2.2.trans h.2.2.2⟩

def Gap (a b : Box) : Prop := a.xhi<b.xlo ∨ b.xhi<a.xlo ∨ a.yhi<b.ylo ∨ b.yhi<a.ylo
instance (a b : Box) : Decidable (Gap a b) := by unfold Gap; infer_instance

variable {V : Type*} [DecidableEq V]

/-- The box separator separates even the closed triangles. -/
theorem gap_valid (p : V → ZPoint) (a b : Box) (s t : Finset V)
    (ha : ∀ v∈s, InBox a (p v)) (hb : ∀ v∈t,InBox b (p v)) (hg : Gap a b) : ∃ l, Valid p s t l := by
  have strict_valid (l : ZLine) (hl : ∀ v∈s,0<value l (p v)) (hr : ∀ v∈t,value l (p v)<0) : Valid p s t l :=
    ⟨fun v hv => (hl v hv).le,fun v hv => (hr v hv).le,fun v hv _ => hl v hv,fun v hv _ => hr v hv⟩
  rcases hg with h|h|h|h
  · refine ⟨⟨-2,0,a.xhi+b.xlo⟩,strict_valid _ ?_ ?_⟩
    · intro v hv; have hh := (ha v hv).2.1; simp [value]; linarith
    · intro v hv; have hh := (hb v hv).1; simp [value]; linarith
  · refine ⟨⟨2,0,-(b.xhi+a.xlo)⟩,strict_valid _ ?_ ?_⟩
    · intro v hv; have hh := (ha v hv).1; simp [value]; linarith
    · intro v hv; have hh := (hb v hv).2.1; simp [value]; linarith
  · refine ⟨⟨0,-2,a.yhi+b.ylo⟩,strict_valid _ ?_ ?_⟩
    · intro v hv; have hh := (ha v hv).2.2.2; simp [value]; linarith
    · intro v hv; have hh := (hb v hv).2.2.1; simp [value]; linarith
  · refine ⟨⟨0,2,-(b.yhi+a.ylo)⟩,strict_valid _ ?_ ?_⟩
    · intro v hv; have hh := (ha v hv).2.2.1; simp [value]; linarith
    · intro v hv; have hh := (hb v hv).2.2.2; simp [value]; linarith

structure Row (V : Type*) where
  face : Face V
  points : ZPoint × ZPoint × ZPoint
  deriving DecidableEq, Repr

def Row.entries (r : Row V) : List (V × ZPoint) :=
  [(r.face.1,r.points.1),(r.face.2.1,r.points.2.1),(r.face.2.2,r.points.2.2)]

def Row.labels (r : Row V) : List V := r.entries.map Prod.fst

def Row.Faithful (p : V → ZPoint) (r : Row V) : Prop := ∀ e∈r.entries, e.2=p e.1
instance (p : V → ZPoint) (r : Row V) : Decidable (r.Faithful p) := by unfold Row.Faithful; infer_instance

def Row.Fits (b : Box) (r : Row V) : Prop := ∀ e∈r.entries,InBox b e.2
instance (b : Box) (r : Row V) : Decidable (r.Fits b) := by unfold Row.Fits; infer_instance

theorem labels_eq (r : Row V) (v : V) : v∈r.labels ↔ v∈vertices r.face := by
  simp [Row.labels,Row.entries,vertices]

theorem row_point (p : V → ZPoint) (r : Row V) (hf : r.Faithful p) (v : V) (hv : v∈vertices r.face) : (v,p v)∈r.entries := by
  have he : v∈r.entries.map Prod.fst := (labels_eq r v).mpr hv
  obtain ⟨⟨w,q⟩,he,hv⟩ := List.mem_map.mp he
  change w=v at hv
  subst w
  have h := hf (v,q) he
  change q=p v at h
  rwa [← h]

def testLine (r s : Row V) (l : ZLine) : Bool :=
  r.entries.all (fun e => if e.1 ∈ s.labels then decide (0≤value l e.2) else decide (0<value l e.2)) &&
  s.entries.all (fun e => if e.1 ∈ r.labels then decide (value l e.2≤0) else decide (value l e.2<0))

theorem testLine_sound (p : V → ZPoint) (r s : Row V) (hr : r.Faithful p) (hs : s.Faithful p) (l : ZLine)
    (h : testLine r s l=true) : Valid p (vertices r.face) (vertices s.face) l := by
  rw [testLine,Bool.and_eq_true] at h
  have a (v : V) (hv : v∈vertices r.face) := List.all_eq_true.mp h.1 _ (row_point p r hr v hv)
  have b (v : V) (hv : v∈vertices s.face) := List.all_eq_true.mp h.2 _ (row_point p s hs v hv)
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    have he := a v hv
    by_cases hmem : v∈s.labels
    · simpa [hmem] using he
    · have hlt : 0<value l (p v) := by simpa [hmem] using he
      exact hlt.le
  · intro v hv
    have he := b v hv
    by_cases hmem : v∈r.labels
    · simpa [hmem] using he
    · have hlt : value l (p v)<0 := by simpa [hmem] using he
      exact hlt.le
  · intro v hv hn; have he := a v hv; simpa [(labels_eq s v).not.mpr hn] using he
  · intro v hv hn; have he := b v hv; simpa [(labels_eq r v).not.mpr hn] using he

/-- A line directed to the left of the oriented segment a,b. -/
def edgeLine (a b : ZPoint) : ZLine := ⟨a.2-b.2,b.1-a.1,b.2*a.1-b.1*a.2⟩
def addLine (a b : ZLine) : ZLine := ⟨a.a+b.a,a.b+b.b,a.c+b.c⟩
def negLine (l : ZLine) : ZLine := ⟨-l.a,-l.b,-l.c⟩
def Row.lines (r : Row V) : List ZLine :=
  [edgeLine r.points.1 r.points.2.1,edgeLine r.points.2.1 r.points.2.2,edgeLine r.points.2.2 r.points.1]

def lineLow (r : Row V) (l : ZLine) : ℤ := min (value l r.points.1) (min (value l r.points.2.1) (value l r.points.2.2))
def lineHigh (r : Row V) (l : ZLine) : ℤ := max (value l r.points.1) (max (value l r.points.2.1) (value l r.points.2.2))

/-- Sum candidate supporting lines and shift for disjoint labels. The
candidate is checked at every vertex; no correctness of this search
heuristic is assumed. -/
def candidate (r s : Row V) : ZLine :=
  let ls := r.lines.filter (fun l => decide (lineHigh s l≤0)) ++
    (s.lines.filter (fun l => decide (lineHigh r l≤0))).map negLine
  let l := ls.foldl addLine ⟨0,0,0⟩
  if r.labels.any (fun v => s.labels.contains v) then l
  else ⟨2*l.a,2*l.b,2*l.c-(lineLow r l+lineHigh s l)⟩

def leafCheck (r s : Row V) : Bool := if r.face=s.face then true else testLine r s (candidate r s)

theorem leaf_sound (p : V → ZPoint) (r s : Row V) (hr : r.Faithful p) (hs : s.Faithful p)
    (hne : r.face≠s.face) (h : leafCheck r s=true) : ∃ l,Valid p (vertices r.face) (vertices s.face) l := by
  exact ⟨candidate r s,testLine_sound p r s hr hs _ (by simpa [leafCheck,hne] using h)⟩

inductive Tree (V : Type*)
  | leaf (box : Box) (row : Row V)
  | branch (box : Box) (left right : Tree V)
  deriving Repr

def Tree.box : Tree V → Box | .leaf b _ => b | .branch b _ _ => b

def Tree.rows : Tree V → List (Row V)
  | .leaf _ r => [r]
  | .branch _ l r => l.rows ++ r.rows

def Tree.faces (t : Tree V) : List (Face V) := t.rows.map Row.face

def Tree.WellFormed (p : V → ZPoint) (t : Tree V) : Prop :=
  ∀ r∈t.rows,r.Faithful p ∧ r.Fits t.box

theorem leaf_wf (p : V → ZPoint) (b : Box) (r : Row V) (hf : r.Faithful p) (hb : r.Fits b) : (Tree.leaf b r).WellFormed p := by
  intro q hq
  have he : q=r := by simpa [Tree.rows] using hq
  subst q
  exact ⟨hf,hb⟩

theorem branch_wf (p : V → ZPoint) (b : Box) (l r : Tree V) (hl : l.WellFormed p) (hr : r.WellFormed p)
    (hbl : SubBox l.box b) (hbr : SubBox r.box b) : (Tree.branch b l r).WellFormed p := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · obtain ⟨hf,hfit⟩ := hl q h; exact ⟨hf,fun e he => box_mono hbl (hfit e he)⟩
  · obtain ⟨hf,hfit⟩ := hr q h; exact ⟨hf,fun e he => box_mono hbr (hfit e he)⟩

/-- Recursive disjoint-box checker with bounded recursion fuel. -/
def crossCheck : Nat → Tree V → Tree V → Bool
  | 0, _, _ => false
  | n+1, a,b => if Gap a.box b.box then true else
    match a,b with
    | .leaf _ r, .leaf _ s => leafCheck r s
    | .branch _ l r, .leaf _ _ => crossCheck n l b && crossCheck n r b
    | .leaf _ _, .branch _ l r => crossCheck n a l && crossCheck n a r
    | .branch _ l r, .branch _ u v => crossCheck n l u && crossCheck n l v && crossCheck n r u && crossCheck n r v

def checkTree (p : V → ZPoint) : Tree V → Bool
  | .leaf b r => decide (r.Faithful p ∧ r.Fits b)
  | .branch b l r => decide (SubBox l.box b ∧ SubBox r.box b) && checkTree p l && checkTree p r

theorem checkTree_sound (p : V → ZPoint) (t : Tree V) (h : checkTree p t=true) : t.WellFormed p := by
  induction t with
  | leaf b r =>
    have he : r.Faithful p ∧ r.Fits b := of_decide_eq_true h
    exact leaf_wf p b r he.1 he.2
  | branch b l r ihl ihr =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at h
    exact branch_wf p b l r (ihl h.1.2) (ihr h.2) h.1.1.1 h.1.1.2

def Cross (p : V → ZPoint) (a b : Tree V) : Prop :=
  ∀ f∈a.faces,∀ g∈b.faces,f≠g → ∃ l,Valid p (vertices f) (vertices g) l

theorem gap_cross (p : V → ZPoint) (a b : Tree V) (ha : a.WellFormed p) (hb : b.WellFormed p) (hg : Gap a.box b.box) : Cross p a b := by
  intro f hf g hg' _
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg'
  exact gap_valid p a.box b.box _ _
    (fun v hv => (ha r hr).2 _ (row_point p r (ha r hr).1 v hv))
    (fun v hv => (hb s hs).2 _ (row_point p s (hb s hs).1 v hv)) hg

theorem cross_left (p : V → ZPoint) (b : Box) (l r t : Tree V) (hl : Cross p l t) (hr : Cross p r t) : Cross p (.branch b l r) t := by
  intro f hf g hg hn
  change f∈(l.rows++r.rows).map Row.face at hf
  rw [List.map_append,List.mem_append] at hf
  exact hf.elim (fun h => hl f h g hg hn) (fun h => hr f h g hg hn)

theorem cross_right (p : V → ZPoint) (b : Box) (l r t : Tree V) (hl : Cross p t l) (hr : Cross p t r) : Cross p t (.branch b l r) := by
  intro f hf g hg hn
  change g∈(l.rows++r.rows).map Row.face at hg
  rw [List.map_append,List.mem_append] at hg
  exact hg.elim (fun h => hl f hf g h hn) (fun h => hr f hf g h hn)

theorem crossCheck_sound (p : V → ZPoint) (n : Nat) (a b : Tree V) (ha : checkTree p a=true) (hb : checkTree p b=true)
    (h : crossCheck n a b=true) : Cross p a b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ n ih =>
    by_cases hg : Gap a.box b.box
    · exact gap_cross p a b (checkTree_sound p a ha) (checkTree_sound p b hb) hg
    · simp only [crossCheck,if_neg hg] at h
      cases a with
      | leaf ba ra =>
        cases b with
        | leaf bb rb =>
          intro f hf g hg' hn
          simp [Tree.faces,Tree.rows] at hf hg'
          subst f; subst g
          exact leaf_sound p ra rb ((checkTree_sound p (.leaf ba ra) ha) ra (by simp [Tree.rows])).1
            ((checkTree_sound p (.leaf bb rb) hb) rb (by simp [Tree.rows])).1 hn h
        | branch bb l r =>
          simp only [checkTree,Bool.and_eq_true] at hb
          simp only [Bool.and_eq_true] at h
          exact cross_right p bb l r (.leaf ba ra) (ih _ _ ha hb.1.2 h.1) (ih _ _ ha hb.2 h.2)
      | branch ba l r =>
        simp only [checkTree,Bool.and_eq_true] at ha
        cases b with
        | leaf bb rb =>
          simp only [Bool.and_eq_true] at h
          exact cross_left p ba l r (.leaf bb rb) (ih _ _ ha.1.2 hb h.1) (ih _ _ ha.2 hb h.2)
        | branch bb u v =>
          simp only [checkTree,Bool.and_eq_true] at hb
          simp only [Bool.and_eq_true] at h
          exact cross_left p ba l r (.branch bb u v)
            (cross_right p bb u v l (ih _ _ ha.1.2 hb.1.2 h.1.1.1) (ih _ _ ha.1.2 hb.2 h.1.1.2))
            (cross_right p bb u v r (ih _ _ ha.2 hb.1.2 h.1.2) (ih _ _ ha.2 hb.2 h.2))

theorem cross_symm (p : V → ZPoint) (a b : Tree V) (h : Cross p a b) : Cross p b a := by
  intro f hf g hg hn
  obtain ⟨l,hl⟩ := h g hg f hf (Ne.symm hn)
  refine ⟨negLine l,?_,?_,?_,?_⟩
  · intro v hv; have he := hl.2.1 v hv; simp [negLine,value]; unfold value at he; linarith [he]
  · intro v hv; have he := hl.1 v hv; simp [negLine,value]; unfold value at he; linarith [he]
  · intro v hv hnv; have he := hl.2.2.2 v hv hnv; simp [negLine,value]; unfold value at he; linarith [he]
  · intro v hv hnv; have he := hl.2.2.1 v hv hnv; simp [negLine,value]; unfold value at he; linarith [he]

def Separated (p : V → ZPoint) (t : Tree V) : Prop := Cross p t t

theorem separated_leaf (p : V → ZPoint) (b : Box) (r : Row V) : Separated p (.leaf b r) := by
  intro f hf g hg hn
  simp [Tree.faces,Tree.rows] at hf hg
  exact False.elim (hn (hf.trans hg.symm))

theorem separated_branch (p : V → ZPoint) (b : Box) (l r : Tree V) (hl : Separated p l) (hr : Separated p r) (hc : Cross p l r) :
    Separated p (.branch b l r) :=
  cross_left p b l r _ (cross_right p b l r l hl hc) (cross_right p b l r r (cross_symm p l r hc) hr)

/-- Unscale coordinates by a nonzero common denominator. Integer
line tests are exactly the rational tests in the original coordinates. -/
def unscale (d : ℤ) (p : ZPoint) : PlanarMeshRational.QPoint := ((p.1:ℚ)/(d:ℚ),(p.2:ℚ)/(d:ℚ))
def unscaleLine (d : ℤ) (l : ZLine) : PlanarMeshRational.Line := (⟨(d:ℚ)*l.a,(d:ℚ)*l.b,l.c⟩)

theorem unscale_value (d : ℤ) (hd : d≠0) (l : ZLine) (p : ZPoint) :
    PlanarMeshRational.value (unscaleLine d l) (unscale d p)=(value l p:ℤ) := by
  have h : (d:ℚ)≠0 := by exact_mod_cast hd
  unfold PlanarMeshRational.value unscaleLine unscale value
  push_cast
  field_simp [h] <;> ring

theorem unscale_valid (d : ℤ) (hd : d≠0) (p : V → ZPoint) (s t : Finset V) (l : ZLine) (h : Valid p s t l) :
    PlanarMeshRational.Valid (unscale d ∘ p) s t (unscaleLine d l) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv; change 0≤PlanarMeshRational.value (unscaleLine d l) (unscale d (p v)); rw [unscale_value d hd]; exact_mod_cast h.1 v hv
  · intro v hv; change PlanarMeshRational.value (unscaleLine d l) (unscale d (p v))≤0; rw [unscale_value d hd]; exact_mod_cast h.2.1 v hv
  · intro v hv hn; change 0<PlanarMeshRational.value (unscaleLine d l) (unscale d (p v)); rw [unscale_value d hd]; exact_mod_cast h.2.2.1 v hv hn
  · intro v hv hn; change PlanarMeshRational.value (unscaleLine d l) (unscale d (p v))<0; rw [unscale_value d hd]; exact_mod_cast h.2.2.2 v hv hn

#print axioms gap_valid
#print axioms testLine_sound
#print axioms checkTree_sound
#print axioms crossCheck_sound
#print axioms separated_branch
#print axioms unscale_valid
end KnotGeometry.PlanarMeshInteger
