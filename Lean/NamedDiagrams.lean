import Figure2Slide
import SurgeryAlgebra

/-!
Explicit closed words with disjoint crossing namespaces. A fixed crossing
and crossing j of twist-block copy i have different names, independently
of the number of copies. Every visit stores its handedness as well as
its over/under status.

The relations below are diagrammatic certificate composition, not a
definition of ambient isotopy or of diffeomorphism. The context checks
guard the port order and label separation; geometric realization and
the local-move soundness theorem are separate obligations.
-/
namespace KnotMoves.Named

inductive Label where
  | fixed (n : Nat)
  | active (n : Nat)
  deriving BEq, DecidableEq, Repr

inductive Name where
  | fixed (n : Nat)
  | block (copy n : Nat)
  deriving BEq, DecidableEq, Repr

structure Visit (α : Type) where
  name : α
  over : Bool
  positive : Bool
  deriving BEq, DecidableEq, Repr

abbrev LWord := List (Visit Label)
abbrev GWord := List (Visit Name)

def tag (mk : Nat → α) (p : List Nat) (w : Word) : List (Visit α) :=
  w.map fun x => ⟨mk x.natAbs, decide (x > 0), p.contains x.natAbs⟩

def fixed (p : List Nat) (w : Word) : GWord := tag Name.fixed p w

def instName (k : Nat) : Label → Name
  | .fixed n => .fixed n
  | .active n => .block k n

def inst (k : Nat) (w : LWord) : GWord :=
  w.map fun v => ⟨instName k v.name,v.over,v.positive⟩

@[simp] theorem inst_tag_fixed (k : Nat) (p : List Nat) (w : Word) :
    inst k (tag Label.fixed p w) = fixed p w := by
  simp [inst, tag, fixed, List.map_map, Function.comp_def, instName]

@[simp] theorem inst_tag_active (k : Nat) (p : List Nat) (w : Word) :
    inst k (tag Label.active p w) = tag (Name.block k) p w := by
  simp [inst, tag, List.map_map, Function.comp_def, instName]

@[simp] theorem inst_append (k : Nat) (u v : LWord) :
    inst k (u ++ v) = inst k u ++ inst k v := List.map_append ..

@[simp] theorem inst_reverse (k : Nat) (w : LWord) :
    inst k w.reverse = (inst k w).reverse := by simp [inst]

@[simp] theorem fixed_append (p : List Nat) (u v : Word) :
    fixed p (u ++ v) = fixed p u ++ fixed p v := List.map_append ..

@[simp] theorem fixed_reverse (p : List Nat) (w : Word) :
    fixed p w.reverse = (fixed p w).reverse := by simp [fixed, tag]

structure Local where
  arcs : List LWord
  cycles : List LWord
  deriving BEq, DecidableEq, Repr

def fromFixed (t : Relative.Diagram) : Local :=
  ⟨t.arcs.map (tag Label.fixed t.positive),t.cycles.map (tag Label.fixed t.positive)⟩

def allVisits (t : Local) : LWord := (t.arcs ++ t.cycles).flatten

def firstLabels (w : LWord) : List Label :=
  w.foldl (fun acc v => if acc.contains v.name then acc else acc ++ [v.name]) []

def idx (x : Label) : List Label → Nat
  | [] => 0
  | a::as => if x == a then 1 else idx x as + 1

/-- Forget only arbitrary crossing names. The normalized visit order and
    handedness are calculated, rather than supplied by the certificate. -/
def key (t : Local) : Relative.Diagram :=
  let w := allVisits t
  let ns := firstLabels w
  let code := fun v : Visit Label =>
    let n := Int.ofNat (idx v.name ns)
    if v.over then n else -n
  ⟨t.arcs.map (List.map code),t.cycles.map (List.map code),
    ((ns.filter fun n => w.any fun v => v.name == n && v.positive).map fun n => idx n ns)⟩

def consistent (t : Local) : Bool :=
  let w := allVisits t
  w.all (fun v => w.all (fun u => u.name != v.name || u.positive == v.positive)) &&
    Relative.valid (key t)

def fixedLabels (t : Local) : List Nat :=
  (allVisits t).filterMap fun v => match v.name with
    | .fixed n => some n
    | .active _ => none

def usesActive (t : Local) : Bool :=
  (allVisits t).any fun v => match v.name with
    | .active _ => true
    | .fixed _ => false

def twoKey (t : Local) : Tangles.Tangle :=
  let d := key t
  ⟨d.arcs.getD 0 [],d.arcs.getD 1 [],d.positive⟩

def detourKey (t : Local) : Relative.Diagram := Detour.canonical (key t)

structure PureBraid where
  word : Tangles.Braid
  pure : Tangles.isPure word = true

def strand (g : PureBraid) (i : Nat) : Word :=
  (Tangles.evaluate g.word).words.getD i []

def blockSigns (g : PureBraid) : List Nat := (Tangles.evaluate g.word).positive

def localBlock (g : PureBraid) (i : Nat) : LWord := tag Label.active (blockSigns g) (strand g i)

def blockWord (g : PureBraid) (k i : Nat) : GWord := tag (Name.block k) (blockSigns g) (strand g i)

def bundle (g : PureBraid) (ks : List Nat) (i : Nat) : GWord :=
  ks.flatMap fun k => blockWord g k i

@[simp] theorem bundle_nil (g : PureBraid) (i : Nat) : bundle g [] i = [] := rfl
@[simp] theorem bundle_cons (g : PureBraid) (k i : Nat) (ks : List Nat) :
    bundle g (k::ks) i = blockWord g k i ++ bundle g ks i := rfl
@[simp] theorem bundle_append (g : PureBraid) (ks ls : List Nat) (i : Nat) :
    bundle g (ks++ls) i = bundle g ks i ++ bundle g ls i := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ih, List.append_assoc]

@[simp] theorem inst_localBlock (g : PureBraid) (k i : Nat) :
    inst k (localBlock g i) = blockWord g k i := inst_tag_active ..

inductive Chunk where
  | literal (positive : List Nat) (word : Word)
  | braid (g : PureBraid) (copies : List Nat) (strand : Nat) (backwards : Bool)

def Chunk.render : Chunk → GWord
  | .literal p w => fixed p w
  | .braid g ks i rev => if rev then (bundle g ks i).reverse else bundle g ks i

def Chunk.fixedLabels : Chunk → List Nat
  | .literal _ w => w.map Int.natAbs
  | .braid _ _ _ _ => []

def Chunk.copies : Chunk → List Nat
  | .literal _ _ => []
  | .braid _ ks _ _ => ks

structure Context where
  /-- Index of each successive oriented local arc in the black component. -/
  order : List Nat
  /-- Outside connectors immediately after the successive local arcs. -/
  after : List (List Chunk)
  boundary : List Nat
  f : Int
  fs : List Int

def Context.fixedLabels (c : Context) : List Nat := c.after.flatten.flatMap Chunk.fixedLabels
def Context.copies (c : Context) : List Nat := c.after.flatten.flatMap Chunk.copies

def Context.staticOK (c : Context) (t : Local) : Bool :=
  consistent t &&
  c.order.length == t.arcs.length &&
  c.after.length == t.arcs.length &&
  distinct c.order && c.order.all (fun i => decide (i < t.arcs.length)) &&
  Detour.boundaryOK c.boundary t.arcs.length &&
  c.fs.length == t.cycles.length &&
  !(Named.fixedLabels t).any (fun n => c.fixedLabels.contains n)

/-- An active block name must be fresh in the outside connectors. -/
def Context.safe (c : Context) (t : Local) (k : Nat) : Prop :=
  c.staticOK t = true ∧ (usesActive t = true → k ∉ c.copies)

structure Diagram where
  components : List GWord
  framings : List Int
  deriving BEq, DecidableEq, Repr

def plug (c : Context) (k : Nat) (t : Local) : Diagram :=
  ⟨[(c.order.zip c.after).flatMap (fun (i,cs) =>
      inst k (t.arcs.getD i []) ++ cs.flatMap Chunk.render)] ++
    t.cycles.map (inst k), c.f :: c.fs⟩

def reverseAll (d : Diagram) : Diagram := {d with components := d.components.map List.reverse}

/-- The elementary certificate relations are lifted into actual closed
    words using the same outside connectors. Labels of the two local
    inputs may differ; their respective renamings are determined by key.
    No source-specific transition is a constructor. -/
inductive Iso : Diagram → Diagram → Prop where
  | refl (d : Diagram) : Iso d d
  | symm {d e : Diagram} : Iso d e → Iso e d
  | trans {d e f : Diagram} : Iso d e → Iso e f → Iso d f
  | rotate (u v : GWord) (rest : List GWord) (fs : List Int) :
      Iso ⟨(u++v)::rest,fs⟩ ⟨(v++u)::rest,fs⟩
  | reverse (d : Diagram) : Iso d (reverseAll d)
  | relative (c : Context) (k : Nat) (t u : Local)
      (ht : c.safe t k) (hu : c.safe u k)
      (h : Relative.Equiv (key t) (key u)) :
      Iso (plug c k t) (plug c k u)
  | detour (c : Context) (k : Nat) (t u : Local)
      (ht : c.safe t k) (hu : c.safe u k)
      (h : Detour.Isotopy c.boundary (detourKey t) (detourKey u)) :
      Iso (plug c k t) (plug c k u)
  | two (c : Context) (k : Nat) (t u : Local)
      (ht : c.safe t k) (hu : c.safe u k)
      (ha : t.arcs.length = 2 ∧ u.arcs.length = 2 ∧ t.cycles = [] ∧ u.cycles = [])
      (hb : c.boundary = [0,3,1,2])
      (h : Tangles.Equiv (twoKey t) (twoKey u)) :
      Iso (plug c k t) (plug c k u)
  | closed (p : List Nat) (w v : Word) (f : Int) (h : Reaches p w v) :
      Iso ⟨[fixed p w],[f]⟩ ⟨[fixed p v],[f]⟩

end KnotMoves.Named
