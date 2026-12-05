import UniformFamilies

/-!
Glue a single checked local sweep/absorption move into an explicitly
evaluated closed word, then induct on the number of twist blocks.
The variable-length exterior is never normalized or searched.
-/
namespace KnotMoves.Figure2.Uniform

open Named

def blockFor (negative : Bool) : PureBraid := if negative then minus else plus

def lit (w : Word) : Chunk := .literal positive w

def fixedL (w : Word) : LWord := tag Label.fixed positive w

def sweepLocal : Local :=
  ⟨[fixedL Slide.top,fixedL Slide.middle,fixedL Slide.bottom,fixedL Slide.diagonal],[]⟩

def sweepBlock (left : Bool) (g : PureBraid) : Local :=
  let a := fixedL Slide.top
  let b := fixedL Slide.middle
  let c := fixedL Slide.bottom
  let d := fixedL Slide.diagonal
  let u := (localBlock g 0).reverse
  let v := (localBlock g 1).reverse
  let w := localBlock g 2
  if left then ⟨[a++u,b++v,w++c,d],[]⟩
  else ⟨[u++a,v++b,c++w,d],[]⟩

set_option maxRecDepth 20000 in
theorem sweep_keys (s : Bool) :
    key (sweepBlock true (blockFor s)) = Relative.attachSide true (blockFor s).word Slide.sweep ∧
    key (sweepBlock false (blockFor s)) = Relative.attachSide false (blockFor s).word Slide.sweep := by
  cases s <;> decide +kernel

theorem sweep_equiv (s : Bool) :
    Relative.Equiv (key (sweepBlock true (blockFor s))) (key (sweepBlock false (blockFor s))) := by
  rw [(sweep_keys s).1,(sweep_keys s).2]
  cases s
  · exact Slide.slide_plus
  · exact Slide.slide_minus

/-- After arcs in order top, middle, diagonal, bottom. The left/right
    block lists are in physical left-to-right order. -/
def sweepContext (g : PureBraid) (l r : List Nat) : Context :=
  ⟨[0,1,3,2],
    [[.braid g l 0 true,lit Slide.connector1,.braid g r 1 true],
     [.braid g l 1 true,lit Slide.connector2],
     [lit Slide.connector3,.braid g l 2 false],
     [.braid g r 2 false,lit Slide.connector4,.braid g r 0 true]],
    [0,1,3,4,7,6,5,2],-1,[]⟩

def Dlayers (g : PureBraid) (l r : List Nat) : Named.Diagram :=
  plug (sweepContext g l r) 0 sweepLocal

@[simp] theorem inst_fixedL (k : Nat) (w : Word) : inst k (fixedL w) = fixed positive w :=
  inst_tag_fixed ..

@[simp] theorem lit_render (w : Word) : (lit w).render = fixed positive w := rfl

set_option maxRecDepth 20000 in
theorem sweep_left_plug (g : PureBraid) (l r : List Nat) (k : Nat) :
    plug (sweepContext g l r) k (sweepBlock true g) = Dlayers g (l++[k]) r := by
  simp [plug,sweepContext,sweepBlock,Dlayers,sweepLocal,Chunk.render,
    List.reverse_append,List.append_assoc]

/-- The suffix after the first visit to the right-hand active top block. -/
def sweepTail (g : PureBraid) (l r : List Nat) (k : Nat) : GWord :=
  fixed positive Slide.top ++ (bundle g l 0).reverse ++ fixed positive Slide.connector1 ++
  (bundle g r 1).reverse ++ (blockWord g k 1).reverse ++ fixed positive Slide.middle ++
  (bundle g l 1).reverse ++ fixed positive Slide.connector2 ++ fixed positive Slide.diagonal ++
  fixed positive Slide.connector3 ++ bundle g l 2 ++ fixed positive Slide.bottom ++
  blockWord g k 2 ++ bundle g r 2 ++ fixed positive Slide.connector4 ++ (bundle g r 0).reverse

set_option maxRecDepth 20000 in
theorem sweep_right_plug (g : PureBraid) (l r : List Nat) (k : Nat) :
    Iso (plug (sweepContext g l r) k (sweepBlock false g)) (Dlayers g l (k::r)) := by
  simpa [plug,sweepContext,sweepBlock,Dlayers,sweepLocal,sweepTail,Chunk.render,
    List.reverse_append,List.append_assoc] using
    Iso.rotate (blockWord g k 0).reverse (sweepTail g l r k) [] [-1]

set_option maxRecDepth 20000 in
theorem one_slide (s : Bool) (l r : List Nat) (k : Nat)
    (hl : k ∉ l) (hr : k ∉ r) :
    Iso (Dlayers (blockFor s) (l++[k]) r) (Dlayers (blockFor s) l (k::r)) := by
  rw [← sweep_left_plug]
  apply Iso.trans _ (sweep_right_plug (blockFor s) l r k)
  apply Iso.relative (sweepContext (blockFor s) l r) k
    (sweepBlock true (blockFor s)) (sweepBlock false (blockFor s))
  · refine ⟨?_,?_⟩
    · cases s <;> rfl
    · intro _
      simpa [Context.copies,sweepContext,Chunk.copies,lit,hl,hr]
  · refine ⟨?_,?_⟩
    · cases s <;> rfl
    · intro _
      simpa [Context.copies,sweepContext,Chunk.copies,lit,hl,hr]
  exact sweep_equiv s

/-- Move all n left blocks across the sweep, leaving arbitrary later
    blocks alone. Names 0,...,n-1 are fresh in the right context. -/
theorem slide_all (s : Bool) (n : Nat) (r : List Nat)
    (hr : ∀ k ∈ r, n ≤ k) :
    Iso (Dlayers (blockFor s) (List.range n) r)
      (Dlayers (blockFor s) [] (List.range n ++ r)) := by
  induction n generalizing r with
  | zero => exact .refl _
  | succ n ih =>
    have h₁ : n ∉ List.range n := by simp
    have h₂ : n ∉ r := by
      intro hn
      have := hr n hn
      omega
    have h₃ : ∀ k ∈ n::r, n ≤ k := by
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (hr k hk)
    simpa [List.range_succ,List.append_assoc] using
      Iso.trans (one_slide s (List.range n) r n h₁ h₂) (ih (n::r) h₃)

/-- Identify the old-box D word with the left presentation of the sweep,
    including the actual cyclic start point. -/
theorem left_raw : cRaw initial positive =
    ⟨[Slide.connector1 ++ Slide.middle,
      Slide.connector2 ++ Slide.diagonal ++ Slide.connector3,
      Slide.bottom ++ Slide.connector4 ++ Slide.top],[],positive⟩ := by decide +kernel

def oldTail (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positive Slide.connector1 ++ fixed positive Slide.middle ++
  (bundle g ks 1).reverse ++ fixed positive Slide.connector2 ++ fixed positive Slide.diagonal ++
  fixed positive Slide.connector3 ++ bundle g ks 2 ++ fixed positive Slide.bottom ++
  fixed positive Slide.connector4

set_option maxRecDepth 20000 in
theorem old_to_layers (g : PureBraid) (ks : List Nat) :
    Iso (Dold g ks) (Dlayers g ks []) := by
  unfold Dold leftLocal
  rw [left_raw]
  simpa [plug,oldContext,Dlayers,sweepContext,sweepLocal,fromFixed,oldTail,Chunk.render,
    List.append_assoc] using
    Iso.rotate (oldTail g ks) (fixed positive Slide.top ++ (bundle g ks 0).reverse) [] [-1]

/-! The printed box is next to the right four-ended tangle. -/
def rightA : Word := [8,-9,12]
def rightB : Word := [-12,11,-10,9,-8,10,-11]
def outsideA : Word := outside.a
def outsideB : Word := outside.b

def rightLocal : Local := ⟨[fixedL rightA,fixedL rightB],[]⟩

def rightBlock (g : PureBraid) : Local :=
  ⟨[fixedL rightA ++ (localBlock g 1).reverse,
    localBlock g 2 ++ fixedL rightB ++ (localBlock g 0).reverse],[]⟩

def rightContext (g : PureBraid) (ks : List Nat) : Context :=
  ⟨[0,1],[[.braid g ks 1 true,lit outsideA,.braid g ks 2 false],
    [.braid g ks 0 true,lit outsideB]],[0,3,1,2],-1,[]⟩

def Dprinted (g : PureBraid) (ks : List Nat) : Named.Diagram :=
  plug (rightContext g ks) 0 rightLocal

theorem right_key : twoKey rightLocal = right := by decide +kernel

theorem right_block_key (s : Bool) :
    twoKey (rightBlock (blockFor s)) = Tangles.attach (blockFor s).word right := by
  cases s <;> decide +kernel

theorem right_equiv (s : Bool) :
    Tangles.Equiv (twoKey (rightBlock (blockFor s))) (twoKey rightLocal) := by
  rw [right_block_key,right_key]
  cases s
  · exact plus_absorbed
  · exact minus_absorbed

theorem right_connectors :
    Slide.top ++ Slide.connector1 = outsideB ++ rightA ∧
    Slide.middle ++ Slide.connector2 ++ Slide.diagonal ++ Slide.connector3 ++ Slide.bottom = outsideA ∧
    Slide.connector4 = rightB := by decide +kernel

/-- The last displayed box is the same closed word as the right tangle
    closure, up to a change of starting point. -/
def printedTail (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positive rightA ++ (bundle g ks 1).reverse ++ fixed positive outsideA ++
  bundle g ks 2 ++ fixed positive rightB ++ (bundle g ks 0).reverse

set_option maxRecDepth 20000 in
theorem layers_to_printed (g : PureBraid) (ks : List Nat) :
    Iso (Dlayers g [] ks) (Dprinted g ks) := by
  have h₁ := congrArg (fixed positive) right_connectors.1
  have h₂ := congrArg (fixed positive) right_connectors.2.1
  have h₃ := congrArg (fixed positive) right_connectors.2.2
  simp only [fixed_append] at h₁ h₂
  have h₁' (w : GWord) : fixed positive Slide.top ++ (fixed positive Slide.connector1 ++ w) =
      fixed positive outsideB ++ (fixed positive rightA ++ w) := by
    simpa [List.append_assoc] using congrArg (fun z => z ++ w) h₁
  have h₂' (w : GWord) :
      fixed positive Slide.middle ++ (fixed positive Slide.connector2 ++
      (fixed positive Slide.diagonal ++ (fixed positive Slide.connector3 ++
      (fixed positive Slide.bottom ++ w)))) = fixed positive outsideA ++ w := by
    simpa [List.append_assoc] using congrArg (fun z => z ++ w) h₂
  have hs : Dlayers g [] ks = ⟨[fixed positive outsideB ++ printedTail g ks],[-1]⟩ := by
    simp [Dlayers,plug,sweepContext,sweepLocal,Chunk.render,lit,printedTail,List.append_assoc,
      h₁',h₂',h₃]
  have ht : Dprinted g ks = ⟨[printedTail g ks ++ fixed positive outsideB],[-1]⟩ := by
    simp [Dprinted,plug,rightContext,rightLocal,Chunk.render,lit,printedTail,List.append_assoc]
  rw [hs,ht]
  exact Iso.rotate _ _ [] [-1]

set_option maxRecDepth 20000 in
theorem right_plug (g : PureBraid) (ks : List Nat) (k : Nat) :
    plug (rightContext g ks) k (rightBlock g) = Dprinted g (ks++[k]) := by
  simp [plug,rightContext,rightBlock,Dprinted,rightLocal,Chunk.render,
    List.reverse_append,List.append_assoc]

set_option maxRecDepth 20000 in
theorem one_absorb (s : Bool) (ks : List Nat) (k : Nat) (hk : k ∉ ks) :
    Iso (Dprinted (blockFor s) (ks++[k])) (Dprinted (blockFor s) ks) := by
  rw [← right_plug]
  have he : plug (rightContext (blockFor s) ks) k rightLocal =
      Dprinted (blockFor s) ks := by
    simp [plug,rightContext,rightLocal,Dprinted,Chunk.render]
  rw [← he]
  apply Iso.two (rightContext (blockFor s) ks) k (rightBlock (blockFor s)) rightLocal
  · refine ⟨?_,?_⟩
    · cases s <;> rfl
    · intro _
      simpa [Context.copies,rightContext,Chunk.copies,lit,hk]
  · exact ⟨rfl,fun h => by contradiction⟩
  · cases s <;> decide +kernel
  · rfl
  · exact right_equiv s

theorem absorb_all (s : Bool) (n : Nat) :
    Iso (Dprinted (blockFor s) (List.range n)) (Dprinted (blockFor s) []) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.range_succ]
    exact .trans (one_absorb s (List.range n) n (by simp)) ih

def unknot : Named.Diagram := ⟨[[]],[-1]⟩

theorem zero_printed (s : Bool) :
    Dprinted (blockFor s) [] = ⟨[fixed positive initial],[-1]⟩ := by
  cases s <;> decide +kernel

theorem printed_to_unknot (s : Bool) (n : Nat) :
    Iso (Dprinted (blockFor s) (List.range n)) unknot := by
  apply Iso.trans (absorb_all s n)
  rw [zero_printed]
  exact .closed positive initial [] (-1) zeroTwist_reduces

/-- A single closed-word certificate: the computed blow-down output,
    for every integer twist exponent, reduces to the framed unknot. -/
theorem blown_to_unknot (s : Bool) (n : Nat) :
    Iso (blown (blockFor s) (List.range n)) unknot := by
  apply Iso.trans (blown_to_old (blockFor s) (List.range n))
  apply Iso.trans (old_to_layers (blockFor s) (List.range n))
  apply Iso.trans (slide_all s n [] (by simp))
  simp only [List.append_nil]
  apply Iso.trans (layers_to_printed (blockFor s) (List.range n))
  exact printed_to_unknot s n

#print axioms sweep_keys
#print axioms one_slide
#print axioms slide_all
#print axioms old_to_layers
#print axioms right_block_key
#print axioms layers_to_printed
#print axioms absorb_all
#print axioms blown_to_unknot

end KnotMoves.Figure2.Uniform
