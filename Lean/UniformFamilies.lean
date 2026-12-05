import NamedDiagrams

/-!
The uniform closed-word assembly uses one set of crossing names in each
source diagram, and a distinct namespace for every full-twist block.
The source words and all closure connectors are explicit.
-/
namespace KnotMoves.Figure2.Uniform

open Named
open Panels

def plus : PureBraid := ⟨fullPlus,plus_pure⟩
def minus : PureBraid := ⟨fullMinus,minus_pure⟩

def signBraid (m : Int) : PureBraid := if m < 0 then minus else plus

def bLocal : Local := fromFixed Isotopy.bRaw

def cRaw (w : Word) (p : List Nat) : Relative.Diagram :=
  let z := FramedLinks.rebase w (position (-7) w)
  let i := position (-6) z
  let j := position (-16) z
  ⟨[z.take i,(z.drop i).take (j-i),z.drop j],[],p⟩

def cLocal : Local :=
  fromFixed { cRaw blackC positiveC with cycles := [redC] }

def cRevLocal : Local :=
  ⟨cLocal.arcs.reverse.map List.reverse,cLocal.cycles.map List.reverse⟩

def blownLocal : Local := fromFixed (cRaw Blowdown.blownWord Blowdown.blownPositive)
def leftLocal : Local := fromFixed (cRaw initial positive)

set_option maxRecDepth 20000 in
theorem b_key : detourKey bLocal = Isotopy.b := by decide +kernel
set_option maxRecDepth 20000 in
theorem c_key : detourKey cRevLocal = Isotopy.c := by decide +kernel
set_option maxRecDepth 20000 in
theorem blown_key : key blownLocal = Blowdown.postBlow := by decide +kernel
set_option maxRecDepth 20000 in
theorem left_key : key leftLocal = Blowdown.leftBoxD := by decide +kernel

/-- (+,+,-) B orientations, also used for simultaneously reversed C. -/
def bcContext (g : PureBraid) (ks : List Nat) : Context :=
  ⟨[0,1,2],[[.braid g ks 2 true],[.braid g ks 1 false],[.braid g ks 0 false]],
    [0,4,1,2,3,5],0,[1]⟩

/-- Original (-,-,+) C/D orientations. -/
def oldContext (g : PureBraid) (ks : List Nat) (f : Int) (fs : List Int) : Context :=
  ⟨[0,1,2],[[.braid g ks 1 true],[.braid g ks 2 false],[.braid g ks 0 true]],
    [0,5,1,4,3,2],f,fs⟩

def B (g : PureBraid) (ks : List Nat) : Named.Diagram := plug (bcContext g ks) 0 bLocal
def CRev (g : PureBraid) (ks : List Nat) : Named.Diagram := plug (bcContext g ks) 0 cRevLocal
def C (g : PureBraid) (ks : List Nat) : Named.Diagram := plug (oldContext g ks 0 [1]) 0 cLocal
def blown (g : PureBraid) (ks : List Nat) : Named.Diagram := plug (oldContext g ks (-1) []) 0 blownLocal
def Dold (g : PureBraid) (ks : List Nat) : Named.Diagram := plug (oldContext g ks (-1) []) 0 leftLocal

set_option maxRecDepth 20000 in
theorem bc_relative (g : PureBraid) (ks : List Nat) : Iso (B g ks) (CRev g ks) := by
  apply Iso.detour (bcContext g ks) 0 bLocal cRevLocal
  · exact ⟨rfl,fun h => by contradiction⟩
  · exact ⟨rfl,fun h => by contradiction⟩
  change Detour.Isotopy Isotopy.boundary (detourKey bLocal) (detourKey cRevLocal)
  rw [b_key,c_key]
  exact Isotopy.middle_to_bottom_relative

/-- Reversing both components preserves all crossing signs. The start
    point of the reversed black component moves past the top braid. -/
set_option maxRecDepth 20000 in
theorem C_orientation (g : PureBraid) (ks : List Nat) :
    Iso (CRev g ks) (C g ks) := by
  let a := inst 0 (cLocal.arcs.getD 0 [])
  let b := inst 0 (cLocal.arcs.getD 1 [])
  let c := inst 0 (cLocal.arcs.getD 2 [])
  let d := inst 0 (cLocal.cycles.getD 0 [])
  have hC : C g ks =
      ⟨[a ++ (bundle g ks 1).reverse ++ b ++ bundle g ks 2 ++ c ++
        (bundle g ks 0).reverse,d],[0,1]⟩ := by
    simp [C,plug,oldContext,a,b,c,d,Chunk.render,List.append_assoc] <;> rfl
  have hRev : CRev g ks =
      ⟨[c.reverse ++ (bundle g ks 2).reverse ++ b.reverse ++ bundle g ks 1 ++
        a.reverse ++ bundle g ks 0,d.reverse],[0,1]⟩ := by
    simp [CRev,plug,bcContext,cRevLocal,a,b,c,d,Chunk.render,List.append_assoc]
    <;> rfl
  rw [hRev,hC]
  apply Iso.trans (Iso.reverse _)
  simpa [reverseAll,List.reverse_append,List.append_assoc] using
    Iso.rotate (bundle g ks 0).reverse
      (a ++ (bundle g ks 1).reverse ++ b ++ bundle g ks 2 ++ c) [d] [0,1]

theorem bc (g : PureBraid) (ks : List Nat) : Iso (B g ks) (C g ks) :=
  .trans (bc_relative g ks) (C_orientation g ks)

set_option maxRecDepth 20000 in
theorem blown_to_old (g : PureBraid) (ks : List Nat) : Iso (blown g ks) (Dold g ks) := by
  apply Iso.relative (oldContext g ks (-1) []) 0 blownLocal leftLocal
  · exact ⟨rfl,fun h => by contradiction⟩
  · exact ⟨rfl,fun h => by contradiction⟩
  rw [blown_key,left_key]
  exact Blowdown.post_blown_relative

#print axioms b_key
#print axioms c_key
#print axioms blown_key
#print axioms left_key
#print axioms bc
#print axioms blown_to_old

end KnotMoves.Figure2.Uniform
