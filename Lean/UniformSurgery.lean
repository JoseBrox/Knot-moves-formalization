import UniformMoves
import NamedSurgery

/-! Compose the two explicit surgery templates with the already checked
    closed isotopy chain. No source-specific surgery is an axiom. -/
namespace KnotMoves.Figure2.Uniform

open Named Panels

def block0 (s : Bool) := blockFor s

theorem block_mixed_zero (s : Bool) (k : Nat) :
    mixed (blockWord (blockFor s) k 0)
      (blockWord (blockFor s) k 1 ++ blockWord (blockFor s) k 2) = 0 := by
  unfold blockWord
  -- Relabeling every crossing of a single block is injective.
  have hf : ∀ ⦃x y : Nat⦄, Name.block k x = Name.block k y → x = y := by
    intro x y h
    exact (Name.block.inj h).2
  simp only [tag_map (Name.block k), ← List.map_append,mixed_map _ hf]
  cases s <;> decide +kernel

theorem bundle_mixed_zero (s : Bool) (n : Nat) :
    mixed (bundle (blockFor s) (List.range n) 0)
      (bundle (blockFor s) (List.range n) 1 ++ bundle (blockFor s) (List.range n) 2) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g := blockFor s
    have hn : n ∉ List.range n := by simp
    have h₁ := mixed_bundle_block g n 0 1 (List.range n) hn
    have h₂ := mixed_bundle_block g n 0 2 (List.range n) hn
    have h₃ := mixed_block_bundle g n 0 1 (List.range n) hn
    have h₄ := mixed_block_bundle g n 0 2 (List.range n) hn
    have h₅ := block_mixed_zero s n
    simp only [mixed_append_right] at ih h₅
    simp only [List.range_succ,bundle_append,bundle_cons,bundle_nil,List.append_nil,
      mixed_append_left,mixed_append_right]
    dsimp [g] at h₁ h₂ h₃ h₄
    omega

def upperChunks (g : PureBraid) (ks : List Nat) : List Chunk :=
  [.literal positiveB upperPre,.braid g ks 0 false,.literal positiveB upperPost]
def lowerChunks (g : PureBraid) (ks : List Nat) : List Chunk :=
  [.literal positiveB lowerPre,.braid g ks 2 true,.literal positiveB lowerMid,
    .braid g ks 1 false,.literal positiveB lowerPost]

def bridge (g : PureBraid) (ks : List Nat) : Named.Bridge :=
  ⟨50,53,52,51,upperChunks g ks,lowerChunks g ks,[[.literal positiveB redB]],[1]⟩

def A (g : PureBraid) (ks : List Nat) : Named.Diagram := (bridge g ks).source

set_option maxRecDepth 20000 in
theorem bridge_mixed_zero (s : Bool) (n : Nat) :
    mixed (render (upperChunks (blockFor s) (List.range n)))
      (render (lowerChunks (blockFor s) (List.range n))) = 0 := by
  have h₁ : mixed (fixed positiveB (upperPre++upperPost))
      (fixed positiveB (lowerPre++lowerMid++lowerPost)) = 0 := by decide +kernel
  have h₂ := bundle_mixed_zero s n
  simp only [fixed_append,mixed_append_left,mixed_append_right] at h₁
  simp only [mixed_append_right] at h₂
  simp [render,upperChunks,lowerChunks,Chunk.render] <;> omega

theorem b_raw :
    Isotopy.bRaw = ⟨[upperPost++lowerPre,lowerMid,lowerPost++upperPre],[redB],positiveB⟩ := by
  decide +kernel

def bTail (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positiveB upperPost ++ fixed positiveB lowerPre ++ (bundle g ks 2).reverse ++
    fixed positiveB lowerMid ++ bundle g ks 1 ++ fixed positiveB lowerPost

set_option maxRecDepth 20000 in
theorem bridge_to_B (g : PureBraid) (ks : List Nat) :
    Iso (bridge g ks).target (B g ks) := by
  unfold B bLocal
  rw [b_raw]
  simpa [bridge,Bridge.target,render,upperChunks,lowerChunks,bcContext,plug,fromFixed,
    bTail,Chunk.render,List.append_assoc] using
    Iso.rotate (fixed positiveB upperPre ++ bundle g ks 0) (bTail g ks)
      [fixed positiveB redB] [0,1]

theorem A_to_B (s : Bool) (n : Nat) :
    Surgery (A (blockFor s) (List.range n)) (B (blockFor s) (List.range n)) :=
  .trans (.bridge _ rfl (bridge_mixed_zero s n)) (.iso (bridge_to_B _ _))

/-- The actual local data of C's red disk, with all endpoint coordinates
    tied to the six red visits in cyclic order. -/
def disk : DiskModel :=
  ⟨redC,Blowdown.blackPairs,[25,26,27,28],Blowdown.polygon,Blowdown.endpoints,
    Blowdown.scales,30⟩

set_option maxRecDepth 20000 in
theorem disk_checked : disk.check Blowdown.projection = true := by decide +kernel

theorem disk_frame (ctx : Context) (hf : ctx.f = 0) : (disk.after ctx).f = -1 := by
  unfold DiskModel.after
  simp only [hf]
  decide

/-- Three disk passages in the black traversal occur in order 0,2,1.
    The exterior retains the actual old twist slots. -/
def diskContext (g : PureBraid) (ks : List Nat) : Context :=
  ⟨[0,2,1],
    [[.literal positiveC [-10,9,-8,-11]],
     [.literal positiveC [-13],.braid g ks 0 true,
      .literal positiveC [-7,1,-2,-3,-4,5,6,7,8,-9,12,17,-15],.braid g ks 1 true,
      .literal positiveC [-6,3,19,-22,23,-1,2,-19,-20,21,22,-23,-18,-17]],
     [.literal positiveC [-14,10,11,13,15,16,-21,20,4,-5],.braid g ks 2 false,
      .literal positiveC [-16,18,-12,14]]],
    [0,1,4,5,2,3],0,[1]⟩

/-- The fixed part before the first red-disk passage, at the same old-box
    base point used by C and the computed blow-down output. -/
def diskPrefix (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positiveC [-7,1,-2,-3,-4,5,6,7,8,-9,12,17,-15] ++ (bundle g ks 1).reverse ++
  fixed positiveC [-6,3,19,-22,23,-1,2,-19,-20,21,22,-23,-18,-17]

def diskMiddle (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positiveC [-14,10,11,13,15,16,-21,20,4,-5] ++ bundle g ks 2 ++
  fixed positiveC [-16,18,-12,14]

def diskSuffix (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positiveC [-10,9,-8,-11]

def diskTop (g : PureBraid) (ks : List Nat) : GWord :=
  fixed positiveC [-13] ++ (bundle g ks 0).reverse

set_option maxRecDepth 20000 in
theorem C_to_disk (g : PureBraid) (ks : List Nat) :
    Iso (C g ks) (plug (diskContext g ks) 0 (fromFixed disk.source)) := by
  let u := diskPrefix g ks ++ fixed positiveC [-26,25] ++ diskMiddle g ks
  let v := fixed positiveC [24,-29] ++ diskSuffix g ks ++ fixed positiveC [-28,27] ++ diskTop g ks
  simpa [C,cLocal,cRaw,oldContext,plug,fromFixed,diskContext,disk,DiskModel.source,
    diskPrefix,diskMiddle,diskSuffix,diskTop,u,v,Chunk.render,List.append_assoc,
    fixed,tag,inst,instName,Blowdown.blackPairs,redC,positiveC,blackC,
    FramedLinks.rebase,position] using
    Iso.rotate u v [fixed positiveC redC] [0,1]

set_option maxRecDepth 20000 in
theorem disk_to_blown (g : PureBraid) (ks : List Nat) :
    Iso (plug (disk.after (diskContext g ks)) 0
      (fromFixed (disk.orient Blowdown.projection))) (blown g ks) := by
  let u := diskPrefix g ks ++ fixed Blowdown.blownPositive [-38,37,-36,31] ++ diskMiddle g ks
  let v := fixed Blowdown.blownPositive [30,36,34,-35,-33,-32,-31,-30] ++
    diskSuffix g ks ++ fixed Blowdown.blownPositive [-37,-34,32,33,35,38] ++ diskTop g ks
  simpa [blown,blownLocal,cRaw,oldContext,plug,fromFixed,diskContext,disk,DiskModel.after,
    DiskModel.orient,DiskModel.source,diskPrefix,diskMiddle,diskSuffix,diskTop,u,v,
    Chunk.render,List.append_assoc,fixed,tag,inst,instName,Blowdown.blackPairs,
    Blowdown.blownWord,Blowdown.blownPositive,Blowdown.projection,redC,positiveC,
    FramedLinks.rebase,position,FramedLinks.blowDownFraming,FramedLinks.linking,
    FramedLinks.crossingSum,Tangles.labels] using
    Iso.rotate v u [] [-1]

set_option maxRecDepth 20000 in
theorem C_to_blown (g : PureBraid) (ks : List Nat) :
    Surgery (C g ks) (blown g ks) := by
  apply Surgery.trans (.iso (C_to_disk g ks))
  apply Surgery.trans _ (.iso (disk_to_blown g ks))
  apply Surgery.disk disk Blowdown.projection (diskContext g ks) disk_checked rfl
  · exact ⟨rfl,fun h => by contradiction⟩
  · exact ⟨rfl,fun h => by contradiction⟩

/-- The explicitly evaluated closed-word surgery chain from the top
    panel to the -1-framed circle, uniformly for all integer parameters.
    This is still a diagrammatic theorem; P8 is the geometric bridge. -/
theorem figure2_closed (m : Int) :
    Surgery (A (blockFor (decide ((-m)<0))) (List.range m.natAbs)) unknot := by
  let s := decide ((-m)<0)
  exact .trans (A_to_B s m.natAbs)
    (.trans (.iso (bc (blockFor s) (List.range m.natAbs)))
      (.trans (C_to_blown (blockFor s) (List.range m.natAbs))
        (.iso (blown_to_unknot s m.natAbs))))

#print axioms block_mixed_zero
#print axioms bundle_mixed_zero
#print axioms bridge_mixed_zero
#print axioms A_to_B
#print axioms disk_checked
#print axioms C_to_blown
#print axioms figure2_closed

end KnotMoves.Figure2.Uniform
