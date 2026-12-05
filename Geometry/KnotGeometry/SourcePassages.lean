import KnotGeometry.MarkedDiskCollars
import Figure2Blowdown

/-!
Identify the five actual trimmed polygon passages with height-parametrized
affine paths in the verified graph bicollars. Also tie the three C paths
to the exact ordered crossing pairs of the disk-twist checker, and the two
A paths to the blue bridge crossing visits. This is a marked-region
identification at m=0, not a proof of the surgical replacements.
-/
noncomputable section
namespace KnotGeometry.SourcePassages
open PolygonRealization GraphDisks PanelDisks Figure2Realizations MarkedDiskCollars

theorem flat_piece (g : Rectangle) (a b : V) (p : GraphDisks.Piece)
    (h : p.ok g a b) (t : ℝ) (ht : (p.lo : ℝ) ≤ t) (ht' : t ≤ (p.hi : ℝ)) :
    flatten g (atR a b t) =
      (mix (a.x : ℝ) (b.x : ℝ) t, mix (a.y : ℝ) (b.y : ℝ) t,
        (g.diffQ (atQ a b p.lo) : ℝ) + (slopeQ g a b p : ℝ)*(t-(p.lo : ℝ))) := by
  change (_,_,g.diffR (atR a b t)) = _
  rw [linear_diff g a b p h t ht ht']
  rfl

def edgeA0 : E panelA := ⟨⟨0,by decide⟩,⟨44,by decide⟩⟩
def pieceA0 : GraphDisks.Piece := ⟨0,1,.hit (1/2) true⟩
def paramA0 (s : ℝ) : ℝ := 1/2+s/4

theorem flatA0 (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatten gridA (atR (start panelA edgeA0) (finish panelA edgeA0) (paramA0 s)) =
      (30+5*s,200,s) := by
  have hp : pieceA0.ok gridA (start panelA edgeA0) (finish panelA edgeA0) := by decide +kernel
  have hd : gridA.diffQ (atQ (start panelA edgeA0) (finish panelA edgeA0) pieceA0.lo) = (-2 : ℚ) := by decide +kernel
  have hk : slopeQ gridA (start panelA edgeA0) (finish panelA edgeA0) pieceA0 = (4 : ℚ) := by decide +kernel
  have h₀ : (pieceA0.lo : ℝ) ≤ paramA0 s := by norm_num [pieceA0,paramA0] <;> linarith
  have h₁ : paramA0 s ≤ (pieceA0.hi : ℝ) := by norm_num [pieceA0,paramA0] <;> linarith
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelA edgeA0 = (⟨20,200,-1,-50,true⟩ : V) from rfl,
      show finish panelA edgeA0 = (⟨40,200,1,51,true⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix,paramA0] <;> ring
  · apply Prod.ext
    · norm_num [mix,paramA0] <;> ring
    · norm_num [pieceA0,paramA0] <;> ring

/-- The whole marked passage, with its source orientation (increasing
    polygon parameter), not just an isolated disk intersection. -/
theorem trimA0 (t : Time) :
    InSlab gridA width (linkMap panelA (sampleLink panelA edgeA0 t)) ↔
      ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ t.val = paramA0 s := by
  have he := panelA_collar edgeA0 (by decide) t
  have hb : expectedBandA edgeA0.1.val edgeA0.2.val = [(19/40,21/40)] := by decide +kernel
  rw [hb] at he
  simp only [List.mem_singleton,exists_eq_left] at he
  rw [he]
  constructor
  · rintro ⟨hl,hu⟩
    norm_num at hl hu
    refine ⟨4*(t.val-1/2),by linarith,by linarith,?_⟩
    unfold paramA0
    ring
  · rintro ⟨s,hl,hu,hs⟩
    rw [hs]
    norm_num [paramA0]
    constructor <;> linarith

def edgeA1 : E panelA := ⟨⟨1,by decide⟩,⟨69,by decide⟩⟩
def pieceA1 : GraphDisks.Piece := ⟨0,1,.hit (10/23) false⟩
def paramA1 (s : ℝ) : ℝ := 10/23-24*s/23

theorem flatA1 (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatten gridA (atR (start panelA edgeA1) (finish panelA edgeA1) (paramA1 s)) =
      (30,2200/23+240*s/23,s) := by
  have hp : pieceA1.ok gridA (start panelA edgeA1) (finish panelA edgeA1) := by decide +kernel
  have hd : gridA.diffQ (atQ (start panelA edgeA1) (finish panelA edgeA1) pieceA1.lo) = (5/12 : ℚ) := by decide +kernel
  have hk : slopeQ gridA (start panelA edgeA1) (finish panelA edgeA1) pieceA1 = (-23/24 : ℚ) := by decide +kernel
  have h₀ : (pieceA1.lo : ℝ) ≤ paramA1 s := by norm_num [pieceA1,paramA1] <;> linarith
  have h₁ : paramA1 s ≤ (pieceA1.hi : ℝ) := by norm_num [pieceA1,paramA1] <;> linarith
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelA edgeA1 = (⟨30,100,0,0,false⟩ : V) from rfl,
      show finish panelA edgeA1 = (⟨30,90,0,0,false⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix,paramA1] <;> ring
  · apply Prod.ext
    · norm_num [mix,paramA1] <;> ring
    · norm_num [pieceA1,paramA1] <;> ring

/-- The whole marked passage, with its source orientation (increasing
    polygon parameter), not just an isolated disk intersection. -/
theorem trimA1 (t : Time) :
    InSlab gridA width (linkMap panelA (sampleLink panelA edgeA1 t)) ↔
      ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ t.val = paramA1 s := by
  have he := panelA_collar edgeA1 (by decide) t
  have hb : expectedBandA edgeA1.1.val edgeA1.2.val = [(38/115,62/115)] := by decide +kernel
  rw [hb] at he
  simp only [List.mem_singleton,exists_eq_left] at he
  rw [he]
  constructor
  · rintro ⟨hl,hu⟩
    norm_num at hl hu
    refine ⟨(10/23-t.val)*23/24,by linarith,by linarith,?_⟩
    unfold paramA1
    ring
  · rintro ⟨s,hl,hu,hs⟩
    rw [hs]
    norm_num [paramA1]
    constructor <;> linarith

def edgeC0 : E panelC := ⟨⟨0,by decide⟩,⟨58,by decide⟩⟩
def pieceC0 : GraphDisks.Piece := ⟨0,1/2,.hit (2/5) false⟩
def paramC0 (s : ℝ) : ℝ := 2/5-s/5

theorem flatC0 (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatten gridC (atR (start panelC edgeC0) (finish panelC edgeC0) (paramC0 s)) =
      (40,108-4*s,s) := by
  have hp : pieceC0.ok gridC (start panelC edgeC0) (finish panelC edgeC0) := by decide +kernel
  have hd : gridC.diffQ (atQ (start panelC edgeC0) (finish panelC edgeC0) pieceC0.lo) = (2 : ℚ) := by decide +kernel
  have hk : slopeQ gridC (start panelC edgeC0) (finish panelC edgeC0) pieceC0 = (-5 : ℚ) := by decide +kernel
  have h₀ : (pieceC0.lo : ℝ) ≤ paramC0 s := by norm_num [pieceC0,paramC0] <;> linarith
  have h₁ : paramC0 s ≤ (pieceC0.hi : ℝ) := by norm_num [pieceC0,paramC0] <;> linarith
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelC edgeC0 = (⟨40,100,1,24,false⟩ : V) from rfl,
      show finish panelC edgeC0 = (⟨40,120,-1,-29,false⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix,paramC0] <;> ring
  · apply Prod.ext
    · norm_num [mix,paramC0] <;> ring
    · norm_num [pieceC0,paramC0] <;> ring

/-- The whole marked passage, with its source orientation (increasing
    polygon parameter), not just an isolated disk intersection. -/
theorem trimC0 (t : Time) :
    InSlab gridC width (linkMap panelC (sampleLink panelC edgeC0 t)) ↔
      ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ t.val = paramC0 s := by
  have he := panelC_collar edgeC0 (by decide) t
  have hb : expectedBandC edgeC0.1.val edgeC0.2.val = [(19/50,21/50)] := by decide +kernel
  rw [hb] at he
  simp only [List.mem_singleton,exists_eq_left] at he
  rw [he]
  constructor
  · rintro ⟨hl,hu⟩
    norm_num at hl hu
    refine ⟨2-5*t.val,by linarith,by linarith,?_⟩
    unfold paramC0
    ring
  · rintro ⟨s,hl,hu,hs⟩
    rw [hs]
    norm_num [paramC0]
    constructor <;> linarith

def edgeC1 : E panelC := ⟨⟨0,by decide⟩,⟨33,by decide⟩⟩
def pieceC1 : GraphDisks.Piece := ⟨0,1,.hit (1/2) true⟩
def paramC1 (s : ℝ) : ℝ := 1/2+s/2

theorem flatC1 (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatten gridC (atR (start panelC edgeC1) (finish panelC edgeC1) (paramC1 s)) =
      (55-5*s,110,s) := by
  have hp : pieceC1.ok gridC (start panelC edgeC1) (finish panelC edgeC1) := by decide +kernel
  have hd : gridC.diffQ (atQ (start panelC edgeC1) (finish panelC edgeC1) pieceC1.lo) = (-1 : ℚ) := by decide +kernel
  have hk : slopeQ gridC (start panelC edgeC1) (finish panelC edgeC1) pieceC1 = (2 : ℚ) := by decide +kernel
  have h₀ : (pieceC1.lo : ℝ) ≤ paramC1 s := by norm_num [pieceC1,paramC1] <;> linarith
  have h₁ : paramC1 s ≤ (pieceC1.hi : ℝ) := by norm_num [pieceC1,paramC1] <;> linarith
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelC edgeC1 = (⟨60,110,0,0,false⟩ : V) from rfl,
      show finish panelC edgeC1 = (⟨50,110,0,0,false⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix,paramC1] <;> ring
  · apply Prod.ext
    · norm_num [mix,paramC1] <;> ring
    · norm_num [pieceC1,paramC1] <;> ring

/-- The whole marked passage, with its source orientation (increasing
    polygon parameter), not just an isolated disk intersection. -/
theorem trimC1 (t : Time) :
    InSlab gridC width (linkMap panelC (sampleLink panelC edgeC1 t)) ↔
      ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ t.val = paramC1 s := by
  have he := panelC_collar edgeC1 (by decide) t
  have hb : expectedBandC edgeC1.1.val edgeC1.2.val = [(9/20,11/20)] := by decide +kernel
  rw [hb] at he
  simp only [List.mem_singleton,exists_eq_left] at he
  rw [he]
  constructor
  · rintro ⟨hl,hu⟩
    norm_num at hl hu
    refine ⟨2*t.val-1,by linarith,by linarith,?_⟩
    unfold paramC1
    ring
  · rintro ⟨s,hl,hu,hs⟩
    rw [hs]
    norm_num [paramC1]
    constructor <;> linarith

def edgeC2 : E panelC := ⟨⟨0,by decide⟩,⟨67,by decide⟩⟩
def pieceC2 : GraphDisks.Piece := ⟨0,1,.hit (1/3) true⟩
def paramC2 (s : ℝ) : ℝ := 1/3+s/3

theorem flatC2 (s : ℝ) (hs : -(1/10 : ℝ) ≤ s) (ht : s ≤ 1/10) :
    flatten gridC (atR (start panelC edgeC2) (finish panelC edgeC2) (paramC2 s)) =
      (220/3+10*s/3,110,s) := by
  have hp : pieceC2.ok gridC (start panelC edgeC2) (finish panelC edgeC2) := by decide +kernel
  have hd : gridC.diffQ (atQ (start panelC edgeC2) (finish panelC edgeC2) pieceC2.lo) = (-1 : ℚ) := by decide +kernel
  have hk : slopeQ gridC (start panelC edgeC2) (finish panelC edgeC2) pieceC2 = (3 : ℚ) := by decide +kernel
  have h₀ : (pieceC2.lo : ℝ) ≤ paramC2 s := by norm_num [pieceC2,paramC2] <;> linarith
  have h₁ : paramC2 s ≤ (pieceC2.hi : ℝ) := by norm_num [pieceC2,paramC2] <;> linarith
  rw [flat_piece _ _ _ _ hp _ h₀ h₁,hd,hk]
  rw [show start panelC edgeC2 = (⟨70,110,0,0,false⟩ : V) from rfl,
      show finish panelC edgeC2 = (⟨80,110,1,27,true⟩ : V) from rfl]
  apply Prod.ext
  · norm_num [mix,paramC2] <;> ring
  · apply Prod.ext
    · norm_num [mix,paramC2] <;> ring
    · norm_num [pieceC2,paramC2] <;> ring

/-- The whole marked passage, with its source orientation (increasing
    polygon parameter), not just an isolated disk intersection. -/
theorem trimC2 (t : Time) :
    InSlab gridC width (linkMap panelC (sampleLink panelC edgeC2 t)) ↔
      ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ t.val = paramC2 s := by
  have he := panelC_collar edgeC2 (by decide) t
  have hb : expectedBandC edgeC2.1.val edgeC2.2.val = [(3/10,11/30)] := by decide +kernel
  rw [hb] at he
  simp only [List.mem_singleton,exists_eq_left] at he
  rw [he]
  constructor
  · rintro ⟨hl,hu⟩
    norm_num at hl hu
    refine ⟨3*t.val-1,by linarith,by linarith,?_⟩
    unfold paramC2
    ring
  · rintro ⟨s,hl,hu,hs⟩
    rw [hs]
    norm_num [paramC2]
    constructor <;> linarith

/-! The nearby visits are taken from the actual realized polygon vertices.
    Noncrossing vertices between these pairs carry zero visits. -/
def visitAt (L : Link) (c : Component L) (i : PolygonCycle.Edge (L.get c).n) : Int :=
  ((L.get c).at i).visit

theorem C_marked_pairs :
    [(visitAt panelC ⟨0,by decide⟩ ⟨58,by decide⟩,visitAt panelC ⟨0,by decide⟩ ⟨59,by decide⟩),
     (visitAt panelC ⟨0,by decide⟩ ⟨32,by decide⟩,visitAt panelC ⟨0,by decide⟩ ⟨35,by decide⟩),
     (visitAt panelC ⟨0,by decide⟩ ⟨66,by decide⟩,visitAt panelC ⟨0,by decide⟩ ⟨68,by decide⟩)] =
      KnotMoves.Figure2.Blowdown.blackPairs := by decide +kernel

theorem C_intervening_vertices :
    [visitAt panelC ⟨0,by decide⟩ ⟨33,by decide⟩,visitAt panelC ⟨0,by decide⟩ ⟨34,by decide⟩,
      visitAt panelC ⟨0,by decide⟩ ⟨67,by decide⟩] = [0,0,0] := by decide +kernel

theorem A_marked_pairs :
    [(visitAt panelA ⟨0,by decide⟩ ⟨44,by decide⟩,visitAt panelA ⟨0,by decide⟩ ⟨45,by decide⟩),
     (visitAt panelA ⟨1,by decide⟩ ⟨68,by decide⟩,visitAt panelA ⟨1,by decide⟩ ⟨71,by decide⟩)] =
      [(-50,51),(52,-53)] := by decide +kernel

theorem A_intervening_vertices :
    [visitAt panelA ⟨1,by decide⟩ ⟨68,by decide⟩,visitAt panelA ⟨1,by decide⟩ ⟨69,by decide⟩,
     visitAt panelA ⟨1,by decide⟩ ⟨70,by decide⟩] = [0,0,0] := by decide +kernel

#print axioms flatA0
#print axioms trimA0
#print axioms flatA1
#print axioms trimA1
#print axioms flatC0
#print axioms trimC0
#print axioms flatC1
#print axioms trimC1
#print axioms flatC2
#print axioms trimC2
#print axioms C_marked_pairs
#print axioms C_intervening_vertices
#print axioms A_marked_pairs
#print axioms A_intervening_vertices
end KnotGeometry.SourcePassages
