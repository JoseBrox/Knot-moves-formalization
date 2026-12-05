import NamedDiagrams

/-!
Generic framed word operations for the two local surgery templates.
The constructors record diagrammatic surgery witnesses, not a theorem
that surgery manifolds are diffeomorphic.
-/
namespace KnotMoves.Named

def render (cs : List Chunk) : GWord := cs.flatMap Chunk.render

def pairValue [DecidableEq α] (x y : Visit α) : Int :=
  if x.name = y.name ∧ x.over ≠ y.over then
    if x.positive then 1 else -1
  else 0

def row [DecidableEq α] (x : Visit α) : List (Visit α) → Int
  | [] => 0
  | y::ys => pairValue x y + row x ys

/-- Twice the signed mixed crossing count, for valid diagrams.
    The image-handedness convention is used; zero and squares are
    unchanged by reversing the convention. -/
def mixed [DecidableEq α] : List (Visit α) → List (Visit α) → Int
  | [],_ => 0
  | x::xs,v => row x v + mixed xs v

@[simp] theorem row_append [DecidableEq α] (x : Visit α) (u v : List (Visit α)) :
    row x (u++v) = row x u + row x v := by
  induction u with
  | nil => simp [row]
  | cons y ys ih => simp [row,ih,Int.add_assoc]

@[simp] theorem mixed_append_left [DecidableEq α] (u v w : List (Visit α)) :
    mixed (u++v) w = mixed u w + mixed v w := by
  induction u with
  | nil => simp [mixed]
  | cons x xs ih => simp [mixed,ih,Int.add_assoc]

@[simp] theorem mixed_append_right [DecidableEq α] (u v w : List (Visit α)) :
    mixed u (v++w) = mixed u v + mixed u w := by
  induction u with
  | nil => simp [mixed]
  | cons x xs ih =>
    simp only [mixed,row_append,ih]
    omega

@[simp] theorem row_reverse [DecidableEq α] (x : Visit α) (u : List (Visit α)) :
    row x u.reverse = row x u := by
  induction u with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.reverse_cons,row_append,ih,row]
    omega

@[simp] theorem mixed_reverse_left [DecidableEq α] (u v : List (Visit α)) :
    mixed u.reverse v = mixed u v := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,mixed_append_left,ih,mixed]
    omega

@[simp] theorem mixed_reverse_right [DecidableEq α] (u v : List (Visit α)) :
    mixed u v.reverse = mixed u v := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [mixed,ih]

theorem row_zero [DecidableEq α] (x : Visit α) (v : List (Visit α))
    (h : ∀ y ∈ v, x.name ≠ y.name) : row x v = 0 := by
  induction v with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    have hs : ∀ z ∈ ys, x.name ≠ z.name := fun z hz => h z (by simp [hz])
    simp [row,pairValue,hy,ih hs]

theorem mixed_zero [DecidableEq α] (u v : List (Visit α))
    (h : ∀ x ∈ u, ∀ y ∈ v, x.name ≠ y.name) : mixed u v = 0 := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx := row_zero x v (h x (by simp))
    have hs : ∀ z ∈ xs, ∀ y ∈ v, z.name ≠ y.name :=
      fun z hz => h z (by simp [hz])
    simp [mixed,hx,ih hs]

def mapVisit (f : α → β) (x : Visit α) : Visit β := ⟨f x.name,x.over,x.positive⟩

theorem pair_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) (x y : Visit α) :
    pairValue (mapVisit f x) (mapVisit f y) = pairValue x y := by
  have he : f x.name = f y.name ↔ x.name = y.name :=
    ⟨fun h => hf h,fun h => congrArg f h⟩
  simp [pairValue,mapVisit,he]

theorem row_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) (x : Visit α) (v : List (Visit α)) :
    row (mapVisit f x) (v.map (mapVisit f)) = row x v := by
  induction v with
  | nil => rfl
  | cons y ys ih => simp [row,pair_map f hf,ih]

theorem mixed_map [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) (u v : List (Visit α)) :
    mixed (u.map (mapVisit f)) (v.map (mapVisit f)) = mixed u v := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [mixed,row_map f hf,ih]

theorem tag_map (f : Nat → α) (p : List Nat) (w : Word) :
    tag f p w = (tag id p w).map (mapVisit f) := by
  simp [tag,mapVisit,List.map_map,Function.comp_def]

theorem fixed_support (p : List Nat) (w : Word) (v : Visit Name)
    (h : v ∈ fixed p w) : ∃ n, v.name = Name.fixed n := by
  unfold fixed tag at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

theorem block_support (g : PureBraid) (k i : Nat) (v : Visit Name)
    (h : v ∈ blockWord g k i) : ∃ n, v.name = Name.block k n := by
  unfold blockWord tag at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

theorem bundle_support (g : PureBraid) (ks : List Nat) (i : Nat) (v : Visit Name)
    (h : v ∈ bundle g ks i) : ∃ k ∈ ks, ∃ n, v.name = Name.block k n := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    simp only [bundle_cons,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨n,hn⟩ := block_support g k i v h
      exact ⟨k,by simp,n,hn⟩
    · obtain ⟨k',hk',n,hn⟩ := ih h
      exact ⟨k',by simp [hk'],n,hn⟩

@[simp] theorem mixed_fixed_bundle (p : List Nat) (w : Word)
    (g : PureBraid) (ks : List Nat) (i : Nat) :
    mixed (fixed p w) (bundle g ks i) = 0 := by
  apply mixed_zero
  intro x hx y hy
  obtain ⟨a,ha⟩ := fixed_support p w x hx
  obtain ⟨k,_,b,hb⟩ := bundle_support g ks i y hy
  rw [ha,hb]
  intro h
  cases h

@[simp] theorem mixed_bundle_fixed (p : List Nat) (w : Word)
    (g : PureBraid) (ks : List Nat) (i : Nat) :
    mixed (bundle g ks i) (fixed p w) = 0 := by
  apply mixed_zero
  intro x hx y hy
  obtain ⟨k,_,a,ha⟩ := bundle_support g ks i x hx
  obtain ⟨b,hb⟩ := fixed_support p w y hy
  rw [ha,hb]
  intro h
  cases h

theorem mixed_block_bundle (g : PureBraid) (k i j : Nat) (ks : List Nat)
    (hk : k ∉ ks) : mixed (blockWord g k i) (bundle g ks j) = 0 := by
  apply mixed_zero
  intro x hx y hy
  obtain ⟨a,ha⟩ := block_support g k i x hx
  obtain ⟨l,hl,b,hb⟩ := bundle_support g ks j y hy
  rw [ha,hb]
  intro h
  exact hk ((Name.block.inj h).1.symm ▸ hl)

theorem mixed_bundle_block (g : PureBraid) (k i j : Nat) (ks : List Nat)
    (hk : k ∉ ks) : mixed (bundle g ks i) (blockWord g k j) = 0 := by
  apply mixed_zero
  intro x hx y hy
  obtain ⟨l,hl,a,ha⟩ := bundle_support g ks i x hx
  obtain ⟨b,hb⟩ := block_support g k j y hy
  rw [ha,hb]
  intro h
  exact hk ((Name.block.inj h).1 ▸ hl)

structure Bridge where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  upper : List Chunk
  lower : List Chunk
  rest : List (List Chunk)
  frames : List Int

def Bridge.labels (h : Bridge) : List Nat := [h.a,h.b,h.c,h.d]
def Bridge.staticOK (h : Bridge) : Bool :=
  distinct h.labels && h.labels.all (fun n => n != 0) &&
  h.rest.length == h.frames.length &&
  !((h.upper ++ h.lower ++ h.rest.flatten).flatMap Chunk.fixedLabels).any
    (fun n => h.labels.contains n)

def Bridge.source (h : Bridge) : Diagram :=
  let p := [h.a,h.d]
  ⟨[render h.upper ++ fixed p [-Int.ofNat h.a,Int.ofNat h.d],
    render h.lower ++ fixed p [Int.ofNat h.c,-Int.ofNat h.b],
    fixed p [Int.ofNat h.a,Int.ofNat h.b,-Int.ofNat h.c,-Int.ofNat h.d]] ++
    h.rest.map render,[0,0,0]++h.frames⟩

def Bridge.target (h : Bridge) : Diagram :=
  ⟨[render h.upper ++ render h.lower] ++ h.rest.map render,0::h.frames⟩

/-! General finite model of a clockwise disk with under-to-over
    polygonal paths and a common four-quarter-turn twist. -/
structure DiskModel where
  red : Word
  pairs : List (Int × Int)
  positive : List Nat
  polygon : List DiskProjection.XY
  endpoints : List (DiskProjection.XY × DiskProjection.XY × DiskProjection.XY)
  scales : List Int
  base : Nat

def DiskModel.source (d : DiskModel) : Relative.Diagram :=
  ⟨d.pairs.map (fun (a,b) => [a,b]),[d.red],d.positive⟩

def quarter (p : DiskProjection.XY) : Nat → DiskProjection.XY
  | 0 => p
  | n+1 => let q := quarter p n; (-q.2,q.1)

def DiskModel.paths (d : DiskModel) (twisted : Bool) : List (List DiskProjection.Point) :=
  d.endpoints.map fun (a,b,p) =>
    [⟨a,0⟩] ++
    (if twisted then (List.range 5).map (fun i =>
      ⟨DiskProjection.scale (d.scales.getD i 0) (quarter p i),Int.ofNat (i+1)⟩)
    else [⟨DiskProjection.scale (d.scales.getD 0 0) p,1⟩,
          ⟨DiskProjection.scale (d.scales.getD 4 0) p,5⟩]) ++ [⟨b,6⟩]

def DiskModel.enters (d : DiskModel) (x : Int) : Bool :=
  decide (x < 0) == d.positive.contains x.natAbs

def DiskModel.endpointsOK (d : DiskModel) : Bool :=
  d.polygon.length == d.red.length && distinct d.polygon &&
  decide (3 ≤ d.polygon.length) &&
  (d.polygon.zip (d.polygon.drop 1 ++ d.polygon.take 1)).all (fun (a,b) =>
    d.polygon.all fun x => x == a || x == b ||
      decide (DiskProjection.det (DiskProjection.sub b a) (DiskProjection.sub x a) > 0)) &&
  d.pairs.length == d.endpoints.length &&
  (d.pairs.zip d.endpoints).all fun ((a,b),(x,y,_)) =>
    let u := if a < 0 then a else b
    let o := if a < 0 then b else a
    x == d.polygon.getD (position (-u) d.red) (0,0) &&
    y == d.polygon.getD (position (-o) d.red) (0,0)

def DiskModel.check (d : DiskModel) (out : Relative.Diagram) : Bool :=
  Relative.valid d.source &&
  FramedLinks.noSelfCrossings d.red &&
  d.pairs.all (fun (a,b) =>
    (decide (a > 0) != decide (b > 0)) &&
    d.red.contains (-a) && d.red.contains (-b) && d.enters a && !d.enters b) &&
  d.red.length == 2*d.pairs.length &&
  d.endpointsOK && d.scales.length == 5 && d.scales.all (fun s => decide (s>0)) &&
  d.base != 0 &&
  DiskProjection.interiorVertices d.polygon (d.paths false) &&
  DiskProjection.interiorVertices d.polygon (d.paths true) &&
  DiskProjection.embedded (d.paths false) && DiskProjection.embedded (d.paths true) &&
  DiskProjection.project d.base (d.paths false) ==
    some ⟨List.replicate d.pairs.length [],[],[]⟩ &&
  DiskProjection.project d.base (d.paths true) == some out &&
  out.arcs.length == d.pairs.length && out.cycles == []

def DiskModel.orient (d : DiskModel) (out : Relative.Diagram) : Relative.Diagram :=
  let tagged := out.arcs.zip (d.pairs.map fun (a,_) => decide (a > 0))
  let rev := tagged.flatMap (fun (w,b) => if b then w else [])
  let p := (Tangles.labels out.arcs.flatten).filter (fun n =>
    out.positive.contains n != ((rev.filter (fun x => x.natAbs == n)).length % 2 == 1))
  ⟨tagged.map (fun (w,b) => if b then w.reverse else w),[],p⟩

def DiskModel.after (d : DiskModel) (ctx : Context) : Context :=
  {ctx with
    f := FramedLinks.blowDownFraming ctx.f (FramedLinks.linking d.positive d.source.arcs.flatten d.red)
    fs := []}

/-- The syntactic surgery chain: each surgery has a finite local
    template or an explicit calculated disk twist. The actual
    topological soundness of these rules is not defined by this relation. -/
inductive Surgery : Diagram → Diagram → Prop where
  | refl (d : Diagram) : Surgery d d
  | trans {d e f : Diagram} : Surgery d e → Surgery e f → Surgery d f
  | iso {d e : Diagram} : Iso d e → Surgery d e
  | bridge (b : Bridge) (h : b.staticOK = true)
      (hz : mixed (render b.upper) (render b.lower) = 0) :
      Surgery b.source b.target
  | disk (d : DiskModel) (out : Relative.Diagram) (ctx : Context)
      (h : d.check out = true) (hf : ctx.fs = [1])
      (hs : ctx.safe (fromFixed d.source) 0)
      (ht : (d.after ctx).safe (fromFixed (d.orient out)) 0) :
      Surgery (plug ctx 0 (fromFixed d.source))
        (plug (d.after ctx) 0 (fromFixed (d.orient out)))

end KnotMoves.Named
