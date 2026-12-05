import KnotGeometry.PolygonCycle
import Mathlib.Tactic

/-!
A finite, exact realization checker for rectilinear projected polygonal
links. All projected crossings are subdivided on BOTH strands. Hence
two different projected edge interiors may not meet; any projected
collision is at vertices. Lifting the two crossing visits to unequal
heights then gives an actual embedded disjoint union of circles in R³.

The checker uses integer coordinates only. The soundness proof concerns
all real parameters on every edge, not just integer sample points.
-/
noncomputable section

open Set
open KnotGeometry.PolygonCycle

namespace KnotGeometry.PolygonRealization

structure V where
  x : Int
  y : Int
  z : Int
  visit : Int
  positive : Bool
  deriving DecidableEq, BEq, Repr

structure Polygon where
  first : V
  rest : List V
  deriving Repr

def Polygon.vertices (p : Polygon) : List V := p.first :: p.rest
def Polygon.n (p : Polygon) : Nat := p.rest.length
def Polygon.at (p : Polygon) (i : Edge p.n) : V :=
  p.vertices.get ⟨i.val,by simpa [Polygon.vertices,Polygon.n] using i.isLt⟩

abbrev Link := List Polygon
abbrev Component (L : Link) := Fin L.length
abbrev E (L : Link) := Σ i : Component L, Edge (L.get i).n
abbrev Parameter (L : Link) := Σ i : Component L, Domain (L.get i).n

def start (L : Link) (e : E L) : V := (L.get e.1).at e.2
def nextE {L : Link} (e : E L) : E L := ⟨e.1,next e.2⟩
def finish (L : Link) (e : E L) : V := start L (nextE e)

abbrev R3 := ℝ × ℝ × ℝ
abbrev R2 := ℝ × ℝ

def point (v : V) : R3 := (v.x,v.y,v.z)
def projection (p : R3) : R2 := (p.1,p.2.1)
def lerp (a b t : ℝ) : ℝ := (1-t)*a+t*b

def segment (a b : V) (t : Time) : R3 :=
  (lerp a.x b.x t.val,lerp a.y b.y t.val,lerp a.z b.z t.val)

@[simp] theorem segment_zero (a b : V) : segment a b zeroTime = point a := by
  simp [segment,lerp,point,zeroTime]

@[simp] theorem segment_one (a b : V) : segment a b oneTime = point b := by
  simp [segment,lerp,point,oneTime]

theorem continuous_segment (a b : V) : Continuous (segment a b) := by
  unfold segment lerp
  fun_prop

def polygonMap (p : Polygon) : Domain p.n → R3 :=
  Quot.lift (fun s : Sample p.n => segment (p.at s.1) (p.at (next s.1)) s.2)
    (by intro a b h; cases h; simp)

theorem continuous_polygonMap (p : Polygon) : Continuous (polygonMap p) := by
  apply continuous_quot_lift
  have ha : Continuous (fun s : Sample p.n => point (p.at s.1)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge p.n => point (p.at i))).comp continuous_fst
  have hb : Continuous (fun s : Sample p.n => point (p.at (next s.1))) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge p.n => point (p.at (next i)))).comp continuous_fst
  have ht : Continuous (fun s : Sample p.n => s.2.val) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun s : Sample p.n =>
    segment (p.at s.1) (p.at (next s.1)) s.2)
  unfold segment lerp
  change Continuous (fun s : Sample p.n =>
    ((1-s.2.val)*(point (p.at s.1)).1+s.2.val*(point (p.at (next s.1))).1,
     (1-s.2.val)*(point (p.at s.1)).2.1+s.2.val*(point (p.at (next s.1))).2.1,
     (1-s.2.val)*(point (p.at s.1)).2.2+s.2.val*(point (p.at (next s.1))).2.2))
  exact (((continuous_const.sub ht).mul ha.fst).add (ht.mul hb.fst)).prodMk
    ((((continuous_const.sub ht).mul ha.snd.fst).add (ht.mul hb.snd.fst)).prodMk
      (((continuous_const.sub ht).mul ha.snd.snd).add (ht.mul hb.snd.snd)))

def linkMap (L : Link) (q : Parameter L) : R3 :=
  polygonMap (L.get q.1) q.2

theorem continuous_linkMap (L : Link) : Continuous (linkMap L) :=
  continuous_sigma (fun i => continuous_polygonMap (L.get i))

def sampleLink (L : Link) (e : E L) (t : Time) : Parameter L := ⟨e.1,sample e.2 t⟩
def vertexLink (L : Link) (e : E L) : Parameter L := sampleLink L e zeroTime

theorem sample_value (L : Link) (e : E L) (t : Time) :
    linkMap L (sampleLink L e t) = segment (start L e) (finish L e) t := rfl

@[simp] theorem vertex_value (L : Link) (e : E L) :
    linkMap L (vertexLink L e) = point (start L e) := by
  rw [vertexLink,sample_value,segment_zero]

theorem vertexLink_injective (L : Link) : Function.Injective (vertexLink L) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hij := congrArg Sigma.fst h
  change i = j at hij
  subst j
  have he : vertex e = vertex f := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hf := vertex_injective (L.get i).n he
  subst f
  rfl

theorem halfOpenLink (L : Link) (q : Parameter L) :
    ∃ (e : E L) (t : Time), t.val < 1 ∧ q = sampleLink L e t := by
  rcases q with ⟨i,q⟩
  obtain ⟨j,t,ht,rfl⟩ := halfOpen q
  exact ⟨⟨i,j⟩,t,ht,rfl⟩

/-! Integer certificates and their real geometric meanings. -/

def disjointIntervals (a b c d : Int) : Prop :=
  max a b < min c d ∨ max c d < min a b
instance (a b c d : Int) : Decidable (disjointIntervals a b c d) :=
  by unfold disjointIntervals; infer_instance

/-- The two coordinate ranges touch in a single value at an endpoint
    of the first edge, and that edge varies in this coordinate. -/
def endpointInterval (a b c d : Int) : Prop :=
  a ≠ b ∧
  max (min a b) (min c d) = min (max a b) (max c d) ∧
  (max (min a b) (min c d) = a ∨ max (min a b) (min c d) = b)
instance (a b c d : Int) : Decidable (endpointInterval a b c d) :=
  by unfold endpointInterval; infer_instance

def nondegenerate (a b : V) : Prop := a.x ≠ b.x ∨ a.y ≠ b.y
instance (a b : V) : Decidable (nondegenerate a b) := by
  unfold nondegenerate
  infer_instance

def edgeEndpoint (a b c d : V) : Prop :=
  endpointInterval a.x b.x c.x d.x ∨ endpointInterval a.y b.y c.y d.y
instance (a b c d : V) : Decidable (edgeEndpoint a b c d) := by
  unfold edgeEndpoint
  infer_instance

def edgePair (a b c d : V) : Prop :=
  disjointIntervals a.x b.x c.x d.x ∨ disjointIntervals a.y b.y c.y d.y ∨
    (edgeEndpoint a b c d ∧ edgeEndpoint c d a b)
instance (a b c d : V) : Decidable (edgePair a b c d) :=
  by unfold edgePair; infer_instance

def det (a b c d : V) : Int :=
  (b.x-a.x)*(d.y-c.y)-(b.y-a.y)*(d.x-c.x)

def dot (a b c d : V) : Int :=
  (b.x-a.x)*(d.x-c.x)+(b.y-a.y)*(d.y-c.y)

def sameXY (a b : V) : Prop := a.x = b.x ∧ a.y = b.y
instance (a b : V) : Decidable (sameXY a b) :=
  by unfold sameXY; infer_instance

def orientedDet (a b c d : V) : Int :=
  if a.visit > 0 then det a b c d else -det a b c d

/-- At every projected vertex coincidence there are exactly two
    opposite visits, different heights, and a transverse crossing
    of the stated handedness. Conversely the labels determine the
    projected coincidence. No repeated nonzero signed label is allowed. -/
def vertexPair (a b c d : V) : Prop :=
  (a.x ≠ c.x ∨ a.y ≠ c.y ∨ a.z ≠ c.z) ∧
  (a.visit ≠ 0 → a.visit ≠ c.visit) ∧
  (sameXY a c ↔ a.visit ≠ 0 ∧ c.visit = -a.visit) ∧
  (sameXY a c →
    a.z ≠ c.z ∧ (a.visit > 0 ↔ a.z > c.z) ∧
    det a b c d ≠ 0 ∧ a.positive = c.positive ∧
    (a.positive = true ↔ orientedDet a b c d > 0))
instance (a b c d : V) : Decidable (vertexPair a b c d) :=
  by unfold vertexPair; infer_instance

def singleEdge (a b c : V) : Prop :=
  nondegenerate a b ∧ (a.x=b.x ∨ a.y=b.y) ∧
  (b.visit ≠ 0 → det a b b c = 0 ∧ dot a b b c > 0)
instance (a b c : V) : Decidable (singleEdge a b c) :=
  by unfold singleEdge; infer_instance

def edgeList (L : Link) : List (E L) :=
  (List.finRange L.length).flatMap fun i =>
    (List.finRange ((L.get i).n+1)).map fun j => ⟨i,j⟩

theorem edgeList_complete (L : Link) (e : E L) : e ∈ edgeList L := by
  rcases e with ⟨i,j⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  exact List.mem_map.mpr ⟨j,by simp,rfl⟩

structure Record (L : Link) where
  e : E L
  a : V
  b : V
  c : V

def records (L : Link) : List (Record L) :=
  (edgeList L).map fun e => ⟨e,start L e,finish L e,finish L (nextE e)⟩

def recAt (L : Link) (e : E L) : Record L :=
  ⟨e,start L e,finish L e,finish L (nextE e)⟩

theorem recAt_mem (L : Link) (e : E L) : recAt L e ∈ records L :=
  List.mem_map.mpr ⟨e,edgeList_complete L e,rfl⟩

def check (L : Link) : Bool :=
  let rs := records L
  rs.all fun r =>
    (decide (singleEdge r.a r.b r.c) &&
    (r.a.visit == 0 || rs.any (fun s => s.a.visit == -r.a.visit))) &&
    rs.all (fun s =>
      if r.e = s.e then true
      else decide (edgePair r.a r.b s.a s.b ∧ vertexPair r.a r.b s.a s.b))

/-- The exact checker supplies separate local geometric hypotheses,
    including an opposite visit for every nonzero visit. -/
structure Good (L : Link) : Prop where
  single : ∀ e : E L, singleEdge (start L e) (finish L e) (finish L (nextE e))
  pair : ∀ e f : E L, e ≠ f →
    edgePair (start L e) (finish L e) (start L f) (finish L f) ∧
    vertexPair (start L e) (finish L e) (start L f) (finish L f)
  partner : ∀ e : E L, (start L e).visit ≠ 0 →
    ∃ f : E L, (start L f).visit = -(start L e).visit

theorem check_good (L : Link) (h : check L = true) : Good L := by
  unfold check at h
  have row (e : E L) := List.all_eq_true.mp h (recAt L e) (recAt_mem L e)
  constructor
  · intro e
    have he := row e
    simp only [Bool.and_eq_true] at he
    exact of_decide_eq_true he.1.1
  · intro e f hef
    have he := row e
    simp only [Bool.and_eq_true] at he
    have hf := List.all_eq_true.mp he.2 (recAt L f) (recAt_mem L f)
    simpa [recAt,hef] using hf
  · intro e he
    have hr := row e
    simp only [Bool.and_eq_true] at hr
    have ha := hr.1.2
    have hb : ((start L e).visit == 0) = false := by simp [he]
    simp only [recAt,hb,Bool.false_or] at ha
    obtain ⟨s,hs,hv⟩ := List.any_eq_true.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hs
    exact ⟨f,by simpa using hv⟩

/-! Real segment collision lemmas. -/

theorem lerp_bounds (a b : ℝ) (t : Time) :
    min a b ≤ lerp a b t.val ∧ lerp a b t.val ≤ max a b := by
  have ht := t.property
  unfold lerp
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right a b) ht.1
    nlinarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right a b) ht.1
    nlinarith

theorem lerp_injective {a b : ℝ} (h : a ≠ b) :
    Function.Injective (fun t : Time => lerp a b t.val) := by
  intro t u he
  apply Subtype.ext
  change lerp a b t.val = lerp a b u.val at he
  have hz : (t.val-u.val)*(b-a) = 0 := by
    unfold lerp at he
    linear_combination he
  rcases mul_eq_zero.mp hz with ht | ht
  · exact sub_eq_zero.mp ht
  · exact False.elim (h (sub_eq_zero.mp ht).symm)

theorem interval_bounds (a b : Int) (t : Time) :
    ((min a b : Int) : ℝ) ≤ lerp a b t.val ∧
    lerp a b t.val ≤ ((max a b : Int) : ℝ) := by
  rw [Int.cast_min,Int.cast_max]
  exact lerp_bounds (a : ℝ) (b : ℝ) t

theorem disjoint_no_hit {a b c d : Int} (h : disjointIntervals a b c d)
    (t u : Time) : lerp a b t.val ≠ lerp c d u.val := by
  intro he
  have ht := interval_bounds a b t
  have hu := interval_bounds c d u
  rcases h with h | h
  · have hc : ((max a b : Int) : ℝ) < ((min c d : Int) : ℝ) := by exact_mod_cast h
    linarith
  · have hc : ((max c d : Int) : ℝ) < ((min a b : Int) : ℝ) := by exact_mod_cast h
    linarith

theorem endpoint_hit {a b c d : Int} (h : endpointInterval a b c d)
    (t u : Time) (he : lerp a b t.val = lerp c d u.val) :
    t = zeroTime ∨ t = oneTime := by
  have ht := interval_bounds a b t
  have hu := interval_bounds c d u
  let v : ℝ := ↑(max (min a b) (min c d))
  have hl : v ≤ lerp a b t.val := by
    dsimp [v]
    rw [Int.cast_max]
    exact max_le ht.1 (he.symm ▸ hu.1)
  have hh : lerp a b t.val ≤ v := by
    dsimp [v]
    rw [h.2.1,Int.cast_min]
    exact le_min ht.2 (he.symm ▸ hu.2)
  have hv := le_antisymm hh hl
  have hab : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast h.1
  rcases h.2.2 with ha | hb
  · left
    apply lerp_injective hab
    dsimp [v] at hv
    rw [ha] at hv
    simpa [lerp,zeroTime] using hv
  · right
    apply lerp_injective hab
    dsimp [v] at hv
    rw [hb] at hv
    simpa [lerp,oneTime] using hv

theorem edge_endpoint_hit {a b c d : V} (h : edgeEndpoint a b c d)
    (t u : Time) (he : projection (segment a b t) = projection (segment c d u)) :
    t = zeroTime ∨ t = oneTime := by
  rcases h with h | h
  · exact endpoint_hit h t u (congrArg Prod.fst he)
  · exact endpoint_hit h t u (congrArg Prod.snd he)

theorem pair_hit {a b c d : V} (h : edgePair a b c d) (t u : Time)
    (he : projection (segment a b t) = projection (segment c d u)) :
    (t = zeroTime ∨ t = oneTime) ∧ (u = zeroTime ∨ u = oneTime) := by
  rcases h with h | h | h
  · exact False.elim (disjoint_no_hit h t u (congrArg Prod.fst he))
  · exact False.elim (disjoint_no_hit h t u (congrArg Prod.snd he))
  · exact ⟨edge_endpoint_hit h.1 t u he,edge_endpoint_hit h.2 u t he.symm⟩

theorem segment_projection_injective {a b : V} (h : nondegenerate a b) :
    Function.Injective (fun t => projection (segment a b t)) := by
  intro t u he
  rcases h with hx | hy
  · exact lerp_injective (by exact_mod_cast hx) (congrArg Prod.fst he)
  · exact lerp_injective (by exact_mod_cast hy) (congrArg Prod.snd he)

theorem vertex_spatial_injective (L : Link) (h : Good L) :
    Function.Injective (fun e : E L => point (start L e)) := by
  intro e f he
  by_contra hn
  have hp := (h.pair e f hn).2.1
  rcases hp with hx | hy | hz
  · have h' : ((start L e).x : ℝ) = ((start L f).x : ℝ) := congrArg Prod.fst he
    exact hx (by exact_mod_cast h')
  · have h' : ((start L e).y : ℝ) = ((start L f).y : ℝ) := congrArg (fun p : R3 => p.2.1) he
    exact hy (by exact_mod_cast h')
  · have h' : ((start L e).z : ℝ) = ((start L f).z : ℝ) := congrArg (fun p : R3 => p.2.2) he
    exact hz (by exact_mod_cast h')

/-- Every distinct projected coincidence of actual curve points is at
    two distinct marked vertices. This is a geometric theorem about
    all real parameters, including every interior of every edge. -/
theorem projection_collision (L : Link) (h : Good L) {x y : Parameter L}
    (hne : x ≠ y) (he : projection (linkMap L x) = projection (linkMap L y)) :
    ∃ e f : E L, e ≠ f ∧ x = vertexLink L e ∧ y = vertexLink L f ∧
      sameXY (start L e) (start L f) := by
  obtain ⟨e,t,ht,rfl⟩ := halfOpenLink L x
  obtain ⟨f,u,hu,rfl⟩ := halfOpenLink L y
  rw [sample_value,sample_value] at he
  have hef : e ≠ f := by
    intro eq
    subst f
    have et := segment_projection_injective (h.single e).1 he
    subst u
    exact hne rfl
  obtain ⟨ha,hb⟩ := pair_hit (h.pair e f hef).1 t u he
  have ht' : t = zeroTime := ha.resolve_right (fun eq => by
    subst t
    exact (lt_irrefl (1 : ℝ)) ht)
  have hu' : u = zeroTime := hb.resolve_right (fun eq => by
    subst u
    exact (lt_irrefl (1 : ℝ)) hu)
  subst t
  subst u
  rw [segment_zero,segment_zero] at he
  have hx : ((start L e).x : ℝ) = ((start L f).x : ℝ) := congrArg Prod.fst he
  have hy : ((start L e).y : ℝ) = ((start L f).y : ℝ) := congrArg Prod.snd he
  exact ⟨e,f,hef,rfl,rfl,⟨by exact_mod_cast hx,by exact_mod_cast hy⟩⟩

/-- The exact integer certificate proves the actual spatial map is injective. -/
theorem linkMap_injective (L : Link) (h : Good L) :
    Function.Injective (linkMap L) := by
  intro x y he
  by_contra hn
  obtain ⟨e,f,hef,ex,ey,_⟩ := projection_collision L h hn (congrArg projection he)
  rw [ex,ey,vertex_value,vertex_value] at he
  exact hef (vertex_spatial_injective L h he)

/-- Disjoint union of actual ordinary circles, independent of the
    polygon coordinates. -/
def parameterCircles (L : Link) : Parameter L ≃ₜ (Σ _ : Component L, Circle) where
  toFun := fun q => ⟨q.1,domainHomeo (L.get q.1).n q.2⟩
  invFun := fun q => ⟨q.1,(domainHomeo (L.get q.1).n).symm q.2⟩
  left_inv := by rintro ⟨i,q⟩; simp
  right_inv := by rintro ⟨i,q⟩; simp
  continuous_toFun := continuous_sigma (fun i =>
    continuous_sigmaMk.comp (domainHomeo (L.get i).n).continuous)
  continuous_invFun := continuous_sigma (fun i =>
    continuous_sigmaMk.comp (domainHomeo (L.get i).n).symm.continuous)

/-- An actual embedding of the disjoint union of circles as a compact
    subspace of R³. The output is not a diagram-equivalence class. -/
def linkHomeo (L : Link) (h : Good L) :
    (Σ _ : Component L, Circle) ≃ₜ ↥(Set.range (linkMap L)) := by
  let f : Parameter L → ↥(Set.range (linkMap L)) :=
    fun x => ⟨linkMap L x,⟨x,rfl⟩⟩
  have hf : Continuous f := (continuous_linkMap L).subtype_mk _
  have hi : Function.Injective f := fun _ _ he => linkMap_injective L h (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  exact (parameterCircles L).symm.trans
    ((Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap)

/-- All and only the paired nonzero labels give actual distinct
    projected coincidences. The height order and transverse handedness
    at those coincidences are the checked geometric signs. -/
theorem signed_crossings (L : Link) (h : Good L) (x y : Parameter L) :
    (x ≠ y ∧ projection (linkMap L x) = projection (linkMap L y)) ↔
    ∃ e f : E L, e ≠ f ∧ x = vertexLink L e ∧ y = vertexLink L f ∧
      (start L e).visit ≠ 0 ∧ (start L f).visit = -(start L e).visit := by
  constructor
  · rintro ⟨hne,he⟩
    obtain ⟨e,f,hef,ex,ey,hxy⟩ := projection_collision L h hne he
    exact ⟨e,f,hef,ex,ey,((h.pair e f hef).2.2.2.1.mp hxy)⟩
  · rintro ⟨e,f,hef,rfl,rfl,ha,hb⟩
    refine ⟨fun he => hef (vertexLink_injective L he),?_⟩
    have hxy := (h.pair e f hef).2.2.2.1.mpr ⟨ha,hb⟩
    rw [vertex_value,vertex_value]
    change (((start L e).x : ℝ),((start L e).y : ℝ)) =
      (((start L f).x : ℝ),((start L f).y : ℝ))
    exact Prod.ext (by exact_mod_cast hxy.1) (by exact_mod_cast hxy.2)

/-! The integer determinants in the checker are the actual determinants
of the outgoing planar tangent vectors. At each crossing the incoming
and outgoing projected directions are positively collinear. -/
def tangent (a b : V) : R2 := ((b.x : ℝ)-a.x,(b.y : ℝ)-a.y)
def realDet (u v : R2) : ℝ := u.1*v.2-u.2*v.1
def realDot (u v : R2) : ℝ := u.1*v.1+u.2*v.2

theorem cast_det (a b c d : V) :
    (det a b c d : ℝ) = realDet (tangent a b) (tangent c d) := by
  simp [det,realDet,tangent]

theorem cast_dot (a b c d : V) :
    (dot a b c d : ℝ) = realDot (tangent a b) (tangent c d) := by
  simp [dot,realDot,tangent]

theorem crossing_straight (L : Link) (h : Good L) (e : E L)
    (hv : (finish L e).visit ≠ 0) :
    realDet (tangent (start L e) (finish L e))
      (tangent (finish L e) (finish L (nextE e))) = 0 ∧
    0 < realDot (tangent (start L e) (finish L e))
      (tangent (finish L e) (finish L (nextE e))) := by
  have hp := (h.single e).2.2 hv
  rw [← cast_det,← cast_dot]
  exact ⟨by exact_mod_cast hp.1,by exact_mod_cast hp.2⟩

theorem crossing_height_sign (L : Link) (h : Good L) (e f : E L) (hne : e ≠ f)
    (hv : sameXY (start L e) (start L f)) :
    let a := start L e
    let b := finish L e
    let c := start L f
    let d := finish L f
    (a.visit > 0 ↔ (a.z : ℝ) > c.z) ∧
    realDet (tangent a b) (tangent c d) ≠ 0 ∧
    (a.positive = true ↔
      0 < (if a.visit > 0 then realDet (tangent a b) (tangent c d)
           else -realDet (tangent a b) (tangent c d))) := by
  dsimp
  have hp := (h.pair e f hne).2.2.2.2 hv
  refine ⟨?_,?_,?_⟩
  · rw [hp.2.1]
    exact Int.cast_lt.symm
  · rw [← cast_det]
    exact_mod_cast hp.2.2.1
  · rw [hp.2.2.2.2]
    unfold orientedDet
    rw [← cast_det]
    split <;> push_cast <;> norm_cast

def words (L : Link) : List (List Int) :=
  L.map fun p => (p.vertices.filter (fun v => v.visit != 0)).map V.visit

def positiveLabels (L : Link) : List Nat :=
  ((L.flatMap Polygon.vertices).filter (fun v => v.positive && decide (v.visit > 0))).map
    (Int.natAbs ∘ V.visit)

#print axioms check_good
#print axioms pair_hit
#print axioms projection_collision
#print axioms linkMap_injective
#print axioms linkHomeo
#print axioms signed_crossings
#print axioms crossing_straight
#print axioms crossing_height_sign

end KnotGeometry.PolygonRealization
