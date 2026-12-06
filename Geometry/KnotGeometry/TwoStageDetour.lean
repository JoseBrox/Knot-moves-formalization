import KnotGeometry.CompactDetourMotion
import KnotGeometry.FramedFilling

/-! Composition of two compactly supported rectangular detours in
overlapping actual open embeddings. The common side is removed from
the transported core by a second ambient motion, not by set deletion.
The fixed exterior and legs are explicit pointwise hypotheses. The
entire parametrized tube is pushed by the resulting homeomorphisms. -/
noncomputable section
namespace KnotGeometry.TwoStageDetour
open Set PolygonCycle
open SlabMoves (Space)
open CompactDetourMotion
open FramedTubes
open scoped Topology
set_option maxHeartbeats 6000000

variable {X : Type*} [TopologicalSpace X] [T2Space X]

structure Chart (X : Type*) [TopologicalSpace X] where
  domain : Set Space
  domain_open : IsOpen domain
  embed : ↥domain → X
  embed_open : Topology.IsOpenEmbedding embed
  e : ℝ
  positive : 0<e
  fit : ∀ p : K,compress e p.val∈domain

def Chart.ofOpen {U : Set Space} (hU : IsOpen U)
    (F : ↥U → X) (hF : Topology.IsOpenEmbedding F) (hr : rect⊆U) :
    Chart X := by
  let e := Classical.choose (small_box hU hr)
  have he := Classical.choose_spec (small_box hU hr)
  exact ⟨U,hU,F,hF,e,he.1,he.2⟩

variable (C : Chart X)

def surface (p : ↥rect) : X := C.embed (rectLift C.e C.fit p)

def motion (t : Time) : X ≃ₜ X :=
  actualMotion C.embed C.embed_open C.e C.positive C.fit t

theorem motion_joint : Continuous (fun p : Time × X => motion C p.1 p.2) :=
  actualMotion_joint C.embed C.embed_open C.e C.positive C.fit

theorem motion_start (x : X) : motion C zeroTime x=x :=
  actualMotion_start C.embed C.embed_open C.e C.positive C.fit x

theorem motion_outside (t : Time) (x : X) (h : x∉range C.embed) :
    motion C t x=x := by
  apply actualMotion_fixed
  rintro ⟨p,_,rfl⟩
  exact h ⟨p,rfl⟩

def leftPoint (v : Time) : ↥rect :=
  ⟨((0,v.val),0),⟨by norm_num,by norm_num,v.property.1,v.property.2,rfl⟩⟩
def bottomPoint (v : Time) : ↥rect :=
  ⟨((v.val,0),0),⟨v.property.1,v.property.2,by norm_num,by norm_num,rfl⟩⟩
def topPoint (v : Time) : ↥rect :=
  ⟨((v.val,1),0),⟨v.property.1,v.property.2,by norm_num,by norm_num,rfl⟩⟩

def rightSide : Set X := range (fun v : Time => surface C (rightPoint v))
def leftSide : Set X := range (fun v : Time => surface C (leftPoint v))
def legs : Set X :=
  range (fun v : Time => surface C (bottomPoint v)) ∪
  range (fun v : Time => surface C (topPoint v))

def alternate : Set X := leftSide C ∪ legs C

theorem other_eq :
    range (fun p : ↥AmbientDetour.otherEdges =>
      surface C ⟨p.val,other_rect p.val p.property⟩)=alternate C := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have hp := p.property
    change 0≤p.val.1.1 ∧ p.val.1.1≤1 ∧ 0≤p.val.1.2 ∧ p.val.1.2≤1 ∧
      p.val.2=0 ∧ (p.val.1.1=0 ∨ p.val.1.2=0 ∨ p.val.1.2=1) at hp
    rcases hp.2.2.2.2.2 with hx|hy|hy
    · left
      refine ⟨⟨p.val.1.2,hp.2.2.1,hp.2.2.2.1⟩,?_⟩
      apply congrArg (surface C)
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext hx.symm rfl
      · exact hp.2.2.2.2.1.symm
    · right; left
      refine ⟨⟨p.val.1.1,hp.1,hp.2.1⟩,?_⟩
      apply congrArg (surface C)
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext rfl hy.symm
      · exact hp.2.2.2.2.1.symm
    · right; right
      refine ⟨⟨p.val.1.1,hp.1,hp.2.1⟩,?_⟩
      apply congrArg (surface C)
      apply Subtype.ext
      apply Prod.ext
      · exact Prod.ext rfl hy.symm
      · exact hp.2.2.2.2.1.symm
  · rintro (⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩)
    · refine ⟨⟨(leftPoint v).val,?_⟩,rfl⟩
      exact ⟨by norm_num [leftPoint],by norm_num [leftPoint],v.property.1,v.property.2,rfl,Or.inl rfl⟩
    · refine ⟨⟨(bottomPoint v).val,?_⟩,rfl⟩
      exact ⟨v.property.1,v.property.2,by norm_num [bottomPoint],by norm_num [bottomPoint],rfl,Or.inr (Or.inl rfl)⟩
    · refine ⟨⟨(topPoint v).val,?_⟩,rfl⟩
      exact ⟨v.property.1,v.property.2,by norm_num [topPoint],by norm_num [topPoint],rfl,Or.inr (Or.inr rfl)⟩

theorem endpoint : motion C oneTime '' rightSide C=alternate C := by
  unfold rightSide
  rw [← Set.range_comp]
  change range (fun v : Time => actualMotion C.embed C.embed_open C.e C.positive C.fit oneTime
      (C.embed (rectLift C.e C.fit (rightPoint v))))=alternate C
  rw [actual_endpoint]
  exact other_eq C

theorem image_fixed {Y : Type*} (F : Y → Y) (S : Set Y)
    (h : ∀ x∈S,F x=x) : F '' S=S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [h x hx]
    exact hx
  · intro hy
    exact ⟨y,hy,h y hy⟩

variable (E : Chart X)

def combined (t : Time) : X ≃ₜ X := (motion C t).trans (motion E t)

theorem combined_value (t : Time) (x : X) :
    combined C E t x=motion E t (motion C t x) := rfl

theorem combined_joint : Continuous (fun p : Time × X => combined C E p.1 p.2) :=
  (motion_joint E).comp (continuous_fst.prodMk (motion_joint C))

theorem combined_start (x : X) : combined C E zeroTime x=x := by
  rw [combined_value,motion_start,motion_start]

/-- Exact composition: the first other three sides are two preserved
legs and the right side of the second chart. No point of the common
side is simply discarded. -/
theorem combined_endpoint (h : leftSide C=rightSide E)
    (hlegs : ∀ x∈legs C,motion E oneTime x=x) :
    combined C E oneTime '' rightSide C=alternate E∪legs C := by
  change (motion E oneTime ∘ motion C oneTime) '' rightSide C=_
  rw [Set.image_comp,endpoint,alternate,h,Set.image_union,endpoint,image_fixed _ _ hlegs]

theorem combined_relative (R : Set X)
    (h : leftSide C=rightSide E)
    (hlegs : ∀ x∈legs C,motion E oneTime x=x)
    (hC : ∀ x∈R,motion C oneTime x=x)
    (hE : ∀ x∈R,motion E oneTime x=x) :
    combined C E oneTime '' (rightSide C∪R)=(alternate E∪legs C)∪R := by
  rw [Set.image_union,combined_endpoint C E h hlegs]
  apply congrArg (fun S : Set X => (alternate E∪legs C)∪S)
  apply image_fixed
  intro x hx
  rw [combined_value,hC x hx,hE x hx]

def pushed {I : Type*} (L : FramedTubes X I) (t : Time) : FramedTubes X I :=
  L.push (combined C E t)

theorem pushed_tube {I : Type*} (L : FramedTubes X I) (t : Time) (i : I) (p : Torus) :
    (pushed C E L t).tube i p=combined C E t (L.tube i p) := rfl

def fillingTransport {I : Type*} (L : FramedTubes X I) :
    Filled L ≃ₜ Filled (pushed C E L oneTime) :=
  L.filledPush (combined C E oneTime)

#print axioms Chart.ofOpen
#print axioms motion_joint
#print axioms motion_outside
#print axioms other_eq
#print axioms endpoint
#print axioms combined_joint
#print axioms combined_start
#print axioms combined_endpoint
#print axioms combined_relative
#print axioms pushed_tube
#print axioms fillingTransport
end KnotGeometry.TwoStageDetour
