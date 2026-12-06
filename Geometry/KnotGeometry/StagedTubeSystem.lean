import KnotGeometry.DisjointPairFilling
import KnotGeometry.ClosedSeam

/-! Actual staged filling of one distinguished tube in a disjoint
finite system. The other parametrized closed tubes remain actual
embeddings with open interiors in the filled ambient space. -/
noncomputable section
namespace KnotGeometry.StagedTubeSystem
open Set FramedTubes SequentialGluing
open scoped Topology
set_option maxHeartbeats 6000000

variable {X I : Type*} [TopologicalSpace X]
variable (L : FramedTubes X Unit) (M : FramedTubes X I)
variable (hd : ∀ (i : I) (x y : Torus),L.tube () x≠M.tube i y)

abbrev Components (I : Type*) := Unit ⊕ I

def pair : FramedTubes X (Components I) where
  tube := Sum.elim (fun _ => L.tube ()) M.tube
  continuous_tube := by intro i; cases i <;> first | exact L.continuous_tube () | exact M.continuous_tube ‹I›
  injective_tube := by intro i; cases i <;> first | exact L.injective_tube () | exact M.injective_tube ‹I›
  component_of_eq := by
    intro i j x y he
    cases i with
    | inl i =>
      cases j with
      | inl j => cases i; cases j; rfl
      | inr j => exact (hd j x y he).elim
    | inr i =>
      cases j with
      | inl j => exact (hd i y x he.symm).elim
      | inr j => exact congrArg Sum.inr (M.component_of_eq he)
  interior_open := by intro i; cases i <;> first | exact L.interior_open () | exact M.interior_open ‹I›

theorem pair_removed : (pair L M hd).removed=L.removed∪M.removed := by
  ext p
  rw [mem_removed]
  constructor
  · rintro ⟨i,x,hx,he⟩
    cases i with
    | inl i => exact Or.inl ((mem_removed L p).mpr ⟨(),x,hx,he⟩)
    | inr i => exact Or.inr ((mem_removed M p).mpr ⟨i,x,hx,he⟩)
  · intro hp
    rcases hp with hp|hp
    · obtain ⟨i,x,hx,he⟩ := (mem_removed L p).mp hp
      cases i
      exact ⟨Sum.inl (),x,hx,he⟩
    · obtain ⟨i,x,hx,he⟩ := (mem_removed M p).mp hp
      exact ⟨Sum.inr i,x,hx,he⟩

abbrev CommonExterior := Cut (L.removed∪M.removed)

def cutEq {U V : Set X} (he : U=V) : Cut U ≃ₜ Cut V := by
  subst V
  exact Homeomorph.refl _

theorem cutEq_val {U V : Set X} (he : U=V) (x : Cut U) :
    (cutEq he x).val=x.val := by
  subst V
  rfl

def exterior : Exterior (pair L M hd) ≃ₜ CommonExterior L M :=
  cutEq (pair_removed L M hd)

theorem exterior_val (p : Exterior (pair L M hd)) :
    (exterior L M hd p).val=p.val := cutEq_val _ _

include hd in
theorem left_off (x : Torus) : L.tube () x∉M.removed := by
  intro hp
  obtain ⟨i,y,_,he⟩ := (mem_removed M _).mp hp
  exact hd i x y he.symm

include hd in
theorem right_off (j : I) (y : Torus) : M.tube j y∉L.removed := by
  intro hp
  obtain ⟨i,x,_,he⟩ := (mem_removed L _).mp hp
  cases i
  exact hd j x y he

def leftAttach (b : Port Unit) : CommonExterior L M :=
  ⟨(L.surgeryAttach b).val,fun hp => hp.elim (L.surgeryAttach b).property
    (by rcases b with ⟨⟨⟩,b⟩; exact left_off L M hd _)⟩

def rightAttach (b : Port I) : CommonExterior L M :=
  ⟨(M.surgeryAttach b).val,fun hp => hp.elim
    (by rcases b with ⟨i,b⟩; exact right_off L M hd i _) (M.surgeryAttach b).property⟩

def pairPort (I : Type*) : Port (Components I) ≃ Port Unit ⊕ Port I where
  toFun b := match b.1 with
    | .inl i => .inl (i,b.2)
    | .inr i => .inr (i,b.2)
  invFun b := match b with
    | .inl b => (.inl b.1,b.2)
    | .inr b => (.inr b.1,b.2)
  left_inv := by rintro ⟨i,b⟩; cases i <;> rfl
  right_inv := by intro b; cases b <;> rfl

def pairPieces (I : Type*) : Piece (Components I) ≃ₜ Piece Unit ⊕ Piece I where
  toFun t := match t.1 with
    | .inl i => .inl ⟨i,t.2⟩
    | .inr i => .inr ⟨i,t.2⟩
  invFun t := match t with
    | .inl x => ⟨.inl x.1,x.2⟩
    | .inr x => ⟨.inr x.1,x.2⟩
  left_inv := by rintro ⟨i,t⟩; cases i <;> rfl
  right_inv := by intro t; cases t <;> rfl
  continuous_toFun := by
    apply continuous_sigma
    intro i
    cases i with
    | inl i => exact continuous_inl.comp (continuous_sigmaMk (σ:=fun _ : Unit => Torus) (i:=i))
    | inr i => exact continuous_inr.comp (continuous_sigmaMk (σ:=fun _ : I => Torus) (i:=i))
  continuous_invFun := by
    apply continuous_sum_dom.mpr
    constructor <;> apply continuous_sigma
    · intro i
      exact continuous_sigmaMk (σ:=fun _ : Components I => Torus) (i:=Sum.inl i)
    · intro i
      exact continuous_sigmaMk (σ:=fun _ : Components I => Torus) (i:=Sum.inr i)

theorem exterior_attach (b : Port (Components I)) :
    exterior L M hd ((pair L M hd).surgeryAttach b)=
      Sum.elim (leftAttach L M hd) (rightAttach L M hd) (pairPort I b) := by
  apply Subtype.ext
  rw [exterior_val]
  rcases b with ⟨i,b⟩
  cases i <;> rfl

theorem piece_attach (b : Port (Components I)) :
    pairPieces I (pieceInclusion b)=Sum.elim (Sum.inl ∘ pieceInclusion)
      (Sum.inr ∘ pieceInclusion) (pairPort I b) := by
  rcases b with ⟨i,b⟩
  cases i <;> rfl

def splitFilling :
    Filled (pair L M hd) ≃ₜ Simultaneous (leftAttach L M hd) pieceInclusion
      (rightAttach L M hd) pieceInclusion :=
  changeGluingBoth _ _ _ _ (exterior L M hd) (pairPieces I) (pairPort I)
    (exterior_attach L M hd) piece_attach

def stagedFilling :
    Filled (pair L M hd) ≃ₜ Sequential (leftAttach L M hd) pieceInclusion
      (rightAttach L M hd) pieceInclusion :=
  (splitFilling L M hd).trans
    (stagedHomeo (leftAttach L M hd) pieceInclusion (rightAttach L M hd) pieceInclusion)

theorem staged_exterior_value (x : Exterior (pair L M hd)) :
    stagedFilling L M hd (Quot.mk _ (.inl x))=
      seqExterior (leftAttach L M hd) pieceInclusion (rightAttach L M hd) pieceInclusion
        (exterior L M hd x) := rfl


/-! First fill the distinguished component in the *ambient* space and
retain all the other actual closed tubes, not merely their cores. -/
section ActualStage
variable [CompactSpace X] [T2Space X]

def outside (x : Exterior L) : Filled L :=
  Quot.mk _ (.inl x)

theorem outside_continuous : Continuous (outside L) :=
  continuous_quot_mk.comp continuous_inl

theorem outside_injective : Function.Injective (outside L) :=
  fun _ _ h => DetourDisk.left_exact L.surgeryAttach pieceInclusion
    (DetourDisk.attach_injective L) DetourDisk.piece_injective h

def liftTube (i : I) (t : Torus) : Exterior L :=
  ⟨M.tube i t,right_off L M hd i t⟩

theorem liftTube_continuous (i : I) : Continuous (liftTube L M hd i) :=
  (M.continuous_tube i).subtype_mk _

theorem tube_no_seam (i : I) (t : Torus) (v : Piece Unit) :
    outside L (liftTube L M hd i t)≠Quot.mk _ (.inr v) := by
  intro h
  obtain ⟨b,hb,_⟩ := DetourDisk.cross_exact L.surgeryAttach pieceInclusion
    (DetourDisk.attach_injective L) DetourDisk.piece_injective h
  rcases b with ⟨⟨⟩,u,w⟩
  exact hd i (asDisk w,u) t (congrArg Subtype.val hb)

theorem tube_preimage (i : I) :
    (Quot.mk (Seam L.surgeryAttach pieceInclusion)) ⁻¹'
      ((outside L ∘ liftTube L M hd i) '' tubeInterior)=
      Sum.inl '' (Subtype.val ⁻¹' (M.tube i '' tubeInterior) : Set (Exterior L)) := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨t,ht,he⟩
      have hh := outside_injective L he
      exact ⟨x,⟨t,ht,congrArg Subtype.val hh⟩,rfl⟩
    · rintro ⟨y,⟨t,ht,he⟩,hy⟩
      have hxy : y=x := Sum.inl.inj hy
      subst y
      exact ⟨t,ht,congrArg (outside L) (Subtype.ext he)⟩
  | inr v =>
    constructor
    · rintro ⟨t,ht,he⟩
      exact (tube_no_seam L M hd i t v he).elim
    · rintro ⟨x,hx,he⟩
      cases he

def retained : FramedTubes (Filled L) I where
  tube := fun i => outside L ∘ liftTube L M hd i
  continuous_tube := fun i => (outside_continuous L).comp (liftTube_continuous L M hd i)
  injective_tube := by
    intro i x y h
    exact M.injective_tube i (congrArg Subtype.val (outside_injective L h))
  component_of_eq := by
    intro i j x y h
    exact M.component_of_eq (congrArg Subtype.val (outside_injective L h))
  interior_open := by
    intro i
    apply (isQuotientMap_quot_mk :
      Topology.IsQuotientMap (Quot.mk (Seam L.surgeryAttach pieceInclusion))).isOpen_preimage.mp
    rw [tube_preimage L M hd i]
    exact (Topology.IsOpenEmbedding.inl :
      Topology.IsOpenEmbedding (Sum.inl : Exterior L → Exterior L ⊕ Piece Unit)).isOpenMap _
        ((M.interior_open i).preimage continuous_subtype_val)

theorem retained_value (i : I) (t : Torus) :
    (retained L M hd).tube i t=outside L (liftTube L M hd i t) := rfl

theorem removed_left (x : Exterior L) :
    outside L x∈(retained L M hd).removed ↔ x.val∈M.removed := by
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨i,t,ht,h⟩
    exact ⟨i,t,ht,congrArg Subtype.val (outside_injective L h)⟩
  · rintro ⟨i,t,ht,h⟩
    exact ⟨i,t,ht,congrArg (outside L) (Subtype.ext h)⟩

theorem removed_right (v : Piece Unit) :
    (Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inr v))∉(retained L M hd).removed := by
  intro h
  obtain ⟨i,t,ht,he⟩ := (mem_removed _ _).mp h
  exact tube_no_seam L M hd i t v he

def leftAfter (x : CommonExterior L M) : Exterior (retained L M hd) :=
  ⟨outside L ⟨x.val,fun h => x.property (Or.inl h)⟩,
    fun h => x.property (Or.inr ((removed_left L M hd _).mp h))⟩

def rightAfter (v : Piece Unit) : Exterior (retained L M hd) :=
  ⟨Quot.mk _ (.inr v),removed_right L M hd v⟩

abbrev FirstStage := Glued (leftAttach L M hd) pieceInclusion

def stageMap : FirstStage L M hd → Exterior (retained L M hd) :=
  Quot.lift (Sum.elim (leftAfter L M hd) (rightAfter L M hd))
    (by intro x y he; cases he with
        | join b => apply Subtype.ext; exact Quot.sound (Seam.join b))

theorem stageMap_continuous : Continuous (stageMap L M hd) := by
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  exact ⟨((outside_continuous L).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _,
    (continuous_quot_mk.comp continuous_inr).subtype_mk _⟩

theorem stageMap_injective : Function.Injective (stageMap L M hd) := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  have he := congrArg Subtype.val h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have hh : x.val=y.val := congrArg (fun p : Exterior L => p.val) (outside_injective L he)
      rw [show x=y from Subtype.ext hh]
    | inr y =>
      obtain ⟨p,hp,hp'⟩ := DetourDisk.cross_exact L.surgeryAttach pieceInclusion
        (DetourDisk.attach_injective L) DetourDisk.piece_injective he
      have hx : leftAttach L M hd p=x := Subtype.ext (congrArg (fun p : Exterior L => p.val) hp)
      rw [← hx,← hp']
      exact Quot.sound (Seam.join p)
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨p,hp,hp'⟩ := DetourDisk.cross_exact L.surgeryAttach pieceInclusion
        (DetourDisk.attach_injective L) DetourDisk.piece_injective he.symm
      have hy : leftAttach L M hd p=y := Subtype.ext (congrArg (fun p : Exterior L => p.val) hp)
      rw [← hy,← hp']
      exact (Quot.sound (Seam.join p)).symm
    | inr y =>
      have hh := DetourDisk.right_exact L.surgeryAttach pieceInclusion
        (DetourDisk.attach_injective L) DetourDisk.piece_injective he
      rw [hh]

theorem stageMap_surjective : Function.Surjective (stageMap L M hd) := by
  rintro ⟨q,hq⟩
  revert hq
  refine Quot.inductionOn q ?_
  intro v hv
  cases v with
  | inl x =>
    have hx : x.val∉M.removed := fun h => hv ((removed_left L M hd x).mpr h)
    let y : CommonExterior L M := ⟨x.val,fun h => h.elim x.property hx⟩
    exact ⟨Quot.mk _ (.inl y),Subtype.ext rfl⟩
  | inr v =>
    exact ⟨Quot.mk _ (.inr v),Subtype.ext rfl⟩

def firstStage : FirstStage L M hd ≃ₜ Exterior (retained L M hd) := by
  letI : CompactSpace (CommonExterior L M) :=
    isCompact_iff_compactSpace.mp (L.removed_open.union M.removed_open).isClosed_compl.isCompact
  letI : T2Space (Filled L) := ClosedSeam.filling_hausdorff L
  exact (Equiv.ofBijective (stageMap L M hd)
    ⟨stageMap_injective L M hd,stageMap_surjective L M hd⟩).toHomeomorphOfContinuousClosed
      (stageMap_continuous L M hd) (stageMap_continuous L M hd).isClosedMap

theorem firstStage_left (x : CommonExterior L M) :
    firstStage L M hd (Quot.mk _ (.inl x))=leftAfter L M hd x := rfl

theorem firstStage_right (v : Piece Unit) :
    firstStage L M hd (Quot.mk _ (.inr v))=rightAfter L M hd v := rfl

theorem firstStage_seam (b : Port I) :
    firstStage L M hd (afterAttach (leftAttach L M hd) pieceInclusion (rightAttach L M hd) b)=
      (retained L M hd).surgeryAttach b := by
  apply Subtype.ext
  rfl

/-- The ordinary simultaneous surgery of the actual disjoint tubes is
homeomorphic to actual surgery of the retained tubes in the filled
upper ambient space. All remaining framed tube parametrizations are
the original ones composed with the exterior inclusion. -/
def actualStaged :
    Filled (pair L M hd) ≃ₜ Filled (retained L M hd) :=
  (stagedFilling L M hd).trans
    (changeGluingBetween _ _ _ (firstStage L M hd) (firstStage_seam L M hd))

theorem actualStaged_exterior (x : Exterior (pair L M hd)) :
    actualStaged L M hd (Quot.mk _ (.inl x))=
      Quot.mk _ (.inl (leftAfter L M hd (exterior L M hd x))) := rfl

end ActualStage

#print axioms pair_removed
#print axioms splitFilling
#print axioms stagedFilling
#print axioms outside_injective
#print axioms tube_no_seam
#print axioms tube_preimage
#print axioms retained
#print axioms removed_left
#print axioms removed_right
#print axioms stageMap_continuous
#print axioms stageMap_injective
#print axioms stageMap_surjective
#print axioms firstStage
#print axioms firstStage_seam
#print axioms actualStaged
#print axioms actualStaged_exterior
end KnotGeometry.StagedTubeSystem
