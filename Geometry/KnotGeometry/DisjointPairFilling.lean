import KnotGeometry.FramedUnknot
import KnotGeometry.SequentialGluing

/-! A simultaneous filling of two actual disjoint tubes, presented
as a staged gluing of their common exterior. All source peripheral
maps are preserved. This generalizes the pair-coordinate assembly
used for the red blow-down and is used in the local meridian-pair
cancellation. -/
noncomputable section
namespace KnotGeometry.DisjointPairFilling
open Set FramedTubes SequentialGluing

variable {X : Type*} [TopologicalSpace X]
variable (L M : FramedTubes X Unit)
variable (hd : ∀ x y : Torus,L.tube () x≠M.tube () y)

abbrev Components := Unit ⊕ Unit

def pair : FramedTubes X Components where
  tube := Sum.elim (fun _ => L.tube ()) (fun _ => M.tube ())
  continuous_tube := by intro i; cases i <;> first | exact L.continuous_tube () | exact M.continuous_tube ()
  injective_tube := by intro i; cases i <;> first | exact L.injective_tube () | exact M.injective_tube ()
  component_of_eq := by
    intro i j x y he
    cases i with
    | inl i =>
      cases j with
      | inl j => cases i; cases j; rfl
      | inr j => exact (hd x y he).elim
    | inr i =>
      cases j with
      | inl j => exact (hd y x he.symm).elim
      | inr j => cases i; cases j; rfl
  interior_open := by intro i; cases i <;> first | exact L.interior_open () | exact M.interior_open ()

theorem pair_removed : (pair L M hd).removed=L.removed∪M.removed := by
  ext p
  rw [mem_removed]
  constructor
  · rintro ⟨i,x,hx,he⟩
    cases i with
    | inl i => exact Or.inl ((mem_removed L p).mpr ⟨(),x,hx,he⟩)
    | inr i => exact Or.inr ((mem_removed M p).mpr ⟨(),x,hx,he⟩)
  · intro hp
    rcases hp with hp|hp
    · obtain ⟨i,x,hx,he⟩ := (mem_removed L p).mp hp
      cases i
      exact ⟨Sum.inl (),x,hx,he⟩
    · obtain ⟨i,x,hx,he⟩ := (mem_removed M p).mp hp
      cases i
      exact ⟨Sum.inr (),x,hx,he⟩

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
  cases i
  exact hd x y he.symm

include hd in
theorem right_off (y : Torus) : M.tube () y∉L.removed := by
  intro hp
  obtain ⟨i,x,_,he⟩ := (mem_removed L _).mp hp
  cases i
  exact hd x y he

def leftAttach (b : Port Unit) : CommonExterior L M :=
  ⟨(L.surgeryAttach b).val,fun hp => hp.elim (L.surgeryAttach b).property
    (by rcases b with ⟨⟨⟩,b⟩; exact left_off L M hd _)⟩

def rightAttach (b : Port Unit) : CommonExterior L M :=
  ⟨(M.surgeryAttach b).val,fun hp => hp.elim
    (by rcases b with ⟨⟨⟩,b⟩; exact right_off L M hd _) (M.surgeryAttach b).property⟩

def pairPort : Port Components ≃ Port Unit ⊕ Port Unit where
  toFun b := match b.1 with
    | .inl i => .inl (i,b.2)
    | .inr i => .inr (i,b.2)
  invFun b := match b with
    | .inl b => (.inl b.1,b.2)
    | .inr b => (.inr b.1,b.2)
  left_inv := by rintro ⟨i,b⟩; cases i <;> rfl
  right_inv := by intro b; cases b <;> rfl

def pairPieces : Piece Components ≃ₜ Piece Unit ⊕ Piece Unit where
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
    | inr i => exact continuous_inr.comp (continuous_sigmaMk (σ:=fun _ : Unit => Torus) (i:=i))
  continuous_invFun := by
    apply continuous_sum_dom.mpr
    constructor <;> apply continuous_sigma
    · intro i
      exact continuous_sigmaMk (σ:=fun _ : Components => Torus) (i:=Sum.inl i)
    · intro i
      exact continuous_sigmaMk (σ:=fun _ : Components => Torus) (i:=Sum.inr i)

theorem exterior_attach (b : Port Components) :
    exterior L M hd ((pair L M hd).surgeryAttach b)=
      Sum.elim (leftAttach L M hd) (rightAttach L M hd) (pairPort b) := by
  apply Subtype.ext
  rw [exterior_val]
  rcases b with ⟨i,b⟩
  cases i <;> rfl

theorem piece_attach (b : Port Components) :
    pairPieces (pieceInclusion b)=Sum.elim (Sum.inl ∘ pieceInclusion)
      (Sum.inr ∘ pieceInclusion) (pairPort b) := by
  rcases b with ⟨i,b⟩
  cases i <;> rfl

def splitFilling :
    Filled (pair L M hd) ≃ₜ Simultaneous (leftAttach L M hd) pieceInclusion
      (rightAttach L M hd) pieceInclusion :=
  changeGluingBoth _ _ _ _ (exterior L M hd) pairPieces pairPort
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

#print axioms pair
#print axioms pair_removed
#print axioms exterior
#print axioms left_off
#print axioms right_off
#print axioms leftAttach
#print axioms rightAttach
#print axioms pairPieces
#print axioms exterior_attach
#print axioms piece_attach
#print axioms splitFilling
#print axioms stagedFilling
#print axioms staged_exterior_value
end KnotGeometry.DisjointPairFilling
