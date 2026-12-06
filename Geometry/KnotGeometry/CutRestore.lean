import KnotGeometry.FramedFilling

/-! Restore any finite system of original tubes while retaining an
additional disjoint open deleted region. The output is the genuine
cut ambient space, with explicit piece maps. This is the general
cut-restoration step needed to identify successive local fillings
with simultaneous surgery on disjoint source tubes. -/
noncomputable section
namespace KnotGeometry.CutRestore
open Set FramedTubes

variable {X ι : Type*} [TopologicalSpace X]
variable (L : FramedTubes X ι) (U : Set X)
variable (hu : ∀ i t,L.tube i t∉U)

abbrev DoubleCut := Cut (L.removed∪U)

def original (b : Port ι) : DoubleCut L U :=
  ⟨L.tube b.1 (fillingInclusion b.2),
    fun hp => hp.elim (L.boundary_avoids b.1 b.2) (hu b.1 _)⟩

abbrev RestoredCut := Glued (original L U hu) pieceInclusion

def exteriorValue (x : DoubleCut L U) : Cut U :=
  ⟨x.val,fun hp => x.property (Or.inr hp)⟩

def tubeValue (x : Piece ι) : Cut U :=
  ⟨L.tube x.1 x.2,hu x.1 x.2⟩

def restoreCutMap : RestoredCut L U hu → Cut U :=
  Quot.lift (Sum.elim (exteriorValue L U) (tubeValue L U hu))
    (by intro x y he; cases he; rfl)

theorem restoreCutMap_continuous : Continuous (restoreCutMap L U hu) := by
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_subtype_val.subtype_mk _
  · apply Continuous.subtype_mk
    exact continuous_sigma L.continuous_tube

theorem restoreCut_seam (x : DoubleCut L U) (i : ι) (t : Torus)
    (he : x.val=L.tube i t) :
    Quot.mk (Seam (original L U hu) pieceInclusion) (.inl x)=
      Quot.mk (Seam (original L U hu) pieceInclusion) (.inr ⟨i,t⟩) := by
  have hn : ‖t.1.val‖=1 := le_antisymm (diskNorm t.1)
    (le_of_not_gt (fun hl => x.property (Or.inl ((mem_removed L x.val).mpr ⟨i,t,hl,he.symm⟩))))
  let b : Boundary := (circleOf t.1.val hn,t.2)
  have ht : fillingInclusion b=t := Prod.ext (Subtype.ext rfl) rfl
  have hx : x=original L U hu (i,b) := by
    apply Subtype.ext
    change x.val=L.tube i (fillingInclusion b)
    rw [ht]
    exact he
  calc
    _ = Quot.mk (Seam (original L U hu) pieceInclusion) (.inl (original L U hu (i,b))) :=
      congrArg (fun y : DoubleCut L U => Quot.mk (Seam (original L U hu) pieceInclusion) (Sum.inl y)) hx
    _ = Quot.mk (Seam (original L U hu) pieceInclusion) (.inr (pieceInclusion (i,b))) :=
      Quot.sound (Seam.join (i,b))
    _ = _ := congrArg (fun y : Torus => Quot.mk (Seam (original L U hu) pieceInclusion) (.inr ⟨i,y⟩)) ht

theorem restoreCutMap_injective : Function.Injective (restoreCutMap L U hu) := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  have he := congrArg Subtype.val h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have e : x=y := Subtype.ext he
      rw [e]
    | inr y => exact restoreCut_seam L U hu x y.1 y.2 he
  | inr x =>
    cases y with
    | inl y => exact (restoreCut_seam L U hu y x.1 x.2 he.symm).symm
    | inr y =>
      rcases x with ⟨i,t⟩
      rcases y with ⟨j,u⟩
      change L.tube i t=L.tube j u at he
      have e : i=j := L.component_of_eq he
      subst j
      have ht := L.injective_tube i he
      rw [ht]

theorem restoreCutMap_surjective : Function.Surjective (restoreCutMap L U hu) := by
  intro x
  by_cases hx : x.val∈L.removed
  · obtain ⟨i,t,_,he⟩ := (mem_removed L x.val).mp hx
    exact ⟨Quot.mk _ (.inr ⟨i,t⟩),Subtype.ext he⟩
  · exact ⟨Quot.mk _ (.inl ⟨x.val,fun hp => hp.elim hx x.property⟩),Subtype.ext rfl⟩

def restoreCut [CompactSpace X] [T2Space X] [Finite ι] (hopen : IsOpen U) :
    RestoredCut L U hu ≃ₜ Cut U := by
  letI : CompactSpace (DoubleCut L U) :=
    isCompact_iff_compactSpace.mp (L.removed_open.union hopen).isClosed_compl.isCompact
  exact (Equiv.ofBijective (restoreCutMap L U hu)
    ⟨restoreCutMap_injective L U hu,restoreCutMap_surjective L U hu⟩).toHomeomorphOfContinuousClosed
      (restoreCutMap_continuous L U hu) (restoreCutMap_continuous L U hu).isClosedMap

theorem restoreCut_exterior [CompactSpace X] [T2Space X] [Finite ι] (hopen : IsOpen U)
    (x : DoubleCut L U) :
    restoreCut L U hu hopen (Quot.mk _ (.inl x))=exteriorValue L U x := rfl

theorem restoreCut_piece [CompactSpace X] [T2Space X] [Finite ι] (hopen : IsOpen U)
    (x : Piece ι) :
    restoreCut L U hu hopen (Quot.mk _ (.inr x))=tubeValue L U hu x := rfl

#print axioms original
#print axioms restoreCutMap
#print axioms restoreCutMap_continuous
#print axioms restoreCut_seam
#print axioms restoreCutMap_injective
#print axioms restoreCutMap_surjective
#print axioms restoreCut
#print axioms restoreCut_exterior
#print axioms restoreCut_piece
end KnotGeometry.CutRestore
