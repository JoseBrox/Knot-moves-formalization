import KnotGeometry.PeripheralBoundaryExtension
import KnotGeometry.FramedTubeRestriction

/-! Relative exterior and filling comparison from an actual marked
 annular product between nested tubes. An isotopy to a diagonal sign
 map suffices for the inner seam: extend its swapped version over the
 surgery torus. All other cut regions and attached pieces are retained.
 Existence of this annular product is a separate geometric obligation. -/
noncomputable section
namespace KnotGeometry.AnnularPeripheralComparison
open Set FramedTubes CoreTubeFilling LocalTubeCancellation
open PeripheralBoundaryExtension

variable (L : FramedTubes Torus Unit) (hin : ∀ i t,L.tube i t∈tubeInterior)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)

structure MarkedCollar where
  exterior : Exterior L ≃ₜ E r hr hr'
  boundary : Boundary ≃ₜ Boundary
  outer : ∀ b,exterior (innerAttach L hin b)=outerBoundary r hr hr' b
  inner : ∀ b,exterior (L.originalAttach ((),b))=(coreTube r hr hr').originalAttach ((),boundary b)
  isotopy : DiagonalIsotopy boundary

variable (C : MarkedCollar L hin r hr hr')

abbrev target := coreTube r hr hr'
abbrev target_in := FilledTubeCollar.inside r hr hr'

def portMap : Port Unit ≃ Port Unit := (Equiv.refl Unit).prodCongr (swapped C.boundary).toEquiv

def pieceMap : Piece Unit ≃ₜ Piece Unit :=
  (FramedUnknot.pieceHomeo.trans (extension (swappedIsotopy C.isotopy))).trans FramedUnknot.pieceHomeo.symm

theorem surgery_seam (b : Port Unit) : C.exterior (L.surgeryAttach b)=(target r hr hr').surgeryAttach (portMap L hin r hr hr' C b) := by
  rcases b with ⟨⟨⟩,u,v⟩
  change C.exterior (L.originalAttach ((),v,u))=(target r hr hr').originalAttach ((),C.boundary (v,u))
  exact C.inner (v,u)

theorem piece_seam (b : Port Unit) : pieceMap L hin r hr hr' C (pieceInclusion b)=pieceInclusion (portMap L hin r hr hr' C b) := by
  rcases b with ⟨⟨⟩,b⟩
  change (⟨(),extension (swappedIsotopy C.isotopy) (fillingInclusion b)⟩ : Piece Unit)=⟨(),fillingInclusion (swapped C.boundary b)⟩
  rw [extension_boundary]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit) (U : Set X) (hU : ∀ t,Q.tube () t∉U) (ho : IsOpen U)

abbrev sourceTube := nestedTube Q L hin
abbrev targetTube := nestedTube Q (target r hr hr') (target_in r hr hr')

/-- The actual outer region is glued to the specified collar, not to an
 assumed equality of the two removed sets. -/
def exterior : Both Q L hin U ≃ₜ Both Q (target r hr hr') (target_in r hr hr') U :=
  ((exteriorJoin Q L hin U hU ho).symm.trans
    (changeGluingBoth (outerAttach Q U hU) (innerAttach L hin)
      (outerAttach Q U hU) (innerAttach (target r hr hr') (target_in r hr hr'))
      (Homeomorph.refl _) C.exterior (Equiv.refl _) (fun _ => rfl) C.outer)).trans
      (exteriorJoin Q (target r hr hr') (target_in r hr hr') U hU ho)

theorem exterior_outer (x : Outer Q U) : exterior L hin r hr hr' C Q U hU ho (outerMap Q L hin U x)=outerMap Q (target r hr hr') (target_in r hr hr') U x := by
  have he : (exteriorJoin Q L hin U hU ho).symm (outerMap Q L hin U x)=Quot.mk _ (.inl x) := by
    apply (exteriorJoin Q L hin U hU ho).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_outer]
  unfold exterior
  simp only [Homeomorph.trans_apply]
  rw [he]
  rfl

theorem exterior_inner (x : Exterior L) : exterior L hin r hr hr' C Q U hU ho (innerMap Q L hin U hU x)=innerMap Q (target r hr hr') (target_in r hr hr') U hU (C.exterior x) := by
  have he : (exteriorJoin Q L hin U hU ho).symm (innerMap Q L hin U hU x)=Quot.mk _ (.inr x) := by
    apply (exteriorJoin Q L hin U hU ho).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_inner]
  unfold exterior
  simp only [Homeomorph.trans_apply]
  rw [he]
  rfl

theorem exterior_seam (b : Port Unit) : exterior L hin r hr hr' C Q U hU ho (sourceAttach Q L hin U hU b)=sourceAttach Q (target r hr hr') (target_in r hr hr') U hU (portMap L hin r hr hr' C b) := by
  unfold sourceAttach
  rw [exterior_inner,surgery_seam]

def filling : SourceFilling Q L hin U hU ≃ₜ SourceFilling Q (target r hr hr') (target_in r hr hr') U hU :=
  changeGluingBoth _ _ _ _ (exterior L hin r hr hr' C Q U hU ho) (pieceMap L hin r hr hr' C)
    (portMap L hin r hr hr' C) (exterior_seam L hin r hr hr' C Q U hU ho) (piece_seam L hin r hr hr' C)

theorem filling_outer (x : Outer Q U) : filling L hin r hr hr' C Q U hU ho (Quot.mk _ (.inl (outerMap Q L hin U x)))=Quot.mk _ (.inl (outerMap Q (target r hr hr') (target_in r hr hr') U x)) := by
  change Quot.mk (Seam (sourceAttach Q (target r hr hr') (target_in r hr hr') U hU) pieceInclusion) (.inl (exterior L hin r hr hr' C Q U hU ho (outerMap Q L hin U x)))=_
  rw [exterior_outer]

section Others
variable {B V : Type*} [TopologicalSpace V] (e : B → Outer Q U) (j : B → V)

/-- Further filling attachments on the unchanged exterior need no new
 peripheral proof. The entire attached piece is fixed. -/
def fillingWithOthers :
    Glued (fun b => (Quot.mk _ (.inl (outerMap Q L hin U (e b))) : SourceFilling Q L hin U hU)) j ≃ₜ
    Glued (fun b => (Quot.mk _ (.inl (outerMap Q (target r hr hr') (target_in r hr hr') U (e b))) : SourceFilling Q (target r hr hr') (target_in r hr hr') U hU)) j :=
  changeGluingBetween _ _ _ (filling L hin r hr hr' C Q U hU ho) (fun b => filling_outer L hin r hr hr' C Q U hU ho (e b))

theorem fillingWithOthers_piece (v : V) : fillingWithOthers L hin r hr hr' C Q U hU ho e j (Quot.mk _ (.inr v))=Quot.mk _ (.inr v) := rfl
end Others

/-- Remove the empty auxiliary cut to get an equivalence of the
 independently defined surgery quotients, then undo radial restriction. -/
def actualFilling : Filled (sourceTube L hin Q) ≃ₜ Filled Q := by
  let E₁ : Exterior (sourceTube L hin Q) ≃ₜ Both Q L hin (∅ : Set X) := DisjointPairFilling.cutEq (Set.union_empty _).symm
  let E₂ := FilledTubeCollar.emptyExterior Q r hr hr'
  have he₁ (b : Port Unit) : E₁ ((sourceTube L hin Q).surgeryAttach b)=sourceAttach Q L hin ∅ (fun _ => by simp) b := Subtype.ext (DisjointPairFilling.cutEq_val _ _)
  exact (changeGluingBetween _ _ _ E₁ he₁).trans
    ((filling L hin r hr hr' C Q ∅ (fun _ => by simp) isOpen_empty).trans
      ((changeGluingBetween _ _ _ E₂ (FilledTubeCollar.empty_seam Q r hr hr')).symm.trans
        (FramedTubeRestriction.restrictedFilling Q r hr hr')))

#print axioms surgery_seam
#print axioms piece_seam
#print axioms exterior
#print axioms exterior_outer
#print axioms exterior_inner
#print axioms filling
#print axioms filling_outer
#print axioms fillingWithOthers
#print axioms fillingWithOthers_piece
#print axioms actualFilling
end KnotGeometry.AnnularPeripheralComparison
