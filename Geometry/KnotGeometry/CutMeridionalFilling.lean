import KnotGeometry.GlobalFraming
import KnotGeometry.ActualFillingInteriors

/-! Restore the distinguished red unknot meridionally while retaining
an actual deleted open region in the interior of its exterior torus.
The new quotient is the complement of the image of that very region
in the bidisk sphere. In particular this is a geometric complement
identification, not a choice to define a complement by its quotient.
All peripheral maps are tracked. -/
noncomputable section
namespace KnotGeometry.CutMeridionalFilling
open Set GlobalFraming FramingCoordinates
open ActualFillingInteriors
open scoped Manifold ContDiff

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

variable (U : Set Torus)

def embeddedRemoved : Set BidiskBoundary := leftEmbedding '' U

theorem meridional_avoids (hU : U⊆tubeInterior) (b : Boundary) :
    meridional b∉U := by
  intro h
  have hh := hU h
  change ‖b.2.val‖<1 at hh
  rw [circleNorm] at hh
  exact (lt_irrefl _) hh

theorem left_off (x : Cut U) : leftEmbedding x.val∉embeddedRemoved U := by
  rintro ⟨y,hy,he⟩
  exact x.property ((leftEmbedding_injective he) ▸ hy)

theorem right_off (hU : U⊆tubeInterior) (x : Torus) :
    rightEmbedding x∉embeddedRemoved U := by
  rintro ⟨y,hy,he⟩
  have hn := congrArg (fun z : BidiskBoundary => ‖z.val.1‖) he
  change ‖y.1.val‖=‖x.2.val‖ at hn
  rw [circleNorm] at hn
  have hh := hU hy
  change ‖y.1.val‖<1 at hh
  rw [hn] at hh
  exact (lt_irrefl _) hh

abbrev QCut (hu : ∀ b,meridional b∉U) :=
  Glued (oldRedCut U hu) fillingInclusion

def leftCut (x : Cut U) : Cut (embeddedRemoved U) :=
  ⟨leftEmbedding x.val,left_off U x⟩

def rightCut (hU : U⊆tubeInterior) (x : Torus) : Cut (embeddedRemoved U) :=
  ⟨rightEmbedding x,right_off U hU x⟩

variable (hU : U⊆tubeInterior)

def cutMap (hu : ∀ b,meridional b∉U) : QCut U hu → Cut (embeddedRemoved U) :=
  Quot.lift (Sum.elim (leftCut U) (rightCut U hU)) (by
    intro x y he
    cases he with
    | join b => exact Subtype.ext rfl)

theorem cutMap_continuous (hu : ∀ b,meridional b∉U) :
    Continuous (cutMap U hU hu) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨(continuous_leftEmbedding.comp continuous_subtype_val).subtype_mk _,
      continuous_rightEmbedding.subtype_mk _⟩)

theorem cut_seam (hu : ∀ b,meridional b∉U) (x : Cut U) (y : Torus)
    (h : leftEmbedding x.val=rightEmbedding y) :
    Quot.mk (Seam (oldRedCut U hu) fillingInclusion) (.inl x)=
      Quot.mk (Seam (oldRedCut U hu) fillingInclusion) (.inr y) := by
  let c : Boundary := (x.val.2,y.2)
  have hx : x=oldRedCut U hu c := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : BidiskBoundary => z.val.1) h)
    · rfl
  have hy : y=fillingInclusion c := by
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : BidiskBoundary => z.val.2) h).symm
    · rfl
  rw [hx,hy]
  exact Quot.sound (Seam.join c)

theorem cutMap_injective (hu : ∀ b,meridional b∉U) :
    Function.Injective (cutMap U hU hu) := by
  intro a b
  refine Quot.inductionOn a (fun x => ?_)
  refine Quot.inductionOn b (fun y => ?_)
  intro h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have he : x=y := Subtype.ext (leftEmbedding_injective (congrArg Subtype.val h))
      rw [he]
    | inr y => exact cut_seam U hu x y (congrArg Subtype.val h)
  | inr x =>
    cases y with
    | inl y => exact (cut_seam U hu y x (congrArg Subtype.val h).symm).symm
    | inr y =>
      have he := rightEmbedding_injective (congrArg Subtype.val h)
      rw [he]

theorem cutMap_surjective (hu : ∀ b,meridional b∉U) :
    Function.Surjective (cutMap U hU hu) := by
  intro p
  obtain ⟨q,hq⟩ := toBidisk_surjective p.val
  revert hq
  refine Quot.inductionOn q ?_
  intro x h
  cases x with
  | inl x =>
    have he : leftEmbedding x=p.val := h
    have hx : x∉U := fun hx => p.property ⟨x,hx,he⟩
    exact ⟨Quot.mk _ (.inl ⟨x,hx⟩),Subtype.ext he⟩
  | inr x => exact ⟨Quot.mk _ (.inr x),Subtype.ext h⟩

/-- Meridional restoration of the red filling leaves precisely the
actual cut complement in the standard sphere model. -/
def cutHomeoBidisk (hopen : IsOpen U) (hu : ∀ b,meridional b∉U) :
    QCut U hu ≃ₜ Cut (embeddedRemoved U) := by
  letI : CompactSpace (Cut U) := isCompact_iff_compactSpace.mp hopen.isClosed_compl.isCompact
  exact (Equiv.ofBijective (cutMap U hU hu)
    ⟨cutMap_injective U hU hu,cutMap_surjective U hU hu⟩).toHomeomorphOfContinuousClosed
      (cutMap_continuous U hU hu) (cutMap_continuous U hU hu).isClosedMap

theorem cutHomeo_left (hopen : IsOpen U) (hu : ∀ b,meridional b∉U) (x : Cut U) :
    (cutHomeoBidisk U hU hopen hu (Quot.mk _ (.inl x))).val=leftEmbedding x.val := rfl
theorem cutHomeo_right (hopen : IsOpen U) (hu : ∀ b,meridional b∉U) (x : Torus) :
    (cutHomeoBidisk U hU hopen hu (Quot.mk _ (.inr x))).val=rightEmbedding x := rfl

include hU in
theorem embeddedRemoved_open (hopen : IsOpen U) : IsOpen (embeddedRemoved U) := by
  let h := TorusSeamAtlas.boundarySwap.toHomeomorph
  let f : Inner → BidiskBoundary := meridionalBidisk ∘ leftInner h
  have hf : IsOpenMap f := meridionalBidisk.isOpenMap.comp (leftInner_openMap h)
  have he : embeddedRemoved U=f '' (Subtype.val ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hU hx⟩,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
  rw [he]
  exact hf _ (hopen.preimage continuous_subtype_val)

/-- Transport an embedded tube whose entire image lies strictly in
the red exterior interior into the actual restored bidisk sphere. -/
def restoredTube (T : Torus → Torus) (hc : Continuous T) (hi : Function.Injective T)
    (ho : IsOpen (T '' tubeInterior)) (hb : ∀ x,T x∈tubeInterior) :
    FramedTubes BidiskBoundary Unit where
  tube := fun _ => leftEmbedding ∘ T
  continuous_tube := fun _ => continuous_leftEmbedding.comp hc
  injective_tube := fun _ => leftEmbedding_injective.comp hi
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen ((leftEmbedding ∘ T) '' tubeInterior)
    rw [Set.image_comp]
    exact embeddedRemoved_open (T '' tubeInterior) (by rintro _ ⟨x,_,rfl⟩; exact hb x) ho

theorem restoredTube_removed (T : Torus → Torus) (hc : Continuous T)
    (hi : Function.Injective T) (ho : IsOpen (T '' tubeInterior))
    (hb : ∀ x,T x∈tubeInterior) :
    (restoredTube T hc hi ho hb).removed=embeddedRemoved (T '' tubeInterior) := by
  ext p
  rw [FramedTubes.mem_removed]
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    exact ⟨T x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨(),x,hx,rfl⟩

#print axioms cutMap_continuous
#print axioms cut_seam
#print axioms cutMap_injective
#print axioms cutMap_surjective
#print axioms cutHomeoBidisk
#print axioms cutHomeo_left
#print axioms embeddedRemoved_open
#print axioms restoredTube
#print axioms restoredTube_removed
end KnotGeometry.CutMeridionalFilling
