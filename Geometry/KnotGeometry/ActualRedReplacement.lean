import KnotGeometry.ActualRedPair
import KnotGeometry.CutMeridionalFilling
import KnotGeometry.SequentialGluing

/-! The supported red replacement on the actual source with its
actual black tube. Restore the red meridian and identify the remaining
black exterior in the bidisk sphere; then perform the surviving black
surgery. The two simultaneous source fillings are identified with
that single actual target tube filling, with the attaching slope
transported. The only input to the numerical coefficient calculation
is the reciprocal red-core phase formula (proved separately).
This does not assert equality with the independently drawn output
diagram or its uniform parameter-box realization. -/
noncomputable section
namespace KnotGeometry.ActualRedReplacement
open Set FramedTubes FramingCoordinates GlobalFraming
open ActualSourceFraming ActualRedPair SourceCheckerMatch
open RelativeFramingTransport RelativeExteriorConjugation
open LocalizedSurgeryTwist CutMeridionalFilling SequentialGluing
open BlackSourceTube RedExteriorIdentification SphericalRedTube PolygonCycle
open GraphMeridian (BlackDomain)
open BoundaryDegree FramingOrientation

variable (N : Match) (D : Data N.R)

theorem replacement_interior (x : Torus) (hx : x∈tubeInterior) :
    replacement N x∈tubeInterior := by
  by_contra hn
  have he : ‖(replacement N x).1.val‖=1 :=
    le_antisymm (diskNorm (replacement N x).1) (le_of_not_gt hn)
  let b : Boundary := ((replacement N x).2,circleOf _ he)
  have hb : meridional b=replacement N x := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · rfl
  let c := (seamChange N.M.correction).symm b
  have hc := replacement_seam N c
  rw [show seamChange N.M.correction c=b from (seamChange N.M.correction).apply_symm_apply b,hb] at hc
  have hx' := (replacement N).injective hc
  rw [← hx'] at hx
  have hplus : plusOne c=meridional (c.1,c.1*c.2) := plus_as_meridional c.1 c.2
  rw [hplus] at hx
  change ‖(c.1*c.2 : Circle).val‖<1 at hx
  rw [circleNorm] at hx
  exact (lt_irrefl _) hx

def newRemoved : Set Torus := movedSet (replacement N) (U D)

theorem newRemoved_open : IsOpen (newRemoved N D) :=
  (T_open D).preimage (replacement N).symm.continuous

theorem newRemoved_interior : newRemoved N D⊆tubeInterior := by
  rw [newRemoved,movedSet_eq_image]
  rintro _ ⟨x,⟨t,_,rfl⟩,rfl⟩
  exact replacement_interior N _ (T_first_lt D t)

def newTubeMap (l : ℤ) : Torus → Torus :=
  replacement N ∘ T D ∘ normalization l

theorem newTubeMap_continuous (l : ℤ) : Continuous (newTubeMap N D l) :=
  (replacement N).continuous.comp ((T_continuous D).comp (normalization l).continuous)
theorem newTubeMap_injective (l : ℤ) : Function.Injective (newTubeMap N D l) :=
  (replacement N).injective.comp ((T_injective D).comp (normalization l).injective)

theorem newTubeMap_image (l : ℤ) :
    newTubeMap N D l '' tubeInterior=newRemoved N D := by
  rw [newTubeMap,newRemoved,movedSet_eq_image,Set.image_comp,Set.image_comp,normalization_interior] <;> rfl

theorem newTubeMap_open (l : ℤ) : IsOpen (newTubeMap N D l '' tubeInterior) := by
  rw [newTubeMap_image]
  exact newRemoved_open N D

theorem newTubeMap_interior (l : ℤ) (x : Torus) :
    newTubeMap N D l x∈tubeInterior :=
  replacement_interior N _ (T_first_lt D _)

def targetTube (l : ℤ) : FramedTubes BidiskBoundary Unit :=
  restoredTube (newTubeMap N D l) (newTubeMap_continuous N D l)
    (newTubeMap_injective N D l) (newTubeMap_open N D l) (newTubeMap_interior N D l)

theorem target_removed (l : ℤ) :
    (targetTube N D l).removed=embeddedRemoved (newRemoved N D) := by
  unfold targetTube
  rw [restoredTube_removed,newTubeMap_image]

def cutEq {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A=B) : Cut A ≃ₜ Cut B := by
  subst B
  exact Homeomorph.refl _
theorem cutEq_value {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A=B) (x : Cut A) :
    (cutEq h x).val=x.val := by
  subst B
  rfl

abbrev NewComplement :=
  RelativeComplement (replacement N) N.M.correction (replacement_seam N) (U D) (red_avoids D)

def targetExterior (l : ℤ) : NewComplement N D ≃ₜ Exterior (targetTube N D l) :=
  (cutHomeoBidisk (newRemoved N D) (newRemoved_interior N D) (newRemoved_open N D)
    (meridional_avoids (newRemoved N D) (newRemoved_interior N D))).trans
      (cutEq (target_removed N D l).symm)

theorem target_boundary (l : ℤ) (b : Boundary) :
    targetExterior N D l (relativeBoundary (replacement N) N.M.correction
      (replacement_seam N) (U D) (red_avoids D) (normalizedBoundary D l) b)=
      (targetTube N D l).originalAttach ((),b) := by
  apply Subtype.ext
  unfold targetExterior
  rw [Homeomorph.trans_apply,cutEq_value]
  change leftEmbedding (replacement N (normalizedBoundary D l b).val)=
    leftEmbedding (newTubeMap N D l (fillingInclusion b))
  apply congrArg leftEmbedding
  apply congrArg (replacement N)
  change T D (fillingInclusion (angularReframe (-l) (reverseAngular b)))=
    T D (normalization l (fillingInclusion b))
  rw [normalization_boundary]

def portUnit : Boundary ≃ Port Unit where
  toFun b := ((),b)
  invFun b := b.2
  left_inv := fun _ => rfl
  right_inv := by rintro ⟨⟨⟩,b⟩; rfl

def sourceToTarget (l : ℤ) : Filled (pair D l) ≃ₜ Filled (targetTube N D l) := by
  let e := targetCut (replacement N) N.M.correction (replacement_seam N) (U D)
    (plusAvoid (U D) (red_avoids D))
  let f := fun b => cutHomeo (replacement N) (U D) (blackAttach D l b)
  refine (sourcePairFilling D l).trans ((sourceReplacementFilling N (U D)
    (plusAvoid (U D) (red_avoids D)) (blackAttach D l) fillingInclusion).trans
    ((stagedHomeo e fillingInclusion f fillingInclusion).trans ?_))
  apply changeGluingBoth _ _ _ _ (targetExterior N D l) FramedUnknot.pieceHomeo.symm portUnit
  · intro b
    change targetExterior N D l (relativeBoundary (replacement N) N.M.correction
      (replacement_seam N) (U D) (red_avoids D) (normalizedBoundary D l) (swap b))=
      (targetTube N D l).originalAttach ((),swap b)
    exact target_boundary N D l (swap b)
  · intro b
    rfl

theorem source_core_range :
    range (fun w : Circle => T D (zeroDisk,w))=sourceTorus N.R N.inside := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨(domainHomeo _).symm w,?_⟩
    apply congrArg (plusExterior N.R)
    apply Subtype.ext
    exact (sourceTube_core D.ρ w).symm
  · rintro ⟨p,rfl⟩
    refine ⟨domainHomeo _ p,?_⟩
    apply congrArg (plusExterior N.R)
    apply Subtype.ext
    change sourceTube D.ρ (zeroDisk,domainHomeo _ p)=blackSphere p
    rw [sourceTube_core,Homeomorph.symm_apply_apply]

/-- The actual target tube core is precisely the relative checker
replacement in the restored sphere, with the complete original
complementary angular region retained. -/
theorem target_core_range (l : ℤ) :
    range (fun w : Circle => (targetTube N D l).tube () (zeroDisk,w))=
      leftEmbedding '' (inserted N∪remainder N) := by
  rw [← relative_replacement N,← source_core_range N D]
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨replacement N (T D (zeroDisk,w)),⟨T D (zeroDisk,w),⟨w,rfl⟩,rfl⟩,?_⟩
    change leftEmbedding (replacement N (T D (zeroDisk,w)))=
      leftEmbedding (replacement N (T D (normalization l (zeroDisk,w))))
    rw [normalization_core]
  · rintro ⟨_,⟨_,⟨w,rfl⟩,rfl⟩,rfl⟩
    refine ⟨w,?_⟩
    change leftEmbedding (replacement N (T D (normalization l (zeroDisk,w))))=_
    rw [normalization_core]

/-- Complete source and target character data for the actual
two-component filling comparison, conditional only on the separately
calculated reciprocal core formula. -/
theorem actual_character_transport (a : Circle → ℝ) (ha : Continuous a)
    (h : ∀ w,CompactBlackCharacter.extended (redPoint w)=w*unitExp (a w)) :
    ∃ l : ℤ,
      Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0) ∧
      ∃ G : Exterior (targetTube N D l) → Circle,Continuous G ∧
        Nonempty (BoundaryCharacter (fun b => G ((targetTube N D l).originalAttach ((),b))) 1 (-1)) := by
  obtain ⟨l,⟨red⟩,⟨black⟩,⟨other⟩⟩ := normalized_inputs D a ha h
  obtain ⟨G,hG,⟨c⟩⟩ := checker_transport N (U D) (red_avoids D)
    (normalizedCharacter D) (normalizedCharacter_continuous D)
    (normalizedBoundary D l) red black other
  let H := targetExterior N D l
  let F := G ∘ H.symm
  refine ⟨l,⟨black⟩,F,hG.comp H.symm.continuous,?_⟩
  have he : (fun b => F ((targetTube N D l).originalAttach ((),b)))=
      G ∘ relativeBoundary (replacement N) N.M.correction (replacement_seam N)
        (U D) (red_avoids D) (normalizedBoundary D l) := by
    funext b
    change G (H.symm ((targetTube N D l).originalAttach ((),b)))=_
    rw [← target_boundary N D l b]
    exact congrArg G (H.symm_apply_apply _)
  rw [he]
  exact ⟨c⟩

#print axioms replacement_interior
#print axioms newTubeMap_image
#print axioms targetTube
#print axioms target_removed
#print axioms targetExterior
#print axioms target_boundary
#print axioms sourceToTarget
#print axioms source_core_range
#print axioms target_core_range
#print axioms actual_character_transport
end KnotGeometry.ActualRedReplacement
