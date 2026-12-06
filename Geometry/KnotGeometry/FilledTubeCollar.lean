import KnotGeometry.EmbeddedMeridianCancellation
import KnotGeometry.ClosedSeam

/-! An actual tubular neighborhood of the new filling core, including
an exterior collar of the attached torus. Begin with a larger embedded
solid torus Q and perform ordinary surgery on its smaller concentric
core tube. The existing relative local gluing theorem and the exact
core-filling homeomorphism identify the new solid torus, with exchanged
outer boundary coordinates. The new tube is an actual embedding in
the surgery quotient, with open interior. This provides a collar of
the filling-meridian disk; a source-specific band chart must still
be matched to that collar. -/
noncomputable section
namespace KnotGeometry.FilledTubeCollar
open Set FramedTubes LocalTubeCancellation CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (Q : FramedTubes X Unit)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)

theorem inside (i : Unit) (t : Torus) : (coreTube r hr hr').tube i t∈tubeInterior := by
  cases i
  change ‖(scaledDisk r hr hr' t.1).val‖<1
  rw [scaledDisk_norm]
  exact (show r*‖t.1.val‖≤r by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (diskNorm t.1) hr.le).trans_lt hr'

def source : FramedTubes X Unit :=
  nestedTube Q (coreTube r hr hr') (inside r hr hr')

abbrev First := Filled (source Q r hr hr')

def emptyExterior :
    Exterior (source Q r hr hr') ≃ₜ
      Both Q (coreTube r hr hr') (inside r hr hr') (∅ : Set X) :=
  DisjointPairFilling.cutEq (Set.union_empty _).symm

theorem empty_seam (b : Port Unit) :
    emptyExterior Q r hr hr' ((source Q r hr hr').surgeryAttach b)=
      sourceAttach Q (coreTube r hr hr') (inside r hr hr') ∅ (fun _ => by simp) b := by
  apply Subtype.ext
  exact DisjointPairFilling.cutEq_val _ _

def separate :
    First Q r hr hr' ≃ₜ
      Glued (outerAttach Q (∅ : Set X) (fun _ => by simp))
        (innerBoundary (coreTube r hr hr') (inside r hr hr')) :=
  (changeGluingBetween _ _ _ (emptyExterior Q r hr hr') (empty_seam Q r hr hr')).trans
    (splitLocal Q (coreTube r hr hr') (inside r hr hr') ∅ (fun _ => by simp) isOpen_empty)

theorem inner_boundary (b : Boundary) :
    innerBoundary (coreTube r hr hr') (inside r hr hr') b=outerClass r hr hr' b := by
  unfold innerBoundary outerClass
  congr 1

def swappedAttach (b : Boundary) : Torus := fillingInclusion (swap b)

abbrev Model := Glued (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach

theorem outer_seam (b : Boundary) :
    coreFilled r hr hr' (innerBoundary (coreTube r hr hr') (inside r hr hr') b)=swappedAttach b := by
  rw [inner_boundary]
  exact coreFilled_outer r hr hr' b

def model : First Q r hr hr' ≃ₜ Model Q :=
  (separate Q r hr hr').trans
    (changeGluingBoth (outerAttach Q (∅ : Set X) (fun _ => by simp))
      (innerBoundary (coreTube r hr hr') (inside r hr hr'))
      (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach
      (Homeomorph.refl (Outer Q (∅ : Set X))) (coreFilled r hr hr')
      (Equiv.refl Boundary) (fun _ => rfl) (outer_seam r hr hr'))

def left (x : Outer Q (∅ : Set X)) : Model Q := Quot.mk _ (.inl x)
def right (t : Torus) : Model Q := Quot.mk _ (.inr t)

theorem left_attach_injective :
    Function.Injective (outerAttach Q (∅ : Set X) (fun _ => by simp)) := by
  intro b c h
  have he := Q.injective_tube () (congrArg Subtype.val h)
  exact GlobalFraming.fillingInclusion_injective he

theorem right_attach_injective : Function.Injective swappedAttach := by
  intro b c h
  have he := GlobalFraming.fillingInclusion_injective h
  exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)

theorem right_injective : Function.Injective (right Q) := by
  intro a b h
  exact DetourDisk.right_exact _ _ (left_attach_injective Q) right_attach_injective h

theorem left_continuous : Continuous (left Q) :=
  continuous_quot_mk.comp continuous_inl
theorem right_continuous : Continuous (right Q) :=
  continuous_quot_mk.comp continuous_inr

theorem right_interior_preimage :
    (Quot.mk (Seam (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach)) ⁻¹'
      (right Q '' tubeInterior)=Sum.inr '' tubeInterior := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨t,ht,he⟩
      have hh := DetourDisk.cross_exact _ _ (left_attach_injective Q) right_attach_injective he.symm
      obtain ⟨b,_,hb⟩ := hh
      change ‖t.1.val‖<1 at ht
      rw [← hb] at ht
      change ‖b.2.val‖<1 at ht
      rw [circleNorm] at ht
      exact (lt_irrefl _ ht).elim
    · rintro ⟨t,ht,he⟩
      cases he
  | inr x =>
    constructor
    · rintro ⟨t,ht,he⟩
      have hh := right_injective Q he
      exact ⟨t,ht,congrArg Sum.inr hh⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,congrArg (Quot.mk _) he⟩

theorem right_interior_open : IsOpen (right Q '' tubeInterior) := by
  apply (isQuotientMap_quot_mk :
    Topology.IsQuotientMap (Quot.mk (Seam (outerAttach Q (∅ : Set X) (fun _ => by simp))
      swappedAttach))).isOpen_preimage.mp
  rw [right_interior_preimage]
  have ho : IsOpen tubeInterior := isOpen_lt
    ((continuous_subtype_val.comp (continuous_fst : Continuous (Prod.fst : Torus → Disk))).norm)
    (continuous_const : Continuous (fun _ : Torus => (1:ℝ)))
  exact (Topology.IsOpenEmbedding.inr :
    Topology.IsOpenEmbedding (Sum.inr : Outer Q (∅ : Set X) → Outer Q (∅ : Set X) ⊕ Torus)).isOpenMap _ ho

/-- Actual enlarged new tube in the independently defined ordinary
surgery quotient of the inner source tube. -/
def collar : FramedTubes (First Q r hr hr') Unit where
  tube := fun _ => (model Q r hr hr').symm ∘ right Q
  continuous_tube := fun _ => (model Q r hr hr').symm.continuous.comp (right_continuous Q)
  injective_tube := fun _ => (model Q r hr hr').symm.injective.comp (right_injective Q)
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen (((model Q r hr hr').symm ∘ right Q) '' tubeInterior)
    rw [Set.image_comp]
    exact (model Q r hr hr').symm.isOpenMap _ (right_interior_open Q)

theorem model_collar (t : Torus) :
    model Q r hr hr' ((collar Q r hr hr').tube () t)=right Q t :=
  (model Q r hr hr').apply_symm_apply _

theorem model_filler (t : Torus) :
    model Q r hr hr' (Quot.mk _ (.inr (⟨(),t⟩ : Piece Unit)))=
      right Q (coreMap r hr hr' t) := rfl

theorem collar_filler (t : Torus) :
    (collar Q r hr hr').tube () (coreMap r hr hr' t)=
      Quot.mk _ (.inr (⟨(),t⟩ : Piece Unit)) := by
  apply (model Q r hr hr').injective
  rw [model_collar,model_filler]

def exteriorPoint (x : Exterior Q) : Exterior (source Q r hr hr') :=
  ⟨x.val,fun h => x.property (nested_removed_subset Q (coreTube r hr hr') (inside r hr hr') h)⟩

def outerPoint (x : Exterior Q) : Outer Q (∅ : Set X) :=
  ⟨x.val,by simpa using x.property⟩

theorem model_exterior (x : Exterior Q) :
    model Q r hr hr' (Quot.mk _ (.inl (exteriorPoint Q r hr hr' x)))=
      left Q (outerPoint Q x) := by
  have he : emptyExterior Q r hr hr' (exteriorPoint Q r hr hr' x)=
      outerMap Q (coreTube r hr hr') (inside r hr hr') ∅ (outerPoint Q x) := by
    apply Subtype.ext
    exact DisjointPairFilling.cutEq_val _ _
  have hh : (exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
      (fun _ => by simp) isOpen_empty).symm
      (emptyExterior Q r hr hr' (exteriorPoint Q r hr hr' x))=
        Quot.mk _ (.inl (outerPoint Q x)) := by
    apply (exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
      (fun _ => by simp) isOpen_empty).injective
    rw [Homeomorph.apply_symm_apply,exteriorJoin_outer]
    exact he
  change (changeGluingBoth (outerAttach Q (∅ : Set X) (fun _ => by simp))
    (innerBoundary (coreTube r hr hr') (inside r hr hr'))
    (outerAttach Q (∅ : Set X) (fun _ => by simp)) swappedAttach
    (Homeomorph.refl (Outer Q (∅ : Set X))) (coreFilled r hr hr')
    (Equiv.refl Boundary) (fun _ => rfl) (outer_seam r hr hr'))
      (NestedGluing.assoc (outerAttach Q (∅ : Set X) (fun _ => by simp))
        (innerAttach (coreTube r hr hr') (inside r hr hr'))
        (coreTube r hr hr').surgeryAttach pieceInclusion
        (Quot.mk _ (.inl ((exteriorJoin Q (coreTube r hr hr') (inside r hr hr') ∅
          (fun _ => by simp) isOpen_empty).symm
          (emptyExterior Q r hr hr' (exteriorPoint Q r hr hr' x))))))=_
  rw [hh]
  rfl

theorem collar_outer (b : Boundary) :
    (collar Q r hr hr').tube () (swappedAttach b)=
      Quot.mk _ (.inl (exteriorPoint Q r hr hr' (Q.originalAttach ((),b)))) := by
  apply (model Q r hr hr').injective
  rw [model_collar,model_exterior]
  have he : outerPoint Q (Q.originalAttach ((),b))=
      outerAttach Q (∅ : Set X) (fun _ => by simp) b := by
    apply Subtype.ext
    rfl
  rw [he]
  exact (Quot.sound (Seam.join b)).symm

#print axioms inside
#print axioms source
#print axioms separate
#print axioms model
#print axioms right_interior_preimage
#print axioms right_interior_open
#print axioms collar
#print axioms model_filler
#print axioms collar_filler
#print axioms model_exterior
#print axioms collar_outer
end KnotGeometry.FilledTubeCollar
