import KnotGeometry.ActualSourceFraming
import KnotGeometry.RelativeFramingTransport

/-! The two-component source filling is the actual surgery quotient
of disjoint embedded tubes in the sphere. The exterior identification
uses the actual spherical red tube, not a diagrammatic definition.
The black tube has the chosen integral normalization and explicitly
reversed normal-disk orientation. Its image, core and removed
interior are independent of the integer normalization. -/
noncomputable section
namespace KnotGeometry.ActualRedPair
open Set FramedTubes FramingCoordinates FramingOrientation
open GlobalFraming BoundaryDegree ActualSourceFraming
open BlackSourceTube SphericalRedTube RedExteriorIdentification
open PolygonCycle
open GraphMeridian (BlackDomain)

variable {R : Radii} (D : Data R)

def normalization (l : ℤ) : Torus ≃ₜ Torus :=
  meridianReverse.trans (rotation (-l))

theorem normalization_interior (l : ℤ) :
    normalization l '' tubeInterior=tubeInterior := by
  change (rotation (-l) ∘ meridianReverse) '' tubeInterior=tubeInterior
  rw [Set.image_comp,reverse_interior,rotation_interior]

theorem normalization_core (l : ℤ) (w : Circle) :
    normalization l (zeroDisk,w)=(zeroDisk,w) := by
  change rotation (-l) (meridianReverse (zeroDisk,w))=_
  rw [reverse_core,rotation_core]

theorem normalization_boundary (l : ℤ) (b : Boundary) :
    normalization l (fillingInclusion b)=
      fillingInclusion (angularReframe (-l) (reverseAngular b)) := by
  change rotation (-l) (meridianReverse (fillingInclusion b))=_
  rw [reverseAngular_boundary,angularReframe_boundary]

def blackMap (l : ℤ) : Torus → Sphere3 := sourceTube D.ρ ∘ normalization l

theorem blackMap_continuous (l : ℤ) : Continuous (blackMap D l) :=
  (sourceTube_continuous D.ρ).comp (normalization l).continuous
theorem blackMap_injective (l : ℤ) : Function.Injective (blackMap D l) :=
  (sourceSphere_injective.comp D.inj).comp (normalization l).injective

theorem blackMap_image (l : ℤ) :
    blackMap D l '' tubeInterior=sourceTube D.ρ '' tubeInterior := by
  rw [blackMap,Set.image_comp,normalization_interior]

theorem blackMap_first_lt (l : ℤ) (x : Torus) :
    ‖(blackMap D l x).val.1‖<R.r := D.bound _

theorem blackMap_core (l : ℤ) (w : Circle) :
    blackMap D l (zeroDisk,w)=blackSphere ((domainHomeo _).symm w) := by
  unfold blackMap
  rw [Function.comp_apply,normalization_core,sourceTube_core]

theorem redMap_first_ge (x : Torus) :
    R.r≤‖((plusTube R).tube () x).val.1‖ :=
  red_first_ge (R := R) (rotation 1 x)

abbrev Components := Unit ⊕ Unit

def pair (l : ℤ) : FramedTubes Sphere3 Components where
  tube := Sum.elim (fun _ => (plusTube R).tube ()) (fun _ => blackMap D l)
  continuous_tube := by
    intro i
    cases i
    · exact (plusTube R).continuous_tube ()
    · exact blackMap_continuous D l
  injective_tube := by
    intro i
    cases i
    · exact (plusTube R).injective_tube ()
    · exact blackMap_injective D l
  component_of_eq := by
    intro i j x y he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
      | inr j =>
        exfalso
        change (plusTube R).tube () x=blackMap D l y at he
        have h := redMap_first_ge (R := R) x
        rw [he] at h
        exact (not_le_of_gt (blackMap_first_lt D l y)) h
    | inr i =>
      cases j with
      | inl j =>
        exfalso
        change blackMap D l x=(plusTube R).tube () y at he
        have h := redMap_first_ge (R := R) y
        rw [← he] at h
        exact (not_le_of_gt (blackMap_first_lt D l x)) h
      | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)
  interior_open := by
    intro i
    cases i
    · exact (plusTube R).interior_open ()
    · change IsOpen (blackMap D l '' tubeInterior)
      rw [blackMap_image]
      exact D.open_interior

theorem pair_removed (l : ℤ) (p : Sphere3) :
    p∈(pair D l).removed ↔ p∈(plusTube R).removed ∨ p∈sourceTube D.ρ '' tubeInterior := by
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    cases i with
    | inl i =>
      left
      exact (mem_removed _ _).mpr ⟨(),t,ht,he⟩
    | inr i =>
      right
      rw [← blackMap_image D l]
      exact ⟨t,ht,he⟩
  · rintro (hp|hp)
    · obtain ⟨i,t,ht,he⟩ := (mem_removed _ _).mp hp
      exact ⟨Sum.inl (),t,ht,he⟩
    · rw [← blackMap_image D l] at hp
      obtain ⟨t,ht,he⟩ := hp
      exact ⟨Sum.inr (),t,ht,he⟩

/-- On the red exterior the actual deleted black-tube set is exactly
the independently defined image of the embedded black tube in its
solid-torus coordinates. -/
theorem exterior_removed (p : Exterior (plusTube R)) :
    plusExterior R p∈U D ↔ p.val∈sourceTube D.ρ '' tubeInterior := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,?_⟩
    have hh := (plusExterior R).injective he
    exact congrArg Subtype.val hh
  · rintro ⟨x,hx,he⟩
    refine ⟨x,hx,?_⟩
    change plusExterior R ⟨sourceTube D.ρ x,_⟩=plusExterior R p
    exact congrArg (plusExterior R) (Subtype.ext he)

def toRedExterior (l : ℤ) (p : Exterior (pair D l)) : Exterior (plusTube R) :=
  ⟨p.val, by
    intro hp
    exact p.property ((pair_removed D l p.val).mpr (Or.inl hp))⟩

def sourceExteriorMap (l : ℤ) (p : Exterior (pair D l)) : Cut (U D) :=
  ⟨plusExterior R (toRedExterior D l p), by
    intro hp
    have h := (exterior_removed D (toRedExterior D l p)).mp hp
    exact p.property ((pair_removed D l p.val).mpr (Or.inr h))⟩

def sourceExteriorInv (l : ℤ) (x : Cut (U D)) : Exterior (pair D l) :=
  ⟨((plusExterior R).symm x.val).val, by
    intro h
    rcases (pair_removed D l _).mp h with h|h
    · exact ((plusExterior R).symm x.val).property h
    · have he := (exterior_removed D ((plusExterior R).symm x.val)).mpr h
      rw [Homeomorph.apply_symm_apply] at he
      exact x.property he⟩

def sourceExterior (l : ℤ) : Exterior (pair D l) ≃ₜ Cut (U D) := by
  refine { toFun := sourceExteriorMap D l
           invFun := sourceExteriorInv D l
           left_inv := ?_
           right_inv := ?_
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · intro p
    apply Subtype.ext
    change ((plusExterior R).symm (plusExterior R (toRedExterior D l p))).val=p.val
    rw [Homeomorph.symm_apply_apply]
    rfl
  · intro x
    apply Subtype.ext
    change plusExterior R (toRedExterior D l (sourceExteriorInv D l x))=x.val
    have h : toRedExterior D l (sourceExteriorInv D l x)=(plusExterior R).symm x.val :=
      Subtype.ext rfl
    rw [h,Homeomorph.apply_symm_apply]
  · have hc : Continuous (toRedExterior D l) :=
      continuous_subtype_val.subtype_mk _
    exact ((plusExterior R).continuous.comp hc).subtype_mk _
  · exact (continuous_subtype_val.comp
      ((plusExterior R).symm.continuous.comp continuous_subtype_val)).subtype_mk _

def swap (b : Boundary) : Boundary := (b.2,b.1)

def blackAttach (l : ℤ) : Boundary → Cut (U D) :=
  normalizedBoundary D l ∘ swap

def redAttach : Boundary → Cut (U D) := plusCut (U D) (plusAvoid (U D) (red_avoids D))

theorem source_red_seam (l : ℤ) (b : Boundary) :
    sourceExterior D l ((pair D l).surgeryAttach (Sum.inl (),b))=
      redAttach D (boundaryChange b) := by
  apply Subtype.ext
  exact exterior_seam R ((),b)

theorem source_black_seam (l : ℤ) (b : Boundary) :
    sourceExterior D l ((pair D l).surgeryAttach (Sum.inr (),b))=
      blackAttach D l b := by
  apply Subtype.ext
  change plusExterior R ⟨sourceTube D.ρ (normalization l (fillingInclusion (swap b))),_⟩=
    (normalizedBoundary D l (swap b)).val
  have he := normalization_boundary l (swap b)
  apply congrArg (plusExterior R)
  apply Subtype.ext
  exact congrArg (sourceTube D.ρ) he

def pairPort : Port Components ≃ Boundary ⊕ Boundary where
  toFun b := match b.1 with
    | .inl _ => .inl (boundaryChange b.2)
    | .inr _ => .inr b.2
  invFun b := match b with
    | .inl b => (.inl (),boundaryChange b)
    | .inr b => (.inr (),b)
  left_inv := by
    rintro ⟨i,b⟩
    cases i with
    | inl i => cases i; exact Prod.ext rfl (boundaryChange_involutive b)
    | inr i => cases i; rfl
  right_inv := by
    intro b
    cases b with
    | inl b => exact congrArg Sum.inl (boundaryChange_involutive b)
    | inr b => rfl

def pairPieces : Piece Components ≃ₜ Torus ⊕ Torus where
  toFun t := match t.1 with
    | .inl _ => .inl (fillingChange t.2)
    | .inr _ => .inr t.2
  invFun t := match t with
    | .inl x => ⟨.inl (),fillingChange.symm x⟩
    | .inr x => ⟨.inr (),x⟩
  left_inv := by
    rintro ⟨i,t⟩
    cases i with
    | inl i =>
      cases i
      exact congrArg (fun x : Torus => (⟨Sum.inl (),x⟩ : Piece Components))
        (fillingChange.symm_apply_apply t)
    | inr i => cases i; rfl
  right_inv := by
    intro t
    cases t with
    | inl t => exact congrArg Sum.inl (fillingChange.apply_symm_apply t)
    | inr t => rfl
  continuous_toFun := by
    apply continuous_sigma
    intro i
    cases i
    · exact continuous_inl.comp fillingChange.continuous
    · exact continuous_inr
  continuous_invFun := by
    apply continuous_sum_dom.mpr
    constructor
    · change Continuous (fun x : Torus => (⟨Sum.inl (),fillingChange.symm x⟩ : Piece Components))
      exact (show Continuous (fun x : Torus => (⟨Sum.inl (),x⟩ : Piece Components)) from continuous_sigmaMk (σ := fun _ : Components => Torus) (i := Sum.inl ())).comp fillingChange.symm.continuous
    · change Continuous (fun x : Torus => (⟨Sum.inr (),x⟩ : Piece Components))
      exact continuous_sigmaMk (σ := fun _ : Components => Torus) (i := Sum.inr ())

theorem pair_piece_seam (b : Port Components) :
    pairPieces (pieceInclusion b)=bothInclusions fillingInclusion (pairPort b) := by
  rcases b with ⟨i,b⟩
  cases i with
  | inl i => exact congrArg Sum.inl (fillingChange_boundary b)
  | inr i => rfl

abbrev SourceQuotient (l : ℤ) :=
  Glued (Sum.elim (redAttach D) (blackAttach D l)) (bothInclusions fillingInclusion)

/-- The simultaneous two-component surgery of the actual source is
the quotient to which the supported checker blow-down applies. -/
def sourcePairFilling (l : ℤ) : Filled (pair D l) ≃ₜ SourceQuotient D l := by
  apply changeGluingBoth _ _ _ _ (sourceExterior D l) pairPieces pairPort
  · rintro ⟨i,b⟩
    cases i with
    | inl i => cases i; exact source_red_seam D l b
    | inr i => cases i; exact source_black_seam D l b
  · exact pair_piece_seam

#print axioms normalization_interior
#print axioms normalization_core
#print axioms normalization_boundary
#print axioms blackMap_core
#print axioms pair
#print axioms pair_removed
#print axioms exterior_removed
#print axioms sourceExterior
#print axioms source_red_seam
#print axioms source_black_seam
#print axioms pairPieces
#print axioms sourcePairFilling
end KnotGeometry.ActualRedPair
