import KnotGeometry.SlabMoves
import Mathlib.Topology.Piecewise

/-! Extend a local motion in an actual compact embedded chart by the
identity. The chart and its open interior are independently specified.
No ambient isotopy extension theorem, nor existence of such a chart
around an arbitrary embedded surface, is assumed.

This is the relative extension step needed after constructing the
tame neighbourhood of the band–meridian detour disk. -/
noncomputable section
namespace KnotGeometry.RelativeChartMotion
open Set
open scoped Topology

variable {X K : Type*} [TopologicalSpace X] [T2Space X]
variable [TopologicalSpace K] [CompactSpace K]

structure Chart where
  map : K → X
  continuous_map : Continuous map
  injective_map : Function.Injective map
  inside : Set K
  open_image : IsOpen (map '' inside)

variable (C : Chart (X := X) (K := K))

def image : Set X := range C.map
def interiorImage : Set X := C.map '' C.inside

theorem image_closed : IsClosed (image C) :=
  (isCompact_range C.continuous_map).isClosed

def chartHomeo : K ≃ₜ ↥(image C) :=
  (Equiv.ofBijective (fun k : K => (⟨C.map k,⟨k,rfl⟩⟩ : ↥(image C)))
    ⟨fun _ _ h => C.injective_map (congrArg Subtype.val h),
     by rintro ⟨x,⟨k,rfl⟩⟩; exact ⟨k,rfl⟩⟩).toHomeomorphOfContinuousClosed
    (C.continuous_map.subtype_mk _) (C.continuous_map.subtype_mk _).isClosedMap

theorem chart_value (k : K) : (chartHomeo C k).val=C.map k := rfl

theorem image_boundary (x : ↥(image C))
    (h : x.val∉interiorImage C) : (chartHomeo C).symm x∉C.inside := by
  intro hi
  apply h
  refine ⟨(chartHomeo C).symm x,hi,?_⟩
  exact congrArg Subtype.val ((chartHomeo C).apply_symm_apply x)

variable (H : K ≃ₜ K)
variable (hH : ∀ k : K,k∉C.inside → H k=k)

include hH in
theorem inv_fixed (k : K) (hk : k∉C.inside) : H.symm k=k := by
  apply H.injective
  rw [Homeomorph.apply_symm_apply,hH k hk]

def localMap (x : ↥(image C)) : X := C.map (H ((chartHomeo C).symm x))

def extended (x : X) : X := by
  classical
  exact if h : x∈image C then localMap C H ⟨x,h⟩ else x

theorem extended_on (k : K) : extended C H (C.map k)=C.map (H k) := by
  unfold extended
  rw [dif_pos (show C.map k∈image C from ⟨k,rfl⟩)]
  change C.map (H ((chartHomeo C).symm (chartHomeo C k)))=_
  rw [Homeomorph.symm_apply_apply]

theorem extended_off (x : X) (hx : x∉image C) : extended C H x=x := dif_neg hx

include hH in
theorem extended_fixed (x : X) (hx : x∉interiorImage C) :
    extended C H x=x := by
  by_cases h : x∈image C
  · obtain ⟨k,rfl⟩ := h
    rw [extended_on,hH]
    intro hk
    exact hx ⟨k,hk,rfl⟩
  · exact extended_off C H x h

/-- A function continuous on a closed cover and compatible on overlap
is continuous. Used with the chart and the complement of its open interior. -/
theorem continuous_closed_cover {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A} (hs : IsClosed s) (ht : IsClosed t)
    (hu : s∪t=univ) {f : A → B} (h₁ : ContinuousOn f s) (h₂ : ContinuousOn f t) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro V hV
  have he : f ⁻¹' V=(f ⁻¹' V∩s)∪(f ⁻¹' V∩t) := by
    rw [← Set.inter_union_distrib_left,hu,Set.inter_univ]
  rw [he]
  obtain ⟨s',hs',he₁⟩ := continuousOn_iff_isClosed.mp h₁ V hV
  obtain ⟨t',ht',he₂⟩ := continuousOn_iff_isClosed.mp h₂ V hV
  rw [he₁,he₂]
  exact (hs'.inter hs).union (ht'.inter ht)

include hH in
theorem extended_continuous : Continuous (extended C H) := by
  have hcov : image C ∪ (interiorImage C)ᶜ=univ := by
    ext x
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases h : x∈interiorImage C
    · left
      obtain ⟨k,_,rfl⟩ := h
      exact ⟨k,rfl⟩
    · exact Or.inr h
  apply continuous_closed_cover (image_closed C) C.open_image.isClosed_compl hcov
  · rw [continuousOn_iff_continuous_restrict]
    have he : (image C).restrict (extended C H)=localMap C H := by
      funext x
      change extended C H x.val=localMap C H x
      unfold extended
      rw [dif_pos x.property]
    rw [he]
    exact C.continuous_map.comp (H.continuous.comp (chartHomeo C).symm.continuous)
  · apply continuous_id.continuousOn.congr
    intro x hx
    exact extended_fixed C H hH x hx

theorem extended_inverse (x : X) : extended C H.symm (extended C H x)=x := by
  by_cases hx : x∈image C
  · obtain ⟨k,rfl⟩ := hx
    rw [extended_on,extended_on,Homeomorph.symm_apply_apply]
  · rw [extended_off C H x hx,extended_off C H.symm x hx]

def ambient : X ≃ₜ X where
  toFun := extended C H
  invFun := extended C H.symm
  left_inv := extended_inverse C H
  right_inv := extended_inverse C H.symm
  continuous_toFun := extended_continuous C H hH
  continuous_invFun := extended_continuous C H.symm (inv_fixed C H hH)

theorem ambient_on (k : K) : ambient C H hH (C.map k)=C.map (H k) :=
  extended_on C H k

theorem ambient_fixed (x : X) (hx : x∉interiorImage C) :
    ambient C H hH x=x := extended_fixed C H hH x hx

section Family
variable {T : Type*} [TopologicalSpace T]
variable (M : T → K ≃ₜ K) (hm : ∀ t k,k∉C.inside → M t k=k)
variable (hc : Continuous (fun p : T × K => M p.1 p.2))

include hm hc in
theorem ambient_joint :
    Continuous (fun p : T × X => ambient C (M p.1) (hm p.1) p.2) := by
  let s : Set (T × X) := Prod.snd ⁻¹' image C
  let t : Set (T × X) := Prod.snd ⁻¹' (interiorImage C)ᶜ
  have hs : IsClosed s := (image_closed C).preimage continuous_snd
  have ht : IsClosed t := C.open_image.isClosed_compl.preimage continuous_snd
  have hu : s∪t=univ := by
    ext p
    change (p.2∈image C ∨ p.2∉interiorImage C)↔True
    constructor
    · exact fun _ => trivial
    · intro _
      by_cases h : p.2∈interiorImage C
      · left
        obtain ⟨k,_,he⟩ := h
        exact ⟨k,he⟩
      · exact Or.inr h
  apply continuous_closed_cover hs ht hu
  · rw [continuousOn_iff_continuous_restrict]
    let j : ↥s → T × K := fun p =>
      (p.val.1,(chartHomeo C).symm ⟨p.val.2,p.property⟩)
    have hj : Continuous j :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((chartHomeo C).symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have he : s.restrict (fun p : T × X => ambient C (M p.1) (hm p.1) p.2)=
        C.map ∘ (fun p : T × K => M p.1 p.2) ∘ j := by
      funext p
      change extended C (M p.val.1) p.val.2=_
      unfold extended
      have hp : p.val.2∈image C := p.property
      rw [dif_pos hp]
      rfl
    rw [he]
    exact C.continuous_map.comp (hc.comp hj)
  · apply continuous_snd.continuousOn.congr
    intro p hp
    exact ambient_fixed C (M p.1) (hm p.1) p.2 hp

theorem ambient_start (t₀ : T) (h₀ : ∀ k,M t₀ k=k) (x : X) :
    ambient C (M t₀) (hm t₀) x=x := by
  by_cases hx : x∈image C
  · obtain ⟨k,rfl⟩ := hx
    rw [ambient_on,h₀]
  · exact extended_off C (M t₀) x hx
end Family

#print axioms chartHomeo
#print axioms extended_on
#print axioms extended_fixed
#print axioms continuous_closed_cover
#print axioms extended_continuous
#print axioms extended_inverse
#print axioms ambient
#print axioms ambient_on
#print axioms ambient_fixed
#print axioms ambient_joint
#print axioms ambient_start
end KnotGeometry.RelativeChartMotion
