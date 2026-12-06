import KnotGeometry.DetourDisk
import Mathlib.Topology.Separation.Regular

/-! Compact Hausdorffness for the ordinary gluing of two pieces along
injective compact seam maps. This makes the continuous injective
band/meridian-disk map a genuine closed embedding into the actual
surgery quotient. No manifold structure is put on the quotient here. -/
noncomputable section
namespace KnotGeometry.ClosedSeam
open Set FramedTubes
open scoped Topology

section Quotient
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [T2Space X]
variable (f : X → Y) (hf : Topology.IsQuotientMap f)

def kernel : Set (X × X) := {p | f p.1=f p.2}

include hf in
theorem closed_projection (h : IsClosed (kernel f)) : IsClosedMap f := by
  intro s hs
  have he : f ⁻¹' (f '' s) =
      Prod.fst '' (kernel f ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨(x,y),⟨he.symm,hy⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact ⟨v,hv,hu.symm⟩
  apply hf.isClosed_preimage.mp
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hs.preimage continuous_snd))

include hf in
theorem fibre_closed (h : IsClosed (kernel f)) (y : Y) : IsClosed (f ⁻¹' {y}) := by
  obtain ⟨x,hx⟩ := hf.surjective y
  have he : f ⁻¹' {y}=(fun z : X => (z,x)) ⁻¹' kernel f := by
    ext z
    change f z=y ↔ f z=f x
    rw [hx]
  rw [he]
  exact h.preimage (continuous_id.prodMk continuous_const)

include hf in
theorem hausdorff (h : IsClosed (kernel f)) : T2Space Y := by
  constructor
  intro y z hyz
  let A := f ⁻¹' ({y}:Set Y)
  let B := f ⁻¹' ({z}:Set Y)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hyz (hx.symm.trans hy)
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation
    (fibre_closed f hf h y) (fibre_closed f hf h z) hd
  let U' := (f '' Uᶜ)ᶜ
  let V' := (f '' Vᶜ)ᶜ
  have hclosed := closed_projection f hf h
  refine ⟨U',V',(hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (hAU he)
  · rintro ⟨x,hx,he⟩
    exact hx (hBV he)
  · apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,hx⟩ := hf.surjective y
    have hu : x∈U := by
      by_contra hn
      exact hy ⟨x,hn,hx⟩
    have hv : x∈V := by
      by_contra hn
      exact hz ⟨x,hn,hx⟩
    exact Set.disjoint_left.mp hUV hu hv
end Quotient

section Glued
variable {E V B : Type*} [TopologicalSpace E] [TopologicalSpace V] [TopologicalSpace B]
variable [CompactSpace E] [CompactSpace V] [CompactSpace B] [T2Space E] [T2Space V]
variable (e : B → E) (j : B → V)
variable (he : Function.Injective e) (hj : Function.Injective j)
variable (ce : Continuous e) (cj : Continuous j)

def q : E ⊕ V → Glued e j := Quot.mk _

theorem q_quotient : Topology.IsQuotientMap (q e j) := isQuotientMap_quot_mk

def seamForward (b : B) : (E ⊕ V) × (E ⊕ V) := (.inl (e b),.inr (j b))
def seamBackward (b : B) : (E ⊕ V) × (E ⊕ V) := (.inr (j b),.inl (e b))

include he hj in
theorem kernel_formula :
    kernel (q e j)=diagonal (E ⊕ V) ∪
      range (seamForward e j) ∪ range (seamBackward e j) := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro h
    have h' := DetourDisk.quotient_exact e j he hj h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change x=y at h'
        subst y
        exact Or.inl (Or.inl rfl)
      | inr y =>
        obtain ⟨b,hb,hb'⟩ := h'
        exact Or.inl (Or.inr ⟨b,by simp [seamForward,hb,hb']⟩)
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨b,hb,hb'⟩ := h'
        exact Or.inr ⟨b,by simp [seamBackward,hb,hb']⟩
      | inr y =>
        change x=y at h'
        subst y
        exact Or.inl (Or.inl rfl)
  · rintro ((h|⟨b,h⟩)|⟨b,h⟩)
    · change x=y at h
      rw [h]
      rfl
    · have h₀ := congrArg Prod.fst h
      have h₁ := congrArg Prod.snd h
      change Sum.inl (e b)=x at h₀
      change Sum.inr (j b)=y at h₁
      rw [← h₀,← h₁]
      exact Quot.sound (KnotGeometry.Seam.join b)
    · have h₀ := congrArg Prod.fst h
      have h₁ := congrArg Prod.snd h
      change Sum.inr (j b)=x at h₀
      change Sum.inl (e b)=y at h₁
      rw [← h₀,← h₁]
      exact (Quot.sound (KnotGeometry.Seam.join b)).symm

include he hj ce cj in
theorem kernel_closed : IsClosed (kernel (q e j)) := by
  rw [kernel_formula e j he hj]
  have hF : Continuous (seamForward e j) :=
    (continuous_inl.comp ce).prodMk (continuous_inr.comp cj)
  have hG : Continuous (seamBackward e j) :=
    (continuous_inr.comp cj).prodMk (continuous_inl.comp ce)
  exact (isClosed_diagonal.union (isCompact_range hF).isClosed).union
    (isCompact_range hG).isClosed

include he hj ce cj in
theorem glued_hausdorff : T2Space (Glued e j) :=
  hausdorff (q e j) (q_quotient e j) (kernel_closed e j he hj ce cj)
end Glued

section Filling
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (L : FramedTubes X Unit)

theorem attach_continuous : Continuous L.surgeryAttach := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Port Unit => L.tube () (fillingInclusion (p.2.2,p.2.1)))
  exact (L.continuous_tube ()).comp (GlobalFraming.fillingInclusion_continuous.comp
    (continuous_snd.snd.prodMk continuous_snd.fst))

theorem piece_continuous : Continuous (pieceInclusion : Port Unit → Piece Unit) := by
  change Continuous (fun p : Port Unit => (Sigma.mk () (fillingInclusion p.2) : Piece Unit))
  exact continuous_sigmaMk.comp (GlobalFraming.fillingInclusion_continuous.comp continuous_snd)

theorem filling_hausdorff : T2Space (Filled L) := by
  letI : CompactSpace (Exterior L) :=
    isCompact_iff_compactSpace.mp L.removed_open.isClosed_compl.isCompact
  letI : T2Space (Piece Unit) := inferInstance
  exact glued_hausdorff L.surgeryAttach pieceInclusion
    (DetourDisk.attach_injective L) DetourDisk.piece_injective
    (attach_continuous L) piece_continuous

theorem detour_closedEmbedding (w : Time → Circle) (u : Circle)
    (D : DetourDisk.Band L w u) :
    Topology.IsClosedEmbedding (DetourDisk.actualSurface L w u D) := by
  letI := filling_hausdorff L
  exact (DetourDisk.actualSurface_continuous L w u D).isClosedEmbedding
    (DetourDisk.actualSurface_injective L w u D)
end Filling

#print axioms closed_projection
#print axioms fibre_closed
#print axioms hausdorff
#print axioms kernel_formula
#print axioms kernel_closed
#print axioms glued_hausdorff
#print axioms attach_continuous
#print axioms piece_continuous
#print axioms filling_hausdorff
#print axioms detour_closedEmbedding
end KnotGeometry.ClosedSeam
