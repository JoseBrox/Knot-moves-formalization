import KnotGeometry.AnnularAmbientExtension
import KnotGeometry.FramedTubeRestrictionAt

/-! Simultaneous framed comparison of finitely many disjoint tubes.
The outer ambient extensions are glued in one operation; the independently
parametrized tubes are compared by their actual boundary maps, not just slopes. -/
noncomputable section
namespace KnotGeometry.MultiTubeComparison
open Set FramedTubes FramingCoordinates CoreTubeFilling
open PeripheralBoundaryExtension

variable {X I : Type*} [TopologicalSpace X] [T2Space X]

/-- Fibrewise homeomorphisms of the disjoint union of solid tori. -/
def pieces (H : I → Torus ≃ₜ Torus) : Piece I ≃ₜ Piece I where
  toFun p := ⟨p.1,H p.1 p.2⟩
  invFun p := ⟨p.1,(H p.1).symm p.2⟩
  left_inv := by rintro ⟨i,t⟩; simp
  right_inv := by rintro ⟨i,t⟩; simp
  continuous_toFun := continuous_sigma (fun i => (continuous_sigmaMk (i := i)).comp (H i).continuous)
  continuous_invFun := continuous_sigma (fun i => (continuous_sigmaMk (i := i)).comp (H i).symm.continuous)

def ports (F : I → Boundary ≃ₜ Boundary) : Port I ≃ Port I where
  toFun p := (p.1,F p.1 p.2)
  invFun p := (p.1,(F p.1).symm p.2)
  left_inv := by rintro ⟨i,t⟩; simp
  right_inv := by rintro ⟨i,t⟩; simp

private theorem boundary_range : range fillingInclusion=tubeInteriorᶜ := by
  ext t; constructor
  · rintro ⟨b,rfl⟩
    change ¬ ‖b.1.val‖<1
    rw [circleNorm]; exact lt_irrefl _
  · intro ht
    have hn : ‖t.1.val‖=1 := le_antisymm (diskNorm t.1) (le_of_not_gt ht)
    exact ⟨(circleOf t.1.val hn,t.2),Prod.ext (Subtype.ext rfl) rfl⟩

theorem preserves_interior (U : Torus ≃ₜ Torus) (F : Boundary ≃ₜ Boundary)
    (h : ∀ b,U (fillingInclusion b)=fillingInclusion (F b)) : U '' tubeInterior=tubeInterior := by
  have he : U '' range fillingInclusion=range fillingInclusion := by
    rw [← range_comp,show U ∘ fillingInclusion=fillingInclusion ∘ F from funext h,range_comp,F.surjective.range_eq,image_univ]
  rw [boundary_range] at he
  rwa [U.image_compl,compl_inj_iff] at he

variable (L M : FramedTubes X I) (H : X ≃ₜ X)
variable (U : I → Torus ≃ₜ Torus) (F : I → Boundary ≃ₜ Boundary)
variable (hH : ∀ i t,H (L.tube i t)=M.tube i (U i t))
variable (hU : ∀ i b,U i (fillingInclusion b)=fillingInclusion (F i b))

include hH hU in
theorem removed_eq : (L.push H).removed=M.removed := by
  ext x
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨i,t,ht,he⟩
    refine ⟨i,U i t,?_,?_⟩
    · change U i t∈tubeInterior
      rw [← preserves_interior (U i) (F i) (hU i)]
      exact ⟨t,ht,rfl⟩
    · exact (hH i t).symm.trans he
  · rintro ⟨i,t,ht,he⟩
    obtain ⟨u,hu,hu'⟩ : t∈U i '' tubeInterior := by rw [preserves_interior (U i) (F i) (hU i)]; exact ht
    refine ⟨i,u,hu,?_⟩
    change H (L.tube i u)=x
    rw [hH,hu',he]

def exterior : Exterior L ≃ₜ Exterior M :=
  (L.pushExterior H).trans (DisjointPairFilling.cutEq (removed_eq L M H U F hH hU))

theorem exterior_value (x : Exterior L) : (exterior L M H U F hH hU x).val=H x.val :=
  DisjointPairFilling.cutEq_val _ _

variable (V : I → Torus ≃ₜ Torus)
variable (hV : ∀ i b,V i (fillingInclusion b)=fillingInclusion (swapped (F i) b))

def filling : Filled L ≃ₜ Filled M :=
  changeGluingBoth L.surgeryAttach pieceInclusion M.surgeryAttach pieceInclusion
    (exterior L M H U F hH hU) (pieces V) (ports (fun i => swapped (F i)))
    (by rintro ⟨i,u,v⟩; apply Subtype.ext; rw [exterior_value]; change H (L.tube i (fillingInclusion (v,u)))=M.tube i (fillingInclusion (F i (v,u))); rw [hH,hU])
    (by rintro ⟨i,b⟩; change (⟨i,V i (fillingInclusion b)⟩ : Piece I)=⟨i,fillingInclusion (swapped (F i) b)⟩; rw [hV])

theorem filling_exterior (x : Exterior L) : filling L M H U F hH hU V hV (Quot.mk _ (.inl x))=
    Quot.mk _ (.inl (exterior L M H U F hH hU x)) := rfl

section Ambient
variable [CompactSpace X] [Finite I]
variable (Q : FramedTubes X I) (A : I → Torus ≃ₜ Torus)
variable (hA : ∀ i b,A i (fillingInclusion b)=fillingInclusion b)

/-- Glue all local boundary-fixed motions at once, by restoring the
original solid tori. No induction over overlapping supports is needed. -/
def ambient : X ≃ₜ X := (Q.restoredHomeo.symm.trans
  (changeGluingBoth Q.originalAttach pieceInclusion Q.originalAttach pieceInclusion
    (Homeomorph.refl _) (pieces A) (Equiv.refl _) (fun _ => rfl)
    (by rintro ⟨i,b⟩; change (⟨i,A i (fillingInclusion b)⟩ : Piece I)=⟨i,fillingInclusion b⟩; rw [hA]))).trans Q.restoredHomeo

theorem ambient_tube (i : I) (t : Torus) : ambient Q A hA (Q.tube i t)=Q.tube i (A i t) := by
  have h : Q.restoredHomeo.symm (Q.tube i t)=Quot.mk _ (.inr ⟨i,t⟩) := by
    apply Q.restoredHomeo.injective
    rw [Homeomorph.apply_symm_apply]; rfl
  unfold ambient
  simp only [Homeomorph.trans_apply]
  rw [h]; rfl

theorem ambient_outside (x : X) (hx : x∉Q.removed) : ambient Q A hA x=x := by
  have h : Q.restoredHomeo.symm x=Quot.mk _ (.inl ⟨x,hx⟩) := by
    apply Q.restoredHomeo.injective
    rw [Homeomorph.apply_symm_apply]; rfl
  unfold ambient
  simp only [Homeomorph.trans_apply]
  rw [h]; rfl
end Ambient

#print axioms preserves_interior
#print axioms removed_eq
#print axioms exterior
#print axioms filling
#print axioms filling_exterior
#print axioms ambient
#print axioms ambient_tube
#print axioms ambient_outside
end KnotGeometry.MultiTubeComparison
