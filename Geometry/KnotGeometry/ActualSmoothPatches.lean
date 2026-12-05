import KnotGeometry.SmoothFillingTransitions

/-! The three actual partial homeomorphisms of a filled quotient onto open
subsets of the standard smooth manifolds `ℂ × Circle` and
`Boundary × ℝ`. All overlap maps are smooth with their actual domains;
the two interior patches are disjoint. This is the global compatible
manifold-valued patch cover, independently of any sphere comparison. -/
noncomputable section
namespace KnotGeometry.ActualSmoothPatches
open Set TopologicalSpace FramingCoordinates SolidTorusExtension
open ActualFillingCollar ActualFillingInteriors SmoothFillingTransitions
open TorusSeamAtlas (BoundaryModel SeamModel)
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

section Generic
variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
variable [Nonempty A] (i : A → X) (j : A → Y)
variable (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)

def patchOf : PartialHomeomorph X Y :=
  (hi.toPartialHomeomorph i).symm.trans (hj.toPartialHomeomorph j)

theorem patchOf_source : (patchOf i j hi hj).source=range i := by
  rw [patchOf,PartialHomeomorph.trans_source,PartialHomeomorph.symm_source,
    hi.toPartialHomeomorph_target,hj.toPartialHomeomorph_source]
  simp

theorem patchOf_target : (patchOf i j hi hj).target=range j := by
  rw [patchOf,PartialHomeomorph.trans_target,PartialHomeomorph.symm_target,
    hi.toPartialHomeomorph_source,hj.toPartialHomeomorph_target]
  simp

theorem patchOf_apply (a : A) : patchOf i j hi hj (i a)=j a := by
  rw [patchOf,PartialHomeomorph.trans_apply,hi.toPartialHomeomorph_left_inv,
    hj.toPartialHomeomorph_apply]

end Generic

def interiorSet : Set Ambient := {p | ‖p.1‖<1}
abbrev Interior := ↥interiorSet

theorem interiorSet_open : IsOpen interiorSet :=
  isOpen_lt continuous_fst.norm continuous_const

def innerHomeo : Inner ≃ₜ Interior where
  toFun := fun x => ⟨interiorVal x.val,x.property⟩
  invFun := fun p => ⟨(diskOf p.val.1 p.property.le,p.val.2),p.property⟩
  left_inv := by
    intro x; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; rfl
    · rfl
  right_inv := by intro p; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

def innerCoord (x : Inner) : Ambient := interiorVal x.val

theorem innerCoord_openEmbedding : Topology.IsOpenEmbedding innerCoord := by
  have he : innerCoord = Subtype.val ∘ innerHomeo := rfl
  rw [he]
  have hs : Topology.IsOpenEmbedding (Subtype.val : Interior → Ambient) :=
    .of_continuous_injective_isOpenMap continuous_subtype_val Subtype.val_injective
      interiorSet_open.isOpenMap_subtype_val
  exact hs.comp innerHomeo.isOpenEmbedding

theorem innerCoord_range : range innerCoord=interiorSet := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩; exact x.property
  · intro hp
    exact ⟨innerHomeo.symm ⟨p,hp⟩,congrArg Subtype.val (innerHomeo.apply_symm_apply ⟨p,hp⟩)⟩

local instance innerNonempty : Nonempty Inner :=
  ⟨⟨(diskOf 0 (by norm_num),1),by change ‖(0:ℂ)‖<1; norm_num⟩⟩

def leftPatch (h : Angular) : PartialHomeomorph (Q h) Ambient :=
  patchOf (leftInner h) innerCoord (leftInner_openEmbedding h) innerCoord_openEmbedding

def rightPatch (h : Angular) : PartialHomeomorph (Q h) Ambient :=
  patchOf (rightInner h) innerCoord (rightInner_openEmbedding h) innerCoord_openEmbedding

theorem leftPatch_source (h : Angular) : (leftPatch h).source=range (leftInner h) :=
  patchOf_source _ _ _ _
theorem rightPatch_source (h : Angular) : (rightPatch h).source=range (rightInner h) :=
  patchOf_source _ _ _ _
theorem leftPatch_target (h : Angular) : (leftPatch h).target=interiorSet := by
  rw [leftPatch,patchOf_target,innerCoord_range]
theorem rightPatch_target (h : Angular) : (rightPatch h).target=interiorSet := by
  rw [rightPatch,patchOf_target,innerCoord_range]

theorem leftPatch_apply (h : Angular) (x : Inner) :
    leftPatch h (leftInner h x)=innerCoord x := patchOf_apply _ _ _ _ _
theorem rightPatch_apply (h : Angular) (x : Inner) :
    rightPatch h (rightInner h x)=innerCoord x := patchOf_apply _ _ _ _ _

theorem leftPatch_inv (h : Angular) (x : Inner) :
    (leftPatch h).symm (innerCoord x)=leftInner h x :=
  by
    rw [← leftPatch_apply h x]
    exact (leftPatch h).left_inv (by rw [leftPatch_source]; exact mem_range_self x)

theorem rightPatch_inv (h : Angular) (x : Inner) :
    (rightPatch h).symm (innerCoord x)=rightInner h x :=
  by
    rw [← rightPatch_apply h x]
    exact (rightPatch h).left_inv (by rw [rightPatch_source]; exact mem_range_self x)

def seamCoord (h : Angular) (x : Collar h) : Boundary × ℝ :=
  (ActualFillingCollar.collarHomeo h x).val

theorem collarVal_openEmbedding (h : Angular) :
    Topology.IsOpenEmbedding (Subtype.val : Collar h → Q h) :=
  .of_continuous_injective_isOpenMap continuous_subtype_val Subtype.val_injective
    (collar_open h).isOpenMap_subtype_val

theorem seamCoord_openEmbedding (h : Angular) : Topology.IsOpenEmbedding (seamCoord h) := by
  have hs : Topology.IsOpenEmbedding (Subtype.val : Strip → Boundary × ℝ) :=
    .of_continuous_injective_isOpenMap continuous_subtype_val Subtype.val_injective
      strip_open.isOpenMap_subtype_val
  exact hs.comp (ActualFillingCollar.collarHomeo h).isOpenEmbedding

local instance collarNonempty (h : Angular) : Nonempty (Collar h) :=
  ⟨⟨left h (attach h (1,1)),seam_in_collar h (1,1)⟩⟩

def seamPatch (h : Angular) : PartialHomeomorph (Q h) (Boundary × ℝ) :=
  patchOf Subtype.val (seamCoord h) (collarVal_openEmbedding h) (seamCoord_openEmbedding h)

theorem seamPatch_source (h : Angular) : (seamPatch h).source=collarSet h := by
  rw [seamPatch,patchOf_source,Subtype.range_coe]

theorem seamPatch_apply (h : Angular) (x : Collar h) :
    seamPatch h x.val=seamCoord h x := patchOf_apply _ _ _ _ _

theorem patches_cover (h : Angular) :
    (leftPatch h).source ∪ (rightPatch h).source ∪ (seamPatch h).source=univ := by
  rw [leftPatch_source,rightPatch_source,seamPatch_source]
  exact interior_collar_cover h

theorem interior_patches_disjoint (h : Angular) :
    Disjoint (leftPatch h).source (rightPatch h).source := by
  rw [leftPatch_source,rightPatch_source]
  exact interiors_disjoint h

def leftToSeam (h : Angular) : PartialHomeomorph Ambient (Boundary × ℝ) :=
  (leftPatch h).symm.trans (seamPatch h)
def rightToSeam (h : Angular) : PartialHomeomorph Ambient (Boundary × ℝ) :=
  (rightPatch h).symm.trans (seamPatch h)

theorem inner_overlap_coord (p : overlap) : innerCoord (overlapInner p)=p.val := rfl

theorem leftToSeam_source (h : Angular) :
    (leftToSeam h).source=(overlap : Set Ambient) := by
  ext p
  rw [leftToSeam,PartialHomeomorph.trans_source,PartialHomeomorph.symm_source,
    leftPatch_target,seamPatch_source]
  constructor
  · intro hp
    have hr : ‖p.1‖<1 := hp.1
    let x := innerHomeo.symm ⟨p,hr⟩
    have he : innerCoord x=p := congrArg Subtype.val (innerHomeo.apply_symm_apply ⟨p,hr⟩)
    have hq := hp.2
    change (leftPatch h).symm p∈collarSet h at hq
    rw [← he,leftPatch_inv] at hq
    change 1/2<‖x.val.1.val‖ at hq
    exact ⟨by rw [← he]; exact hq,hr⟩
  · intro hp
    let q : overlap := ⟨p,hp⟩
    refine ⟨hp.2,?_⟩
    change (leftPatch h).symm p∈collarSet h
    have he : innerCoord (overlapInner q)=p := inner_overlap_coord q
    rw [← he,leftPatch_inv]
    exact left_overlap h q

theorem rightToSeam_source (h : Angular) :
    (rightToSeam h).source=(overlap : Set Ambient) := by
  ext p
  rw [rightToSeam,PartialHomeomorph.trans_source,PartialHomeomorph.symm_source,
    rightPatch_target,seamPatch_source]
  constructor
  · intro hp
    have hr : ‖p.1‖<1 := hp.1
    let x := innerHomeo.symm ⟨p,hr⟩
    have he : innerCoord x=p := congrArg Subtype.val (innerHomeo.apply_symm_apply ⟨p,hr⟩)
    have hq := hp.2
    change (rightPatch h).symm p∈collarSet h at hq
    rw [← he,rightPatch_inv] at hq
    change 1/2<‖x.val.1.val‖ at hq
    exact ⟨by rw [← he]; exact hq,hr⟩
  · intro hp
    let q : overlap := ⟨p,hp⟩
    refine ⟨hp.2,?_⟩
    change (rightPatch h).symm p∈collarSet h
    have he : innerCoord (overlapInner q)=p := inner_overlap_coord q
    rw [← he,rightPatch_inv]
    exact right_overlap h q

theorem leftToSeam_value (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (p : overlap) : leftToSeam h.toHomeomorph p.val=leftCoord h p := by
  rw [leftToSeam,PartialHomeomorph.trans_apply,← inner_overlap_coord p,leftPatch_inv]
  rw [seamPatch_apply h.toHomeomorph ⟨leftInner h.toHomeomorph (overlapInner p),left_overlap _ p⟩]
  exact left_actual h p

theorem rightToSeam_value (h : Angular) (p : overlap) :
    rightToSeam h p.val=rightCoord p := by
  rw [rightToSeam,PartialHomeomorph.trans_apply,← inner_overlap_coord p,rightPatch_inv]
  rw [seamPatch_apply h ⟨rightInner h (overlapInner p),right_overlap _ p⟩]
  exact right_actual h p

theorem leftToSeam_smooth (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) :
    ContMDiffOn AmbientModel SeamModel ∞ (leftToSeam h.toHomeomorph)
      (leftToSeam h.toHomeomorph).source := by
  rw [leftToSeam_source]
  have he : (fun p : overlap => leftToSeam h.toHomeomorph p.val)=leftCoord h :=
    funext (leftToSeam_value h)
  intro p hp
  let q : overlap := ⟨p,hp⟩
  have hh : ContMDiffAt AmbientModel SeamModel ∞
      (fun p : overlap => leftToSeam h.toHomeomorph p.val) q := by
    rw [he]; exact (leftCoord_smooth h).contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt

theorem rightToSeam_smooth (h : Angular) :
    ContMDiffOn AmbientModel SeamModel ∞ (rightToSeam h) (rightToSeam h).source := by
  rw [rightToSeam_source]
  have he : (fun p : overlap => rightToSeam h p.val)=rightCoord :=
    funext (rightToSeam_value h)
  intro p hp
  let q : overlap := ⟨p,hp⟩
  have hh : ContMDiffAt AmbientModel SeamModel ∞ (fun p : overlap => rightToSeam h p.val) q := by
    rw [he]; exact rightCoord_smooth.contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt

theorem leftToSeam_inverse_value (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (x : Boundary × ℝ) (hx : x∈(leftToSeam h.toHomeomorph).target) :
    (leftToSeam h.toHomeomorph).symm x=leftBack h x := by
  let e := leftToSeam h.toHomeomorph
  have hp := e.symm_mapsTo hx
  change e.symm x∈e.source at hp
  have hq : e.symm x ∈ (overlap : Set Ambient) := (leftToSeam_source h.toHomeomorph) ▸ hp
  let q : overlap := ⟨e.symm x,hq⟩
  have he := leftToSeam_value h q
  change e (e.symm x)=leftCoord h q at he
  rw [e.right_inv hx] at he
  calc
    e.symm x = q.val := rfl
    _ = leftBack h (leftCoord h q) := (leftBack_inverse h q).symm
    _ = leftBack h x := by rw [← he]

theorem rightToSeam_inverse_value (h : Angular) (x : Boundary × ℝ)
    (hx : x∈(rightToSeam h).target) :
    (rightToSeam h).symm x=rightBack x := by
  let e := rightToSeam h
  have hp := e.symm_mapsTo hx
  change e.symm x∈e.source at hp
  have hq : e.symm x ∈ (overlap : Set Ambient) := (rightToSeam_source h) ▸ hp
  let q : overlap := ⟨e.symm x,hq⟩
  have he := rightToSeam_value h q
  change e (e.symm x)=rightCoord q at he
  rw [e.right_inv hx] at he
  calc
    e.symm x = q.val := rfl
    _ = rightBack (rightCoord q) := (rightBack_inverse q).symm
    _ = rightBack x := by rw [← he]

theorem leftToSeam_inverse_smooth (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) :
    ContMDiffOn SeamModel AmbientModel ∞ (leftToSeam h.toHomeomorph).symm
      (leftToSeam h.toHomeomorph).target :=
  (leftBack_smooth h).contMDiffOn.congr (fun x hx => leftToSeam_inverse_value h x hx)

theorem rightToSeam_inverse_smooth (h : Angular) :
    ContMDiffOn SeamModel AmbientModel ∞ (rightToSeam h).symm (rightToSeam h).target :=
  rightBack_smooth.contMDiffOn.congr (fun x hx => rightToSeam_inverse_value h x hx)

#print axioms patchOf_source
#print axioms patchOf_target
#print axioms patchOf_apply
#print axioms innerHomeo
#print axioms innerCoord_openEmbedding
#print axioms leftPatch
#print axioms rightPatch
#print axioms seamPatch
#print axioms patches_cover
#print axioms interior_patches_disjoint
#print axioms leftToSeam_source
#print axioms rightToSeam_source
#print axioms leftToSeam_smooth
#print axioms rightToSeam_smooth
#print axioms leftToSeam_inverse_smooth
#print axioms rightToSeam_inverse_smooth
end KnotGeometry.ActualSmoothPatches
