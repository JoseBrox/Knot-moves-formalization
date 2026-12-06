import KnotGeometry.ActualFillingAtlas

/-! The integer exterior rotation of the actual two-torus gluing is
smooth in the globally compatible atlas. The proof uses the actual
quotient homeomorphism, with its previously verified signed collar
coordinates. No assumption of smoothness of that homeomorphism is made. -/
noncomputable section
namespace KnotGeometry.ActualFillingRotation
open Set TopologicalSpace FramingCoordinates
open ActualFillingCollar ActualFillingInteriors ActualSmoothPatches
open ActualFillingAtlas SmoothFillingTransitions TorusSeamAtlas
open scoped Manifold ContDiff Topology
open IsManifold

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

section Patch
variable {X M A HA : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
  [ChartedSpace E X] [ChartedSpace HA M]
variable {I : ModelWithCorners ℝ A HA} [I.Boundaryless]
  [IsManifold I ∞ M] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- Every patch whose linearized ordinary charts belong to the atlas
is smooth, with smooth inverse on its actual image. -/
theorem patch_smooth (p : PartialHomeomorph X M) (L : A ≃L[ℝ] E)
    (h : ∀ x : M,p.trans (linearChart I L x) ∈ atlas E X) :
    ContMDiffOn 𝓘(ℝ,E) I ∞ p p.source := by
  intro x hx
  let a := linearChart I L (p x)
  let e := p.trans a
  have ha : p x∈a.source := by
    change p x∈(linearChart I L (p x)).source
    rw [linearChart_source]
    exact mem_chart_source HA (p x)
  have he : x∈e.source := ⟨hx,ha⟩
  have hm : e∈maximalAtlas 𝓘(ℝ,E) ∞ X := subset_maximalAtlas (h (p x))
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas hm
  have ht : ContMDiffOn 𝓘(ℝ,E) I ∞ a.symm a.target :=
    linearChart_inverse_smooth L (p x)
  have hc := ht.comp hs (fun y hy => a.map_source hy.2)
  have hh : ContMDiffOn 𝓘(ℝ,E) I ∞ p e.source :=
    hc.congr (fun y hy => (a.left_inv hy.2).symm)
  exact (hh.contMDiffAt (e.open_source.mem_nhds he)).contMDiffWithinAt

theorem patch_inverse_smooth (p : PartialHomeomorph X M) (L : A ≃L[ℝ] E)
    (h : ∀ x : M,p.trans (linearChart I L x) ∈ atlas E X) :
    ContMDiffOn I 𝓘(ℝ,E) ∞ p.symm p.target := by
  intro y hy
  let a := linearChart I L y
  let e := p.trans a
  have ha : y∈a.source := by
    change y∈(linearChart I L y).source
    rw [linearChart_source]
    exact mem_chart_source HA y
  let U := p.target ∩ a.source
  have hU : IsOpen U := p.open_target.inter a.open_source
  have hm : e∈maximalAtlas 𝓘(ℝ,E) ∞ X := subset_maximalAtlas (h y)
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hm
  have ht : ContMDiffOn I 𝓘(ℝ,E) ∞ a a.source := linearChart_smooth L y
  have hc : ContMDiffOn I 𝓘(ℝ,E) ∞ (e.symm ∘ a) U :=
    hs.comp (ht.mono inter_subset_right) (by
      intro z hz
      have hpz := p.symm_mapsTo hz.1
      have hez : p.symm z∈e.source :=
        ⟨hpz,by
          change p (p.symm z)∈a.source
          rw [p.right_inv hz.1]
          exact hz.2⟩
      have hh := e.map_source hez
      change a (p (p.symm z))∈e.target at hh
      rwa [p.right_inv hz.1] at hh)
  have hh : ContMDiffOn I 𝓘(ℝ,E) ∞ p.symm U :=
    hc.congr (by
      intro z hz
      change p.symm z=p.symm (a.symm (a z))
      rw [a.left_inv hz.2])
  exact (hh.contMDiffAt (hU.mem_nhds ⟨hy,ha⟩)).contMDiffWithinAt
end Patch

/-- Smoothness on a patch can be checked in that patch's ordinary
manifold model, with the pointwise transport equation. -/
theorem smooth_on_patch {X Y M : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    [ChartedSpace E X] [ChartedSpace E Y]
    {A HA : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
    [ChartedSpace HA M] {I : ModelWithCorners ℝ A HA}
    (H : X ≃ₜ Y) (p : PartialHomeomorph X M) (q : PartialHomeomorph Y M)
    (g : M → M) (hg : ContMDiff I I ∞ g)
    (hp : ContMDiffOn 𝓘(ℝ,E) I ∞ p p.source)
    (hq : ContMDiffOn I 𝓘(ℝ,E) ∞ q.symm q.target)
    (hs : ∀ x∈p.source,H x∈q.source)
    (he : ∀ x∈p.source,q (H x)=g (p x)) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ H p.source := by
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ (g ∘ p) p.source :=
    hg.contMDiffOn.comp hp (t := univ) (fun _ _ => mem_univ _)
  have hd := hq.comp hc (by
    intro x hx
    change g (p x)∈q.target
    rw [← he x hx]
    exact q.map_source (hs x hx))
  exact hd.congr (by
    intro x hx
    change H x=q.symm (g (p x))
    rw [← he x hx,q.left_inv (hs x hx)])

def rotInner (n : ℤ) (x : Inner) : Inner :=
  ⟨rotation n x.val,by
    change ‖(rotation n x.val).1.val‖<1
    rw [rotation_norm]
    exact x.property⟩

theorem rotInner_inverse (n : ℤ) (x : Inner) :
    rotInner (-n) (rotInner n x)=x := by
  apply Subtype.ext
  change rotation (-n) (rotation n x.val)=x.val
  rw [rotation_add,neg_add_cancel,rotation_zero]

theorem left_map (h : Angular) (n : ℤ) (x : Inner) :
    rotateFilling h n (leftInner h x)=leftInner (rotatedAttachment h n) (rotInner n x) := rfl
theorem right_map (h : Angular) (n : ℤ) (x : Inner) :
    rotateFilling h n (rightInner h x)=rightInner (rotatedAttachment h n) x := rfl

theorem left_source (h : Angular) (n : ℤ) (x : Q h) :
    rotateFilling h n x∈(leftPatch (rotatedAttachment h n)).source ↔
      x∈(leftPatch h).source := by
  rw [leftPatch_source,leftPatch_source]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨rotInner (-n) y,?_⟩
    apply (rotateFilling h n).injective
    rw [left_map,show rotInner n (rotInner (-n) y)=y by simpa using rotInner_inverse (-n) y]
    exact hy
  · rintro ⟨y,rfl⟩
    exact ⟨rotInner n y,(left_map h n y).symm⟩

theorem right_source (h : Angular) (n : ℤ) (x : Q h) :
    rotateFilling h n x∈(rightPatch (rotatedAttachment h n)).source ↔
      x∈(rightPatch h).source := by
  rw [rightPatch_source,rightPatch_source]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,(rotateFilling h n).injective ?_⟩
    rw [right_map]
    exact hy
  · rintro ⟨y,rfl⟩
    exact ⟨y,(right_map h n y).symm⟩

theorem seam_source (h : Angular) (n : ℤ) (x : Q h) :
    rotateFilling h n x∈(seamPatch (rotatedAttachment h n)).source ↔
      x∈(seamPatch h).source := by
  rw [seamPatch_source,seamPatch_source]
  change 1/2<ActualFillingCollar.radius (rotatedAttachment h n) (rotateFilling h n x) ↔ 1/2<ActualFillingCollar.radius h x
  rw [rotate_radius]

theorem left_coordinate (h : Angular) (n : ℤ) (x : Q h)
    (hx : x∈(leftPatch h).source) :
    leftPatch (rotatedAttachment h n) (rotateFilling h n x)=
      interiorRotation n (leftPatch h x) := by
  rw [leftPatch_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [left_map,leftPatch_apply,leftPatch_apply]
  exact interiorRotation_actual n y.val

theorem right_coordinate (h : Angular) (n : ℤ) (x : Q h)
    (hx : x∈(rightPatch h).source) :
    rightPatch (rotatedAttachment h n) (rotateFilling h n x)=rightPatch h x := by
  rw [rightPatch_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [right_map,rightPatch_apply,rightPatch_apply]

theorem seam_coordinate (h : Angular) (n : ℤ) (x : Q h)
    (hx : x∈(seamPatch h).source) :
    seamPatch (rotatedAttachment h n) (rotateFilling h n x)=seamPatch h x := by
  have hy := (seam_source h n x).2 hx
  rw [seamPatch_source] at hx hy
  have h1 := seamPatch_apply h ⟨x,hx⟩
  have h2 := seamPatch_apply (rotatedAttachment h n) ⟨rotateFilling h n x,hy⟩
  rw [h2,h1]
  exact rotate_signed h n x hx

def rotatedDiffeomorph (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary)
    (n : ℤ) : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary :=
  h.trans (boundaryRotation n)

theorem rotateFilling_smooth
    (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) (n : ℤ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (rotateFilling h.toHomeomorph n) := by
  let k := h.toHomeomorph
  let k' := rotatedAttachment k n
  let F := rotateFilling k n
  letI : IsManifold 𝓘(ℝ,E) ∞ (Q k) := filling_manifold h
  letI : IsManifold 𝓘(ℝ,E) ∞ (Q k') := filling_manifold (rotatedDiffeomorph h n)
  have hL : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F (leftPatch k).source :=
    smooth_on_patch F (leftPatch k) (leftPatch k') (interiorRotation n)
      (interiorRotation_smooth n)
      (patch_smooth (leftPatch k) linearA (chartL_mem k))
      (patch_inverse_smooth (leftPatch k') linearA (chartL_mem k'))
      (fun x hx => (left_source k n x).2 hx) (left_coordinate k n)
  have hR : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F (rightPatch k).source :=
    smooth_on_patch F (rightPatch k) (rightPatch k') id
      (contMDiff_id (I := AmbientModel))
      (patch_smooth (rightPatch k) linearA (chartR_mem k))
      (patch_inverse_smooth (rightPatch k') linearA (chartR_mem k'))
      (fun x hx => (right_source k n x).2 hx) (right_coordinate k n)
  have hS : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F (seamPatch k).source :=
    smooth_on_patch F (seamPatch k) (seamPatch k') id
      (contMDiff_id (I := SeamModel))
      (patch_smooth (seamPatch k) linearS (chartS_mem k))
      (patch_inverse_smooth (seamPatch k') linearS (chartS_mem k'))
      (fun x hx => (seam_source k n x).2 hx) (seam_coordinate k n)
  intro x
  have hc : x∈(leftPatch k).source ∪ (rightPatch k).source ∪ (seamPatch k).source := by
    rw [patches_cover]; exact mem_univ x
  rcases hc with (hx|hx)|hx
  · exact hL.contMDiffAt ((leftPatch k).open_source.mem_nhds hx)
  · exact hR.contMDiffAt ((rightPatch k).open_source.mem_nhds hx)
  · exact hS.contMDiffAt ((seamPatch k).open_source.mem_nhds hx)

theorem rotateFilling_inverse_smooth
    (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) (n : ℤ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (rotateFilling h.toHomeomorph n).symm := by
  let k := h.toHomeomorph
  let k' := rotatedAttachment k n
  let F := rotateFilling k n
  letI : IsManifold 𝓘(ℝ,E) ∞ (Q k) := filling_manifold h
  letI : IsManifold 𝓘(ℝ,E) ∞ (Q k') := filling_manifold (rotatedDiffeomorph h n)
  have hls (x : Q k') (hx : x∈(leftPatch k').source) : F.symm x∈(leftPatch k).source :=
    (left_source k n (F.symm x)).1 (by simpa only [F,Homeomorph.apply_symm_apply] using hx)
  have hrs (x : Q k') (hx : x∈(rightPatch k').source) : F.symm x∈(rightPatch k).source :=
    (right_source k n (F.symm x)).1 (by simpa only [F,Homeomorph.apply_symm_apply] using hx)
  have hss (x : Q k') (hx : x∈(seamPatch k').source) : F.symm x∈(seamPatch k).source :=
    (seam_source k n (F.symm x)).1 (by simpa only [F,Homeomorph.apply_symm_apply] using hx)
  have hle (x : Q k') (hx : x∈(leftPatch k').source) :
      leftPatch k (F.symm x)=interiorRotation (-n) (leftPatch k' x) := by
    have hh := left_coordinate k n (F.symm x) (hls x hx)
    change leftPatch k' (F (F.symm x))=interiorRotation n (leftPatch k (F.symm x)) at hh
    rw [F.apply_symm_apply] at hh
    rw [hh,interiorRotation_inverse]
  have hre (x : Q k') (hx : x∈(rightPatch k').source) :
      rightPatch k (F.symm x)=rightPatch k' x := by
    have hh := right_coordinate k n (F.symm x) (hrs x hx)
    change rightPatch k' (F (F.symm x))=rightPatch k (F.symm x) at hh
    rw [F.apply_symm_apply] at hh
    exact hh.symm
  have hse (x : Q k') (hx : x∈(seamPatch k').source) :
      seamPatch k (F.symm x)=seamPatch k' x := by
    have hh := seam_coordinate k n (F.symm x) (hss x hx)
    change seamPatch k' (F (F.symm x))=seamPatch k (F.symm x) at hh
    rw [F.apply_symm_apply] at hh
    exact hh.symm
  have hL := smooth_on_patch F.symm (leftPatch k') (leftPatch k) (interiorRotation (-n))
      (interiorRotation_smooth (-n))
      (patch_smooth (leftPatch k') linearA (chartL_mem k'))
      (patch_inverse_smooth (leftPatch k) linearA (chartL_mem k))
      hls hle
  have hR := smooth_on_patch F.symm (rightPatch k') (rightPatch k) id
      (contMDiff_id (I := AmbientModel))
      (patch_smooth (rightPatch k') linearA (chartR_mem k'))
      (patch_inverse_smooth (rightPatch k) linearA (chartR_mem k))
      hrs hre
  have hS := smooth_on_patch F.symm (seamPatch k') (seamPatch k) id
      (contMDiff_id (I := SeamModel))
      (patch_smooth (seamPatch k') linearS (chartS_mem k'))
      (patch_inverse_smooth (seamPatch k) linearS (chartS_mem k))
      hss hse
  intro x
  have hc : x∈(leftPatch k').source ∪ (rightPatch k').source ∪ (seamPatch k').source := by
    rw [patches_cover]; exact mem_univ x
  rcases hc with (hx|hx)|hx
  · exact hL.contMDiffAt ((leftPatch k').open_source.mem_nhds hx)
  · exact hR.contMDiffAt ((rightPatch k').open_source.mem_nhds hx)
  · exact hS.contMDiffAt ((seamPatch k').open_source.mem_nhds hx)

/-- Actual global smooth diffeomorphism of the two glued solid tori,
for every integer exterior rotation, using the independently
constructed atlas on each quotient. -/
def rotateFillingDiffeomorph
    (h : Boundary ≃ₘ⟮BoundaryModel,BoundaryModel⟯ Boundary) (n : ℤ) :
    Q h.toHomeomorph ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ Q (rotatedAttachment h.toHomeomorph n) where
  toEquiv := (rotateFilling h.toHomeomorph n).toEquiv
  contMDiff_toFun := rotateFilling_smooth h n
  contMDiff_invFun := rotateFilling_inverse_smooth h n

#print axioms patch_smooth
#print axioms patch_inverse_smooth
#print axioms smooth_on_patch
#print axioms left_source
#print axioms right_source
#print axioms seam_source
#print axioms left_coordinate
#print axioms seam_coordinate
#print axioms rotateFilling_smooth
#print axioms rotateFilling_inverse_smooth
#print axioms rotateFillingDiffeomorph
end KnotGeometry.ActualFillingRotation
