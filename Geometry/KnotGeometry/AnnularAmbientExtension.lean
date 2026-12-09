import KnotGeometry.AnnularPeripheralComparison
import KnotGeometry.CoreExteriorFraming

/-! A marked annular product and a peripheral diagonal isotopy give an
 actual ambient homeomorphism supported in the outer tube. The complete
 inner tube, not just its core or boundary, is carried to the radial
 restriction. The geometric collar hypotheses remain explicit. -/
noncomputable section
namespace KnotGeometry.AnnularAmbientExtension
open Set FramedTubes CoreTubeFilling LocalTubeCancellation
open PeripheralBoundaryExtension AnnularPeripheralComparison

variable (L : FramedTubes Torus Unit) (hin : ∀ i t,L.tube i t∈tubeInterior)
variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (C : MarkedCollar L hin r hr hr')

abbrev target := coreTube r hr hr'
def originalPort : Port Unit ≃ Port Unit := (Equiv.refl Unit).prodCongr C.boundary.toEquiv
def originalPiece : Piece Unit ≃ₜ Piece Unit :=
  (FramedUnknot.pieceHomeo.trans (extension C.isotopy)).trans FramedUnknot.pieceHomeo.symm

theorem original_seam (b : Port Unit) : originalPiece L hin r hr hr' C (pieceInclusion b)=pieceInclusion (originalPort L hin r hr hr' C b) := by
  rcases b with ⟨⟨⟩,b⟩
  change (⟨(),extension C.isotopy (fillingInclusion b)⟩ : Piece Unit)=⟨(),fillingInclusion (C.boundary b)⟩
  rw [extension_boundary]

def glued : Restored L ≃ₜ Restored (target r hr hr') :=
  changeGluingBoth _ _ _ _ C.exterior (originalPiece L hin r hr hr' C)
    (originalPort L hin r hr hr' C) (by rintro ⟨⟨⟩,b⟩; exact C.inner b)
    (original_seam L hin r hr hr' C)

def localAmbient : Torus ≃ₜ Torus :=
  ((restoredHomeo L).symm.trans (glued L hin r hr hr' C)).trans (restoredHomeo (target r hr hr'))

theorem local_exterior (x : Exterior L) : localAmbient L hin r hr hr' C x.val=(C.exterior x).val := by
  have h : (restoredHomeo L).symm x.val=Quot.mk _ (.inl x) := by
    apply (restoredHomeo L).injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  unfold localAmbient
  simp only [Homeomorph.trans_apply]
  rw [h]
  rfl

theorem local_inner (t : Torus) : localAmbient L hin r hr hr' C (L.tube () t)=(target r hr hr').tube () (extension C.isotopy t) := by
  have h : (restoredHomeo L).symm (L.tube () t)=Quot.mk _ (.inr ⟨(),t⟩) := by
    apply (restoredHomeo L).injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  unfold localAmbient
  simp only [Homeomorph.trans_apply]
  rw [h]
  rfl

theorem local_outer (b : Boundary) : localAmbient L hin r hr hr' C (fillingInclusion b)=fillingInclusion b := by
  change localAmbient L hin r hr hr' C (innerAttach L hin b).val=_
  rw [local_exterior,C.outer]
  rfl

theorem local_fixed (t : Torus) (ht : t∉tubeInterior) : localAmbient L hin r hr hr' C t=t := by
  have hn : ‖t.1.val‖=1 := le_antisymm (diskNorm t.1) (le_of_not_gt ht)
  let b : Boundary := (circleOf t.1.val hn,t.2)
  have he : fillingInclusion b=t := Prod.ext (Subtype.ext rfl) rfl
  rw [← he,local_outer]

variable {X : Type*} [TopologicalSpace X] [T2Space X] (Q : FramedTubes X Unit)
def ambient : X ≃ₜ X := RelativeChartMotion.ambient (CoreExteriorFraming.chart Q)
  (localAmbient L hin r hr hr' C) (local_fixed L hin r hr hr' C)

theorem ambient_fixed (x : X) (hx : x∉Q.tube () '' tubeInterior) : ambient L hin r hr hr' C Q x=x :=
  RelativeChartMotion.ambient_fixed _ _ _ x hx

variable [CompactSpace X]
theorem ambient_inner (t : Torus) : ambient L hin r hr hr' C Q ((nestedTube Q L hin).tube () t)=
    (nestedTube Q (target r hr hr') (target_in r hr hr')).tube () (extension C.isotopy t) := by
  change ambient L hin r hr hr' C Q ((CoreExteriorFraming.chart Q).map (L.tube () t))=
    (CoreExteriorFraming.chart Q).map ((target r hr hr').tube () (extension C.isotopy t))
  unfold ambient
  rw [RelativeChartMotion.ambient_on,local_inner]

theorem ambient_tube (C : MarkedCollar L hin r hr hr') :
    ambient L hin r hr hr' C Q '' range ((nestedTube Q L hin).tube ()) =
    range ((nestedTube Q (target r hr hr') (target_in r hr hr')).tube ()) := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨extension C.isotopy t,(ambient_inner L hin r hr hr' C Q t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨_,⟨(extension C.isotopy).symm t,rfl⟩,?_⟩
    rw [ambient_inner,Homeomorph.apply_symm_apply]

#print axioms localAmbient
#print axioms local_inner
#print axioms local_fixed
#print axioms ambient
#print axioms ambient_fixed
#print axioms ambient_inner
#print axioms ambient_tube
end KnotGeometry.AnnularAmbientExtension
