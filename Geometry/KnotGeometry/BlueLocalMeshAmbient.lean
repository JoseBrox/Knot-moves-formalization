import KnotGeometry.BlueLocalMeshSource
import KnotGeometry.BlueLocalMeshTarget

/-! Concrete local planar comparison on the normalized rectangle.
All boundary labels are fixed, including the four attaching points.
The map is affine on every marked subarc, not merely on vertices. -/
noncomputable section
namespace KnotGeometry.BlueLocalMeshAmbient
open Set PlanarMeshGluing PlanarMeshCover PlanarMeshSquare
open PlanarMeshSubdividedBoundary PlanarMeshLocalCertificate PlanarMeshIntegerCertificate
open BlueLocalMeshData
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

abbrev SP := realPoint BlueLocalMeshSource.den BlueLocalMeshSource.p
abbrev TP := realPoint BlueLocalMeshTarget.den BlueLocalMeshTarget.p

def geomBoundary : List PlanarMeshCover.Edge :=
  [((0,0),(10,0)),((10,0),(20,0)),((20,0),(20,5/3)),((20,5/3),(20,55/3)),
   ((20,55/3),(20,20)),((20,20),(0,20)),((0,20),(0,55/3)),((0,55/3),(0,0))]

theorem source_boundary : bd.map (edgeMap SP)=geomBoundary := by
  have h0 : SP 0=(0,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (0,0))=(0,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h1 : SP 1=(10,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (19320,0))=(10,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h2 : SP 2=(20,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (38640,0))=(20,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h3 : SP 3=(20,5/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (38640,3220))=(20,5/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h4 : SP 4=(20,55/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (38640,35420))=(20,55/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h5 : SP 5=(20,20) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (38640,38640))=(20,20)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h6 : SP 6=(0,20) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (0,38640))=(0,20)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h7 : SP 7=(0,55/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 1932 (0,35420))=(0,55/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  simp only [bd,edgeMap,List.map_cons,List.map_nil,geomBoundary,h0,h1,h2,h3,h4,h5,h6,h7]

theorem target_boundary : bd.map (edgeMap TP)=geomBoundary := by
  have h0 : TP 0=(0,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (0,0))=(0,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h1 : TP 1=(10,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (210,0))=(10,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h2 : TP 2=(20,0) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (420,0))=(20,0)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h3 : TP 3=(20,5/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (420,35))=(20,5/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h4 : TP 4=(20,55/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (420,385))=(20,55/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h5 : TP 5=(20,20) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (420,420))=(20,20)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h6 : TP 6=(0,20) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (0,420))=(0,20)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  have h7 : TP 7=(0,55/3) := by
    change PlanarMeshRational.realPoint (PlanarMeshInteger.unscale 21 (0,385))=(0,55/3)
    norm_num [PlanarMeshRational.realPoint,PlanarMeshInteger.unscale]
  simp only [bd,edgeMap,List.map_cons,List.map_nil,geomBoundary,h0,h1,h2,h3,h4,h5,h6,h7]

theorem sideX {a b k : ℝ} (p : Point) (hp : p.1≠k) : p∉segment ℝ (k,a) (k,b) := by
  rw [segment_eq_image]
  rintro ⟨t,ht,he⟩
  apply hp
  rw [← he]
  change (1-t)*k+t*k=k
  ring

theorem sideY {a b k : ℝ} (p : Point) (hp : p.2≠k) : p∉segment ℝ (a,k) (b,k) := by
  rw [segment_eq_image]
  rintro ⟨t,ht,he⟩
  apply hp
  rw [← he]
  change (1-t)*k+t*k=k
  ring

theorem geom_degree (p : Point) (hp : p∈openSquare 20) : (geomBoundary.map (angle p)).sum=2*Real.pi := by
  have h0 := boundary_degree 20 (by norm_num) p hp
  have hx0 : p.1≠0 := ne_of_gt hp.1.1
  have hx1 : p.1≠20 := ne_of_lt hp.1.2
  have hy0 : p.2≠0 := ne_of_gt hp.2.1
  have hb : (10,0)∈segment ℝ ((0,0):Point) (20,0) := by
    rw [segment_eq_image]; exact ⟨1/2,by norm_num,by norm_num⟩
  have hr : (20,5/3)∈segment ℝ ((20,0):Point) (20,20) := by
    rw [segment_eq_image]; exact ⟨1/12,by norm_num,by norm_num⟩
  have hr' : (20,55/3)∈segment ℝ ((20,5/3):Point) (20,20) := by
    rw [segment_eq_image]; exact ⟨10/11,by norm_num,by norm_num⟩
  have hl : (0,55/3)∈segment ℝ ((0,20):Point) (0,0) := by
    rw [segment_eq_image]; exact ⟨1/12,by norm_num,by norm_num⟩
  have h1 := angle_split p _ _ _ hb (sideY p hy0)
  have h2 := angle_split p _ _ _ hr (sideX p hx1)
  have h3 := angle_split p _ _ _ hr' (sideX p hx1)
  have h4 := angle_split p _ _ _ hl (sideX p hx0)
  simp only [geomBoundary,boundary,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h0 ⊢
  linarith

theorem source_cover : CoveredEmbedding 20 faces SP := by
  have hdet := det_from_rows _ _ (PlanarMeshInteger.checkTree_sound _ _ BlueLocalMeshSource.wf_full) BlueLocalMeshSource.det_check
  rw [BlueLocalMeshSource.faces_eq] at hdet
  apply covered 20 BlueLocalMeshSource.den (by norm_num) (by decide +kernel) BlueLocalMeshSource.p faces bd BlueLocalMeshSource.fullTree
    (by rw [BlueLocalMeshSource.faces_eq]) BlueLocalMeshSource.sep_full hdet BlueLocalMeshSource.bounds balance
  intro p hp
  rw [source_boundary,geom_degree p hp]
  positivity

theorem target_cover : CoveredEmbedding 20 faces TP := by
  have hdet := det_from_rows _ _ (PlanarMeshInteger.checkTree_sound _ _ BlueLocalMeshTarget.wf_full) BlueLocalMeshTarget.det_check
  rw [BlueLocalMeshTarget.faces_eq] at hdet
  apply covered 20 BlueLocalMeshTarget.den (by norm_num) (by decide +kernel) BlueLocalMeshTarget.p faces bd BlueLocalMeshTarget.fullTree
    (by rw [BlueLocalMeshTarget.faces_eq]) BlueLocalMeshTarget.sep_full hdet BlueLocalMeshTarget.bounds balance
  intro p hp
  rw [target_boundary,geom_degree p hp]
  positivity

theorem fixed_boundary (v : V) (hv : SP v∉openSquare 20) : TP v=SP v := by
  fin_cases v <;> norm_num [realPoint,actualPoint,PlanarMeshInteger.unscale,PlanarMeshRational.realPoint,BlueLocalMeshSource.p,BlueLocalMeshSource.den,
    BlueLocalMeshTarget.p,BlueLocalMeshTarget.den,openSquare,Set.mem_prod,Set.mem_Ioo] at hv ⊢

def toSquare : Point ≃ₜ Point where
  toFun p := (p.1-20,(p.2-90)/6)
  invFun p := (p.1+20,6*p.2+90)
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def boxInterior : Set Point := Ioo (20:ℝ) 40 ×ˢ Ioo (90:ℝ) 210

theorem square_iff (p : Point) : toSquare p∈openSquare 20 ↔ p∈boxInterior := by
  rcases p with ⟨x,y⟩
  change ((0<x-20 ∧ x-20<20) ∧ (0<(y-90)/6 ∧ (y-90)/6<20))↔((20<x ∧ x<40) ∧ (90<y ∧ y<210))
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem unsquare_mix (a b : Point) (t : ℝ) :
    toSquare.symm (PlanarMeshArcTransport.mix a b t)=PlanarMeshArcTransport.mix (toSquare.symm a) (toSquare.symm b) t := by
  rcases a with ⟨x,y⟩; rcases b with ⟨u,v⟩
  unfold PlanarMeshArcTransport.mix
  apply Prod.ext <;> change _ = _ <;> simp [toSquare] <;> ring

/-- Genuine plane homeomorphism fixing every point outside the physical
comparison rectangle, acting on each full marked mesh edge. -/
theorem local_planar_comparison : ∃ H : Point ≃ₜ Point,
    (∀ p,p∉boxInterior → H p=p) ∧
    ∀ a b : V,(∃ f∈faces,a∈vertices f ∧ b∈vertices f) → ∀ t : ↥(Set.Icc (0:ℝ) 1),
      H (PlanarMeshArcTransport.mix (toSquare.symm (SP a)) (toSquare.symm (SP b)) t.val)=
        PlanarMeshArcTransport.mix (toSquare.symm (TP a)) (toSquare.symm (TP b)) t.val := by
  obtain ⟨H,hfixed,hH⟩ := PlanarMeshSubdividedBoundary.ambient_affine_edges 20 faces SP TP source_cover target_cover fixed_boundary
  refine ⟨toSquare.trans (H.trans toSquare.symm),?_,?_⟩
  · intro p hp
    change toSquare.symm (H (toSquare p))=p
    rw [hfixed _ (fun h => hp ((square_iff p).mp h)),Homeomorph.symm_apply_apply]
  · intro a b hab t
    rw [← unsquare_mix,← unsquare_mix]
    change toSquare.symm (H (toSquare (toSquare.symm (PlanarMeshArcTransport.mix (SP a) (SP b) t.val))))=_
    rw [Homeomorph.apply_symm_apply,hH a b hab t]

#print axioms source_boundary
#print axioms target_boundary
#print axioms geom_degree
#print axioms source_cover
#print axioms target_cover
#print axioms fixed_boundary
#print axioms local_planar_comparison
end KnotGeometry.BlueLocalMeshAmbient
