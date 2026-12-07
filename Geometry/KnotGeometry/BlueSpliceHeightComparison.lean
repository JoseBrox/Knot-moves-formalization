import KnotGeometry.BlueSpliceGraphMatching
import KnotGeometry.VerticalHeightShear

/-! The splice and independent B have identical marked crossing
heights after halving the splice heights. Consequently the remaining
height difference descends to the actual planar graph and extends to
an ambient vertical shear. Only the planar graph extension is needed
for a full ambient comparison of these two polygonal links. -/
noncomputable section
namespace KnotGeometry.BlueSpliceHeightComparison
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueSpliceData BlueSpliceRealization BlueSpliceGraphMatching
open MarkedPolygonParameters MarkedProjectionMatching VerticalHeightShear
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def oldHeight (x : K) : ℝ := (linkMap splice (A x)).2.2/2
def newHeight (x : K) : ℝ := (linkMap panelB (B x)).2.2

theorem oldHeight_continuous : Continuous oldHeight :=
  ((continuous_snd.comp continuous_snd).comp ((continuous_linkMap splice).comp A.continuous)).div_const _
theorem newHeight_continuous : Continuous newHeight :=
  (continuous_snd.comp continuous_snd).comp ((continuous_linkMap panelB).comp B.continuous)

theorem height_certificate : ∀ (i : Fin 2) (j : Edge (count i)),
    ((splice.get i).at (marked (spliceMark i) j)).z=2*((panelB.get i).at (marked (panelMark i) j)).z := by decide +kernel

theorem marked_height (i : Fin 2) (j : Edge (count i)) : oldHeight ⟨i,vertex j⟩=newHeight ⟨i,vertex j⟩ := by
  have h := height_certificate i j
  change (linkMap splice ⟨i,curve (spliceMark i) (vertex j)⟩).2.2/2=
    (linkMap panelB ⟨i,curve (panelMark i) (vertex j)⟩).2.2
  rw [curve_vertex,curve_vertex]
  change (linkMap splice (vertexLink splice ⟨i,marked (spliceMark i) j⟩)).2.2/2=
    (linkMap panelB (vertexLink panelB ⟨i,marked (panelMark i) j⟩)).2.2
  rw [vertex_value,vertex_value]
  change (((splice.get i).at (marked (spliceMark i) j)).z:ℝ)/2=((panelB.get i).at (marked (panelMark i) j)).z
  have he : (((splice.get i).at (marked (spliceMark i) j)).z:ℝ)=2*((panelB.get i).at (marked (panelMark i) j)).z := by exact_mod_cast h
  linarith

theorem visit_height (x : K) (v : ℤ) (hv : Visit panelB (B x) v) : oldHeight x=newHeight x := by
  rcases x with ⟨i,x⟩
  have he : Visit panelB (param panelB count panelMark ⟨i,x⟩) v := hv
  obtain ⟨j,rfl,_⟩ := (visit_iff panelB count panelMark i x v).mp he
  exact marked_height i j

theorem difference_fibres (x y : K) (h : projected panelB B x=projected panelB B y) :
    newHeight x-oldHeight x=newHeight y-oldHeight y := by
  have he := (collision_iff panelB panelB_realized.good (B x) (B y)).mp h
  rcases he with he|⟨v,hv,hw⟩
  · rw [B.injective he]
  · rw [visit_height x v hv,visit_height y (-v) hw,sub_self,sub_self]

theorem height_shear : ∃ H : (R2 × ℝ) ≃ₜ (R2 × ℝ), (∀ x,(H x).1=x.1) ∧
    ∀ x,H (projected panelB B x,oldHeight x)=(projected panelB B x,newHeight x) :=
  ambient_lift (projected panelB B) (projected_continuous panelB B) oldHeight newHeight oldHeight_continuous newHeight_continuous difference_fibres

def productCoordinates : R3 ≃ₜ (R2 × ℝ) where
  toFun p := ((p.1,p.2.1),p.2.2)
  invFun p := (p.1.1,p.1.2,p.2)
  left_inv := by rintro ⟨x,y,z⟩; rfl
  right_inv := by rintro ⟨⟨x,y⟩,z⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def halfHeight : ℝ ≃ₜ ℝ where
  toFun z := z/2
  invFun z := 2*z
  left_inv := by intro z; ring
  right_inv := by intro z; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The spatial comparison requires only the actual plane extension
of the already verified marked graph map. Heights on whole strands
are accounted for by a genuine ambient homeomorphism. -/
theorem ambient_from_planar (F : R2 ≃ₜ R2)
    (hF : ∀ x : K,F (projected splice A x)=projected panelB B x) :
    ∃ H : R3 ≃ₜ R3,∀ x : K,H (linkMap splice (A x))=linkMap panelB (B x) := by
  obtain ⟨G,_,hG⟩ := height_shear
  refine ⟨productCoordinates.trans ((F.prodCongr halfHeight).trans (G.trans productCoordinates.symm)),?_⟩
  intro x
  apply productCoordinates.injective
  change productCoordinates (productCoordinates.symm (G (F (projected splice A x),oldHeight x)))=(projected panelB B x,newHeight x)
  rw [Homeomorph.apply_symm_apply,hF,hG]

#print axioms height_certificate
#print axioms marked_height
#print axioms difference_fibres
#print axioms height_shear
#print axioms ambient_from_planar
end KnotGeometry.BlueSpliceHeightComparison
