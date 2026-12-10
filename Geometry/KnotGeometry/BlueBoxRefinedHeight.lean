import KnotGeometry.BlueBoxRefinedParameters
import KnotGeometry.PrescribedHeightShear

/-! Heights on the independently reparametrized graph: the crossing
certificates imply compatibility of the spatial shear on every fibre. -/
noncomputable section
namespace KnotGeometry.BlueBoxRefinedHeight
open Set PolygonCycle PolygonRealization RationalPolygonRefinement
open Figure2Realizations BlueSpliceData MarkedProjectionMatching
open BlueBoxRefinedParameters

def oldHeight (x : K) : ℝ := (linkMap splice (A x)).2.2/2
def newHeight (x : K) : ℝ := (linkMap panelB (B x)).2.2

theorem oldHeight_continuous : Continuous oldHeight :=
  ((continuous_snd.comp continuous_snd).comp ((continuous_linkMap splice).comp A.continuous)).div_const _
theorem newHeight_continuous : Continuous newHeight :=
  (continuous_snd.comp continuous_snd).comp ((continuous_linkMap panelB).comp B.continuous)

theorem cross_times (c : Fin 2) (j : Edge (panelB.get c).n)
    (hj : ((panelB.get c).at j).visit≠0) :
    ∃ (i : Edge (count c)) (l : Edge (splice.get c).n),
      (target c).t i.val=j.val ∧ (source c).t i.val=l.val ∧
      ((splice.get c).at l).z=2*((panelB.get c).at j).z := by
  fin_cases c
  · rcases crossBlackCertificate j with h|h
    · exact (hj h).elim
    · exact ⟨_,_,h⟩
  · rcases crossRedCertificate j with h|h
    · exact (hj h).elim
    · exact ⟨_,_,h⟩

theorem visit_height (x : K) (v : ℤ) (hv : Visit panelB (B x) v) : oldHeight x=newHeight x := by
  rcases hv with ⟨⟨c,j⟩,he,hv,hn⟩
  have hj : ((panelB.get c).at j).visit≠0 := by
    change (start panelB ⟨c,j⟩).visit≠0
    rw [hv]; exact hn
  obtain ⟨i,l,ht,hs,hz⟩ := cross_times c j hj
  have hB : B ⟨c,vertex i⟩=vertexLink panelB ⟨c,j⟩ := by
    change (⟨c,(target c).curve (vertex i)⟩ : Parameter panelB)=⟨c,vertex j⟩
    rw [(target c).vertex_value i j ht]
  have hx : x=⟨c,vertex i⟩ := B.injective (he.trans hB.symm)
  subst x
  have hA : A ⟨c,vertex i⟩=vertexLink splice ⟨c,l⟩ := by
    change (⟨c,(source c).curve (vertex i)⟩ : Parameter splice)=⟨c,vertex l⟩
    rw [(source c).vertex_value i l hs]
  unfold oldHeight newHeight
  rw [hA,hB,PolygonRealization.vertex_value,PolygonRealization.vertex_value]
  change (((splice.get c).at l).z:ℝ)/2=((panelB.get c).at j).z
  have hh : (((splice.get c).at l).z:ℝ)=2*((panelB.get c).at j).z := by exact_mod_cast hz
  linarith

theorem difference_fibres (x y : K) (h : projected panelB B x=projected panelB B y) :
    newHeight x-oldHeight x=newHeight y-oldHeight y := by
  rcases (collision_iff panelB panelB_realized.good (B x) (B y)).mp h with he|⟨v,hv,hw⟩
  · rw [B.injective he]
  · rw [visit_height x v hv,visit_height y (-v) hw,sub_self,sub_self]

#print axioms cross_times
#print axioms visit_height
#print axioms difference_fibres
end KnotGeometry.BlueBoxRefinedHeight
