import KnotGeometry.BlueBoxMeshPlanar

/-! A genuine oriented normal slice of the augmented red edge. The two
adjacent triangles have different transverse slopes; both are positive.
The strip correction leaves this whole transverse interval unchanged. -/
noncomputable section
namespace KnotGeometry.BlueRedMeshSlice
open Set PolygonRealization BlueBoxMeshArcs PlanarMeshGluing
open BlueIndependentStripCharts SmoothStripChart
open scoped BigOperators
abbrev V := BlueBoxMeshData.V

def weights (a b c : V) (x y z : ℝ) (v : V) : ℝ :=
  (if v=a then x else 0)+(if v=b then y else 0)+(if v=c then z else 0)

private theorem weights_domain (a b c : V) (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hs : x+y+z=1) (f : Face V)
    (ha : a∈vertices f) (hb : b∈vertices f) (hc : c∈vertices f) :
    weights a b c x y z∈faceDomain (vertices f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v; unfold weights; split <;> split <;> split <;> linarith
  · simpa [weights,Finset.sum_add_distrib] using hs
  · intro v hv
    have hna : v≠a := fun h => hv (h.symm ▸ ha)
    have hnb : v≠b := fun h => hv (h.symm ▸ hb)
    have hnc : v≠c := fun h => hv (h.symm ▸ hc)
    simp [weights,hna,hnb,hnc]

private theorem eval_weights (p : V → R2) (a b c : V) (x y z : ℝ) :
    evaluate p (weights a b c x y z)=x•p a+y•p b+z•p c := by
  simp [evaluate,weights,add_smul,Finset.sum_add_distrib,Finset.sum_ite_eq']

private theorem points : RP 17=(130,130) ∧ RP 36=(120,130) ∧ RP 35=(120,100) ∧ RP 18=(130,140) ∧
    RQ 17=(100,100) ∧ RQ 36=(100,110) ∧ RQ 35=(50,110) ∧ RQ 18=(110,100) := by
  have h : SP 17=(130,130) ∧ SP 36=(120,130) ∧ SP 35=(120,100) ∧ SP 18=(130,140) ∧
    TP 17=(100,100) ∧ TP 36=(100,110) ∧ TP 35=(50,110) ∧ TP 18=(110,100) := by decide +kernel
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  change PlanarMeshRational.realPoint (SP 17)=_ ∧ PlanarMeshRational.realPoint (SP 36)=_ ∧ PlanarMeshRational.realPoint (SP 35)=_ ∧ PlanarMeshRational.realPoint (SP 18)=_ ∧ PlanarMeshRational.realPoint (TP 17)=_ ∧ PlanarMeshRational.realPoint (TP 36)=_ ∧ PlanarMeshRational.realPoint (TP 35)=_ ∧ PlanarMeshRational.realPoint (TP 18)=_
  rw [h0,h1,h2,h3,h4,h5,h6,h7]; norm_num [PlanarMeshRational.realPoint]

def bend (u : ℝ) : ℝ := if 0≤u then (3/5)*u else u

theorem bend_sign (u : ℝ) (hu : u≠0) : 0<u*bend u := by
  unfold bend; split <;> nlinarith [sq_pos_of_ne_zero hu]

theorem bend_zero : bend 0=0 := by simp [bend]

theorem bend_continuous : Continuous bend := by
  have h : bend = fun u : ℝ => u-(2/5)*max u 0 := by
    funext u; unfold bend; split
    · rw [max_eq_left (by assumption)]; ring
    · rw [max_eq_right (by linarith)]; ring
  rw [h]; fun_prop

variable (fs : List (Face V))
variable (hpos : ((17,36,35) : Face V)∈fs) (hneg : ((36,17,18) : Face V)∈fs)
variable (G : R2 ≃ₜ R2) (hG : ∀ w : domain fs,G (evaluate RP w.val)=evaluate RQ w.val)

include hpos hneg hG in
/-- The actual PL mesh maps one full transverse interval, with the
orientation determined by exact barycentric coordinates on both faces. -/
theorem normal_line (u : ℝ) (hu : |u|≤1) : G (125,130-bend u)=(100-u,105) := by
  rcases points with ⟨p0,p1,p2,p3,q0,q1,q2,q3⟩
  unfold bend
  split
  · rename_i h
    let w := weights 17 36 35 (1/2) (1/2-u/50) (u/50)
    have hw : w∈domain fs := by
      refine mem_iUnion.mpr ⟨(17,36,35),mem_iUnion.mpr ⟨hpos,?_⟩⟩
      exact weights_domain 17 36 35 (1/2) (1/2-u/50) (u/50) (by norm_num) (by linarith [(abs_le.mp hu).2]) (by positivity) (by ring) (17,36,35) (by decide) (by decide) (by decide)
    have hp : evaluate RP w=(125,130-(3/5)*u) := by
      rw [show w=weights 17 36 35 (1/2) (1/2-u/50) (u/50) from rfl,eval_weights,p0,p1,p2]
      ext <;> simp <;> ring
    have hq : evaluate RQ w=(100-u,105) := by
      rw [show w=weights 17 36 35 (1/2) (1/2-u/50) (u/50) from rfl,eval_weights,q0,q1,q2]
      ext <;> simp <;> ring
    have he := hG ⟨w,hw⟩
    change G (evaluate RP w)=evaluate RQ w at he
    rwa [hp,hq] at he
  · rename_i h
    let w := weights 36 17 18 (1/2) (1/2+u/10) (-u/10)
    have hw : w∈domain fs := by
      refine mem_iUnion.mpr ⟨(36,17,18),mem_iUnion.mpr ⟨hneg,?_⟩⟩
      exact weights_domain 36 17 18 (1/2) (1/2+u/10) (-u/10) (by norm_num) (by linarith [(abs_le.mp hu).1]) (by linarith) (by ring) (36,17,18) (by decide) (by decide) (by decide)
    have hp : evaluate RP w=(125,130-u) := by
      rw [show w=weights 36 17 18 (1/2) (1/2+u/10) (-u/10) from rfl,eval_weights,p1,p0,p3]
      ext <;> simp <;> ring
    have hq : evaluate RQ w=(100-u,105) := by
      rw [show w=weights 36 17 18 (1/2) (1/2+u/10) (-u/10) from rfl,eval_weights,q1,q0,q3]
      ext <;> simp <;> ring
    have he := hG ⟨w,hw⟩
    change G (evaluate RP w)=evaluate RQ w at he
    rwa [hp,hq] at he

include hpos hneg hG in
theorem amended_normal_line (P : R2 ≃ₜ R2) (hP : ∀ p,G p∉stripB → P p=G p) (u : ℝ) (hu : |u|≤1) :
    P (125,130-bend u)=(100-u,105) := by
  rw [hP _ ?_,normal_line fs hpos hneg G hG u hu]
  rw [normal_line fs hpos hneg G hG u hu]
  intro hp
  have hh : 100-u≤(61:ℝ) := hp.2.2
  linarith [(abs_le.mp hu).2]

#print axioms bend_sign
#print axioms bend_continuous
#print axioms normal_line
#print axioms amended_normal_line
end KnotGeometry.BlueRedMeshSlice
