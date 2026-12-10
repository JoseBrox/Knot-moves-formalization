import KnotGeometry.TwoPointSlab

/-! Reparametrize a straight arc relative to any compact obstacle missing
its central closed subarc. The cutoff is obtained by compact separation,
so no numerical lower bound on the clearance is required. -/
noncomputable section
namespace KnotGeometry.StraightArcTransport
open Set SlabMoves

abbrev axis (s : ℝ) : Space := (0,s)
def interval (l h : ℝ) : Set Space := axis '' Icc l h

def weight (ε : ℝ) (p : Plane) : ℝ := max 0 (min 1 (1-‖p‖/ε))
theorem weight_bounds (ε : ℝ) (p : Plane) : 0≤weight ε p ∧ weight ε p≤1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem weight_zero (ε : ℝ) : weight ε 0=1 := by simp [weight]
theorem weight_off (ε : ℝ) (he : 0<ε) (p : Plane) (hp : ε≤‖p‖) : weight ε p=0 := by
  have h : 1-‖p‖/ε≤0 := by linarith [(le_div_iff₀ he).mpr (show 1*ε≤‖p‖ by simpa)]
  exact max_eq_left ((min_le_right _ _).trans h)
theorem weight_continuous (ε : ℝ) : Continuous (weight ε) := by unfold weight; fun_prop

/-- The projections of the compact obstacle in the central slab avoid
zero. Thus a single transverse cutoff vanishes on the whole obstacle. -/
theorem clearance (K : Set Space) (hc : IsCompact K) (hK : Disjoint K (interval 0 1)) :
    ∃ ε : ℝ,0<ε ∧ ∀ p∈K,p.2∈Icc (0:ℝ) 1 → ε≤‖p.1‖ := by
  let B := Prod.fst '' (K ∩ Prod.snd ⁻¹' Icc (0:ℝ) 1)
  have hb : IsCompact B := (hc.inter_right (isClosed_Icc.preimage continuous_snd)).image continuous_fst
  have h0 : (0:Plane)∉B := by
    rintro ⟨⟨p,z⟩,⟨hp,hz⟩,he⟩
    change p=0 at he; subst p
    exact Set.disjoint_left.mp hK hp ⟨z,hz,rfl⟩
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hb.isClosed.isOpen_compl 0 h0
  refine ⟨ε,hε,?_⟩
  intro p hp hz
  by_contra hn
  have hball : p.1∈Metric.ball (0:Plane) ε := by simpa [Metric.mem_ball,dist_zero_right] using lt_of_not_ge hn
  exact he hball ⟨p,⟨hp,hz⟩,rfl⟩

variable (a b c d : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1)
variable (hc : 0<c) (hcd : c<d) (hd : d<1)

def marks (ε : ℝ) (u v : ℝ) (p : Plane) : ℝ := weight ε p*u+(1-weight ε p)*v

theorem marks_continuous (ε u v : ℝ) : Continuous (marks ε u v) := by
  unfold marks
  have h := weight_continuous ε
  fun_prop

include ha hab hb hc hcd hd in
theorem marks_order (ε : ℝ) (p : Plane) :
    0<marks ε a c p ∧ marks ε a c p<marks ε b d p ∧ marks ε b d p<1 := by
  have hw := weight_bounds ε p
  unfold marks
  have h (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0<weight ε p*x+(1-weight ε p)*y := by
    by_cases hz : weight ε p=0
    · simpa [hz] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hz)) hx) (mul_nonneg (sub_nonneg.mpr hw.2) hy.le)
  refine ⟨h a c ha hc,?_,?_⟩
  · linarith [h (b-a) (d-c) (sub_pos.mpr hab) (sub_pos.mpr hcd)]
  · linarith [h (1-b) (1-d) (sub_pos.mpr hb) (sub_pos.mpr hd)]

def motion (ε : ℝ) : Space ≃ₜ Space := TwoPointSlab.homeo
  (marks ε a c) (marks ε b d) c d (marks_continuous _ _ _) (marks_continuous _ _ _)
  (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd

theorem motion_value (ε : ℝ) (p : Space) : motion a b c d ha hab hb hc hcd hd ε p=
    (p.1,TwoPointSlab.value (marks ε a c) (marks ε b d) c d p.1 p.2) := rfl

theorem motion_off (ε : ℝ) (p : Space) (hp : p.2≤0 ∨ 1≤p.2) :
    motion a b c d ha hab hb hc hcd hd ε p=p := by
  rw [motion_value,TwoPointSlab.value_off _ _ _ _ (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd _ _ hp]

theorem motion_transverse_off (ε : ℝ) (p : Space) (hp : weight ε p.1=0) :
    motion a b c d ha hab hb hc hcd hd ε p=p := by
  rw [motion_value,TwoPointSlab.value_identity _ _ _ _ hcd hd _ _]
  all_goals simp [marks,hp]

theorem motion_axis (ε : ℝ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    motion a b c d ha hab hb hc hcd hd ε (axis (a+(b-a)*t))=axis (c+(d-c)*t) := by
  rw [motion_value]
  have h := TwoPointSlab.value_affine (marks ε a c) (marks ε b d) c d
    (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd 0 t ht.1 ht.2
  simpa [axis,marks,weight_zero] using congrArg (fun z : ℝ => ((0:Plane),z)) h

theorem motion_interval (ε l h : ℝ) (hl : l≤0) (hh : 1≤h) :
    motion a b c d ha hab hb hc hcd hd ε '' interval l h=interval l h := by
  let F := TwoPointSlab.value (marks ε a c) (marks ε b d) c d 0
  have hm : StrictMono F := TwoPointSlab.value_strict _ _ _ _ (marks_continuous _ _ _) (marks_continuous _ _ _)
    (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd 0
  have hL : F l=l := TwoPointSlab.value_off _ _ _ _ (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd _ _ (Or.inl hl)
  have hH : F h=h := TwoPointSlab.value_off _ _ _ _ (marks_order a b c d ha hab hb hc hcd hd ε) hc hcd hd _ _ (Or.inr hh)
  have hcF : Continuous F := (motion a b c d ha hab hb hc hcd hd ε).continuous.snd.comp (continuous_const.prodMk continuous_id)
  have he : F '' Icc l h=Icc l h := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact ⟨hL ▸ hm.monotone hx.1,hH ▸ hm.monotone hx.2⟩
    · intro x hx
      have hx' : x∈Icc (F l) (F h) := by rwa [hL,hH]
      exact intermediate_value_Icc (by linarith) hcF.continuousOn hx'
  unfold interval
  calc
    _ = (fun x => axis (F x)) '' Icc l h := by rw [image_image]; rfl
    _ = axis '' (F '' Icc l h) := (image_image _ _ _).symm
    _ = _ := by rw [he]

include ha hab hb hc hcd hd in
/-- An ambient map of the whole space with exact interpolation on the
marked subarc, fixing the compact obstacle and preserving any longer
axis interval containing the support. -/
theorem exists_motion (K : Set Space) (hK : IsCompact K) (hdis : Disjoint K (interval 0 1)) :
    ∃ H : Space ≃ₜ Space,
      (∀ p∈K,H p=p) ∧
      (∀ t∈Icc (0:ℝ) 1,H (axis (a+(b-a)*t))=axis (c+(d-c)*t)) ∧
      (∀ l h : ℝ,l≤0 → 1≤h → H '' interval l h=interval l h) := by
  obtain ⟨ε,hε,hclear⟩ := clearance K hK hdis
  refine ⟨motion a b c d ha hab hb hc hcd hd ε,?_,motion_axis a b c d ha hab hb hc hcd hd ε,motion_interval a b c d ha hab hb hc hcd hd ε⟩
  intro p hp
  by_cases hz : p.2∈Icc (0:ℝ) 1
  · exact motion_transverse_off a b c d ha hab hb hc hcd hd ε p (weight_off ε hε _ (hclear p hp hz))
  · apply motion_off
    simp only [mem_Icc,not_and_or,not_le] at hz
    exact hz.imp le_of_lt le_of_lt

#print axioms clearance
#print axioms motion_axis
#print axioms motion_interval
#print axioms exists_motion
end KnotGeometry.StraightArcTransport
