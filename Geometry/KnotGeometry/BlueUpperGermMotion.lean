import KnotGeometry.BlueUpperChartExact

/-! Compose the four increasing coordinate germs on a common compact
box. The resulting homeomorphism agrees exactly with the actual
inverse source chart near the center and fixes the entire vertical
axis and all faces. -/
noncomputable section
namespace KnotGeometry.BlueUpperGermMotion
open Set BoxGermExtension FibreGermExtension BlueUpperChartGerms BlueUpperChartExact
open scoped Topology
set_option maxHeartbeats 2000000

def permU (b : ℝ) : Box b ≃ₜ Box b where
  toFun p := ((p.1.2,p.2),p.1.1)
  invFun p := ((p.2,p.1.1),p.1.2)
  left_inv := by rintro ⟨⟨u,v⟩,l⟩; rfl
  right_inv := by rintro ⟨⟨u,v⟩,l⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def permV (b : ℝ) : Box b ≃ₜ Box b where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨u,v⟩,l⟩; rfl
  right_inv := by rintro ⟨⟨u,v⟩,l⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem permU_cube (b a : ℝ) (p : Box b) (hp : cube a (coords p)) : cube a (coords (permU b p)) :=
  ⟨hp.2.1,hp.2.2,hp.1⟩
theorem permV_cube (b a : ℝ) (p : Box b) (hp : cube a (coords p)) : cube a (coords (permV b p)) :=
  ⟨hp.1,hp.2.2,hp.2.1⟩

theorem permU_inside (b : ℝ) (p : Box b) : inside (permU b p) ↔ inside p := by
  change (|p.1.2.val|<b ∧ |p.2.val|<b ∧ |p.1.1.val|<b)↔_
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
theorem permV_inside (b : ℝ) (p : Box b) : inside (permV b p) ↔ inside p := by
  change (|p.1.1.val|<b ∧ |p.2.val|<b ∧ |p.1.2.val|<b)↔_
  exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩

def moveU {b : ℝ} {f : Point → ℝ} (A : Localized b f) : Box b ≃ₜ Box b :=
  (permU b).trans (A.H.trans (permU b).symm)
def moveV {b : ℝ} {f : Point → ℝ} (A : Localized b f) : Box b ≃ₜ Box b :=
  (permV b).trans (A.H.trans (permV b).symm)

theorem moveU_exact {b : ℝ} {f : Point → ℝ} (A : Localized b f) (p : Box b) (hp : cube A.a (coords p)) :
    coords (moveU A p)=((f ((p.1.2.val,p.2.val),p.1.1.val),p.1.2.val),p.2.val) := by
  have h := A.exact_on (permU b p) (permU_cube b A.a p hp)
  exact congrArg (fun q : Point => ((q.2,q.1.1),q.1.2)) h

theorem moveV_exact {b : ℝ} {f : Point → ℝ} (A : Localized b f) (p : Box b) (hp : cube A.a (coords p)) :
    coords (moveV A p)=((p.1.1.val,f ((p.1.1.val,p.2.val),p.1.2.val)),p.2.val) := by
  have h := A.exact_on (permV b p) (permV_cube b A.a p hp)
  exact congrArg (fun q : Point => ((q.1.1,q.2),q.1.2)) h

theorem moveU_fixed {b : ℝ} {f : Point → ℝ} (A : Localized b f) (p : Box b) (hp : ¬inside p) : moveU A p=p := by
  change (permU b).symm (A.H (permU b p))=p
  rw [A.fixed _ (fun h => hp ((permU_inside b p).mp h)),Homeomorph.symm_apply_apply]
theorem moveV_fixed {b : ℝ} {f : Point → ℝ} (A : Localized b f) (p : Box b) (hp : ¬inside p) : moveV A p=p := by
  change (permV b).symm (A.H (permV b p))=p
  rw [A.fixed _ (fun h => hp ((permV_inside b p).mp h)),Homeomorph.symm_apply_apply]

theorem moveU_axis {b : ℝ} {f : Point → ℝ} (A : Localized b f) (hf : ∀ t,f ((0,t),0)=0)
    (p : Box b) (h₁ : p.1.1.val=0) (h₂ : p.1.2.val=0) : moveU A p=p := by
  change (permU b).symm (A.H (permU b p))=p
  rw [A.fixed_zero _ h₁ (by change f ((clip A.a p.1.2.val,clip A.a p.2.val),0)=0
                            rw [h₂,clip_eq A.a 0 ⟨by linarith [A.pos],A.pos.le⟩]
                            exact hf _),Homeomorph.symm_apply_apply]

theorem moveV_axis {b : ℝ} {f : Point → ℝ} (A : Localized b f) (hf : ∀ t,f ((0,t),0)=0)
    (p : Box b) (h₁ : p.1.1.val=0) (h₂ : p.1.2.val=0) : moveV A p=p := by
  change (permV b).symm (A.H (permV b p))=p
  rw [A.fixed_zero _ h₂ (by change f ((clip A.a p.1.1.val,clip A.a p.2.val),0)=0
                            rw [h₁,clip_eq A.a 0 ⟨by linarith [A.pos],A.pos.le⟩]
                            exact hf _),Homeomorph.symm_apply_apply]

theorem moveL_axis {b : ℝ} {f : Point → ℝ} (A : Localized b f) (hf : ∀ t,f ((0,0),t)=t)
    (p : Box b) (h₁ : p.1.1.val=0) (h₂ : p.1.2.val=0) : A.H p=p := by
  apply A.fixed_fibre
  intro x hx
  rw [h₁,h₂,clip_eq A.a 0 ⟨by linarith [A.pos],A.pos.le⟩]
  exact hf x

/-- Continuity at the origin gives one smaller closed box fitting any
specified open target box. -/
theorem small_box (F : Point → Point) (hF : Continuous F) (h0 : F ((0,0),0)=((0,0),0)) (a : ℝ) (ha : 0<a) :
    ∃ d : ℝ,0<d ∧ ∀ p,cube d p → cube a (F p) := by
  let U : Set Point := Metric.ball ((0,0),0) a
  have hU : IsOpen (F ⁻¹' U) := Metric.isOpen_ball.preimage hF
  have h : ((0,0),0)∈F ⁻¹' U := by change F ((0,0),0)∈U; rw [h0]; exact Metric.mem_ball_self ha
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hU ((0,0),0) h
  refine ⟨e/2,by positivity,?_⟩
  intro p hp
  have hh : dist p ((0,0),0)<e := by
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    simp only [Real.dist_eq,sub_zero]
    exact ⟨⟨hp.1.trans_lt (by linarith),hp.2.1.trans_lt (by linarith)⟩,hp.2.2.trans_lt (by linarith)⟩
  have heq : F p∈U := hball hh
  change dist (F p) ((0,0),0)<a at heq
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at heq
  simp only [Real.dist_eq,sub_zero] at heq
  exact ⟨heq.1.1.le,heq.1.2.le,heq.2.le⟩

theorem cube_mono {a b : ℝ} (h : a≤b) {p : Point} (hp : cube a p) : cube b p :=
  ⟨hp.1.trans h,hp.2.1.trans h,hp.2.2.trans h⟩

structure Model (b : ℝ) where
  H : Box b ≃ₜ Box b
  d : ℝ
  pos : 0<d
  small : d<b
  fixed : ∀ p,¬inside p → H p=p
  axis : ∀ p : Box b,p.1.1.val=0 → p.1.2.val=0 → H p=p
  exact_on : ∀ p,cube d (coords p) → coords (H p)=germ (coords p)

theorem model_exists (b : ℝ) (hb : 0<b) : Nonempty (Model b) := by
  obtain ⟨A⟩ := localize b hb roundU roundU_continuous (roundU_axis 0) (fun p _ _ => roundU_strict p)
  obtain ⟨B⟩ := localize b hb roundV roundV_continuous (roundV_axis 0) (fun p _ _ => roundV_strict p)
  obtain ⟨C⟩ := localize b hb warpV warpV_continuous (warpV_axis 0) (fun p _ _ => (warpV_strict p).strictMonoOn _)
  obtain ⟨D⟩ := localize b hb flattenL flattenL_continuous (flattenL_axis 0) (fun p _ _ => (flattenL_strict p).strictMonoOn _)
  obtain ⟨d₁,hd₁,h₁⟩ := small_box first first_continuous (first_axis 0) B.a B.pos
  obtain ⟨d₂,hd₂,h₂⟩ := small_box (second ∘ first) (second_continuous.comp first_continuous) (by change second (first ((0,0),0))=_; rw [first_axis,second_axis]) C.a C.pos
  obtain ⟨d₃,hd₃,h₃⟩ := small_box (third ∘ second ∘ first) (third_continuous.comp (second_continuous.comp first_continuous)) (by change third (second (first ((0,0),0)))=_; rw [first_axis,second_axis,third_axis]) D.a D.pos
  let d := min A.a (min d₁ (min d₂ d₃))
  have hd : 0<d := lt_min A.pos (lt_min hd₁ (lt_min hd₂ hd₃))
  let H := (moveU A).trans ((moveV B).trans ((moveV C).trans D.H))
  refine ⟨⟨H,d,hd,(min_le_left _ _).trans_lt A.small,?_,?_,?_⟩⟩
  · intro p hp
    change D.H (moveV C (moveV B (moveU A p)))=p
    rw [moveU_fixed A p hp,moveV_fixed B p hp,moveV_fixed C p hp,D.fixed p hp]
  · intro p hx hy
    change D.H (moveV C (moveV B (moveU A p)))=p
    rw [moveU_axis A roundU_axis p hx hy,moveV_axis B roundV_axis p hx hy,
      moveV_axis C warpV_axis p hx hy,moveL_axis D flattenL_axis p hx hy]
  · intro p hp
    let p₁ := moveU A p
    let p₂ := moveV B p₁
    let p₃ := moveV C p₂
    have he₁ : coords p₁=first (coords p) := moveU_exact A p (cube_mono (min_le_left _ _) hp)
    have he₂ : coords p₂=second (coords p₁) := by
      apply moveV_exact B p₁
      rw [he₁]
      exact h₁ _ (cube_mono ((min_le_right _ _).trans (min_le_left _ _)) hp)
    have he₃ : coords p₃=third (coords p₂) := by
      apply moveV_exact C p₂
      rw [he₂,he₁]
      exact h₂ _ (cube_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp)
    have he₄ : coords (D.H p₃)=fourth (coords p₃) := by
      apply D.exact_on
      rw [he₃,he₂,he₁]
      exact h₃ _ (cube_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hp)
    change coords (D.H p₃)=_
    rw [he₄,he₃,he₂,he₁]
    rfl

#print axioms moveU_exact
#print axioms moveV_exact
#print axioms moveU_axis
#print axioms moveV_axis
#print axioms moveL_axis
#print axioms small_box
#print axioms model_exists
end KnotGeometry.BlueUpperGermMotion
