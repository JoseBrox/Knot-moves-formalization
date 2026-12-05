import KnotGeometry.QuaternionCharacter

/-! Quantitative control of the polygon character at infinity. The
individual radial directions need not converge, but adjacent directions
become uniformly close. Each transport is then close to the identity,
and the finite product and its complex coordinate tend to 1.
The explicit epsilon bound is independent of the direction to infinity. -/
noncomputable section
namespace KnotGeometry.QuaternionFarField
open QuaternionCharacter PolygonCycle PolygonRealization
open scoped Quaternion BigOperators

theorem normalize_diff_bound (x y : Q) (hx : x≠0) (hy : y≠0) :
    ‖QuaternionCharacter.normalize x-QuaternionCharacter.normalize y‖ ≤ 2*‖x-y‖/‖y‖ := by
  have he : ‖y‖ • (QuaternionCharacter.normalize x-QuaternionCharacter.normalize y)=
      (‖y‖-‖x‖) • QuaternionCharacter.normalize x+(x-y) := by
    rw [smul_sub,sub_smul,normalize_scale y hy,normalize_scale x hx]
    abel
  have ht := norm_add_le ((‖y‖-‖x‖) • QuaternionCharacter.normalize x) (x-y)
  rw [← he,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg y),
    Real.norm_eq_abs,normalize_norm x hx,mul_one] at ht
  have hd : |‖y‖-‖x‖|≤‖x-y‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x
  apply (le_div_iff₀ (norm_pos_iff.mpr hy)).mpr
  nlinarith

theorem two_q_eq : (2:Q)=(2:ℝ) • (1:Q) := by
  calc
    (2:Q)=1+1 := one_add_one_eq_two.symm
    _=(2:ℝ) • (1:Q) := (two_smul ℝ (1:Q)).symm

theorem norm_two : ‖(2:Q)‖=2 := by
  rw [two_q_eq,norm_smul,norm_one]
  norm_num

theorem normalize_two : QuaternionCharacter.normalize (2:Q)=1 := by
  unfold QuaternionCharacter.normalize
  rw [norm_two,two_q_eq,smul_smul]
  norm_num

theorem transport_raw_diff (u v : Q) (hu : PureUnit u) :
    transportRaw u v-2= -(v-u)*u := by
  rw [neg_mul,sub_mul,pure_square hu]
  unfold transportRaw
  rw [← one_add_one_eq_two]
  abel

theorem transport_diff_bound (u v : Q) (hu : PureUnit u) (hv : v≠ -u) :
    ‖transport u v-1‖≤‖v-u‖ := by
  have h2 : (2:Q)≠0 := by
    intro h
    have hn := norm_two
    rw [h,norm_zero] at hn
    norm_num at hn
  have ht := normalize_diff_bound (transportRaw u v) (2:Q) (raw_nonzero hu hv) h2
  rw [normalize_two,transport_raw_diff u v hu,norm_mul,norm_neg,hu.2,mul_one,norm_two] at ht
  unfold transport
  linarith

theorem product_diff_bound (u : ℕ → Q) (hu : ∀ i,PureUnit (u i))
    (hn : ∀ i,u (i+1)≠ -(u i)) (d : ℝ)
    (hd : ∀ i,‖u (i+1)-u i‖≤d) (n : ℕ) :
    ‖product u n-1‖≤(n:ℝ)*d := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    let t := transport (u n) (u (n+1))
    let p := product u n
    have he : t*p-1=(t-1)*p+(p-1) := by rw [sub_mul,one_mul]; abel
    change ‖t*p-1‖≤((n+1:ℕ):ℝ)*d
    rw [he]
    calc
      _ ≤ ‖(t-1)*p‖+‖p-1‖ := norm_add_le _ _
      _ = ‖t-1‖+‖p-1‖ := by
        rw [norm_mul,show ‖p‖=1 from product_norm u hu hn n,mul_one]
      _ ≤ d+(n:ℝ)*d :=
        add_le_add ((transport_diff_bound _ _ (hu n) (hn n)).trans (hd n)) ih
      _ = _ := by push_cast; ring

theorem abs_components (q : Q) :
    |q.re|≤‖q‖ ∧ |q.imI|≤‖q‖ ∧ |q.imJ|≤‖q‖ ∧ |q.imK|≤‖q‖ := by
  have h := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at h
  have hn := norm_nonneg q
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (abs_nonneg _) hn).mp
    rw [sq_abs]
    nlinarith [sq_nonneg q.re,sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK]

theorem coord_difference (a u : Q) : coord a u-1=coord (a-1) u := by
  apply Complex.ext <;>
    simp [coord,imagDot,sub_mul]

theorem coord_bound (a u : Q) (hu : ‖u‖=1) :
    ‖coord a u‖≤4*‖a‖ := by
  obtain ⟨ha,hI,hJ,hK⟩ := abs_components a
  obtain ⟨_,uI,uJ,uK⟩ := abs_components u
  rw [hu] at uI uJ uK
  have h1 : |a.imI*u.imI|≤‖a‖ := by
    rw [abs_mul]
    exact (mul_le_mul hI uI (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have h2 : |a.imJ*u.imJ|≤‖a‖ := by
    rw [abs_mul]
    exact (mul_le_mul hJ uJ (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have h3 : |a.imK*u.imK|≤‖a‖ := by
    rw [abs_mul]
    exact (mul_le_mul hK uK (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  calc
    ‖coord a u‖ ≤ |(coord a u).re|+|(coord a u).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |a.re|+|a.imI*u.imI+a.imJ*u.imJ+a.imK*u.imK| := rfl
    _ ≤ |a.re|+(|a.imI*u.imI|+|a.imJ*u.imJ|+|a.imK*u.imK|) := by
      apply add_le_add_left
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := by linarith

theorem coord_diff_bound (a u : Q) (hu : ‖u‖=1) :
    ‖coord a u-1‖≤4*‖a-1‖ := by
  rw [coord_difference]
  exact coord_bound _ _ hu

def vertexQ (v : V) : Q := delta v (0,0,0)

theorem delta_decompose (v : V) (p : R3) :
    delta v p=vertexQ v-QuaternionCharacter.pure p := by
  apply Quaternion.ext <;> simp [delta,vertexQ,QuaternionCharacter.pure]

def vertexBound (P : Polygon) : ℝ :=
  ∑ i : Edge P.n, ‖vertexQ (P.at i)‖

theorem vertexBound_nonneg (P : Polygon) : 0≤vertexBound P :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem vertex_le (P : Polygon) (i : Edge P.n) :
    ‖vertexQ (P.at i)‖≤vertexBound P := by
  unfold vertexBound
  exact Finset.single_le_sum (f := fun i : Edge P.n => ‖vertexQ (P.at i)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem radial_diff_bound (P : Polygon) (p : Complement P)
    (hp : vertexBound P<‖QuaternionCharacter.pure p.val‖) (i j : Edge P.n) :
    ‖radial P p j-radial P p i‖≤4*vertexBound P/(‖QuaternionCharacter.pure p.val‖-vertexBound P) := by
  let B := vertexBound P
  let x := delta (P.at j) p.val
  let y := delta (P.at i) p.val
  have hdiff : x-y=vertexQ (P.at j)-vertexQ (P.at i) := by
    dsimp [x,y]
    rw [delta_decompose,delta_decompose]
    abel
  have hd : ‖x-y‖≤2*B := by
    rw [hdiff]
    have h := norm_sub_le (vertexQ (P.at j)) (vertexQ (P.at i))
    linarith [vertex_le P i,vertex_le P j]
  have hy : ‖QuaternionCharacter.pure p.val‖-B≤‖y‖ := by
    have h := norm_sub_norm_le (QuaternionCharacter.pure p.val) (vertexQ (P.at i))
    rw [norm_sub_rev,← delta_decompose] at h
    linarith [vertex_le P i]
  have hpos : 0<‖QuaternionCharacter.pure p.val‖-B := sub_pos.mpr hp
  have hB : 0≤B := vertexBound_nonneg P
  change ‖QuaternionCharacter.normalize x-QuaternionCharacter.normalize y‖≤4*B/(‖QuaternionCharacter.pure p.val‖-B)
  calc
    _ ≤ 2*‖x-y‖/‖y‖ :=
      normalize_diff_bound x y (vertex_delta_ne P p j) (vertex_delta_ne P p i)
    _ ≤ 2*(2*B)/‖y‖ := by gcongr
    _ ≤ 2*(2*B)/(‖QuaternionCharacter.pure p.val‖-B) := by gcongr
    _ = _ := by ring

/-- The factor 16 is deliberately coarse. What matters is the uniform
vanishing of the right side, not a sharp numerical estimate. -/
theorem far_field_bound (P : Polygon) (p : Complement P)
    (hp : vertexBound P<‖QuaternionCharacter.pure p.val‖) :
    ‖(polygonCharacter P p : ℂ)-1‖≤
      16*((P.n+1:ℕ):ℝ)*vertexBound P/(‖QuaternionCharacter.pure p.val‖-vertexBound P) := by
  let d := 4*vertexBound P/(‖QuaternionCharacter.pure p.val‖-vertexBound P)
  have h := product_diff_bound (directions P p)
    (fun i => radial_unit P p (edgeNat P i))
    (directions_nonantipodal P p) d
    (fun i => radial_diff_bound P p hp (edgeNat P i) (edgeNat P (i+1))) (P.n+1)
  have hh : ‖holonomy P p-1‖≤((P.n+1:ℕ):ℝ)*d := h
  change ‖coord (holonomy P p) (directions P p 0)-1‖≤_
  calc
    _ ≤ 4*‖holonomy P p-1‖ :=
      coord_diff_bound _ _ (radial_unit P p (edgeNat P 0)).2
    _ ≤ 4*(((P.n+1:ℕ):ℝ)*d) := by gcongr
    _ = _ := by unfold d; ring

theorem far_field_epsilon (P : Polygon) (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, ∀ p : Complement P, R<‖QuaternionCharacter.pure p.val‖ →
      ‖(polygonCharacter P p : ℂ)-1‖<ε := by
  let B := vertexBound P
  let K := 16*((P.n+1:ℕ):ℝ)*B
  have hB : 0≤B := vertexBound_nonneg P
  have hK : 0≤K := by positivity
  refine ⟨B+K/ε+1,?_⟩
  intro p hp
  have hdiv : 0≤K/ε := div_nonneg hK hε.le
  have h : B<‖QuaternionCharacter.pure p.val‖ := by linarith
  apply (far_field_bound P p h).trans_lt
  change K/(‖QuaternionCharacter.pure p.val‖-B)<ε
  apply (div_lt_iff₀ (sub_pos.mpr h)).mpr
  have hh : K/ε<‖QuaternionCharacter.pure p.val‖-B := by linarith
  have hm := (div_lt_iff₀ hε).mp hh
  simpa only [mul_comm] using hm

#print axioms normalize_diff_bound
#print axioms transport_diff_bound
#print axioms product_diff_bound
#print axioms abs_components
#print axioms coord_diff_bound
#print axioms delta_decompose
#print axioms radial_diff_bound
#print axioms far_field_bound
#print axioms far_field_epsilon
end KnotGeometry.QuaternionFarField
