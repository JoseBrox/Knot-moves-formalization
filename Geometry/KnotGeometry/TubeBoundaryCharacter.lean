import KnotGeometry.RedExteriorIdentification
import KnotGeometry.GlobalFraming
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Derive the boundary character of a continuous map defined on an
entire tube from its winding on the core, rather than assuming a
boundary-character formula. Uniform continuity on a compact homotopy
domain permits a finite succession of real phase corrections.

The application to the actual surviving source has the single
remaining geometric tube hypothesis: a continuous tube map whose
core is the already certified black polygon in its exterior.
-/
noncomputable section
namespace KnotGeometry.TubeBoundaryCharacter
open Set GlobalFraming FramingWinding FramingCoordinates
open GraphPhaseComparison
open SphericalRedTube RedExteriorIdentification
open GraphMeridian (BlackDomain blackLoop)

abbrev I := ↥(Icc (0:ℝ) 1)

def step (n j : ℕ) : I :=
  ⟨min 1 ((j:ℝ)/n),le_min (by norm_num) (by positivity), min_le_left _ _⟩

theorem step_val {n j : ℕ} (hn : 0<n) (hj : j≤n) :
    (step n j).val=(j:ℝ)/n := by
  apply min_eq_right
  exact (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr (by exact_mod_cast hj)

theorem step_zero (n : ℕ) : (step n 0).val=0 := by simp [step]

theorem step_end {n : ℕ} (hn : 0<n) : (step n n).val=1 := by
  rw [step_val hn le_rfl,div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)]

theorem step_dist {n j : ℕ} (hn : 0<n) (hj : j<n) :
    dist (step n (j+1)) (step n j)=1/(n:ℝ) := by
  change dist (step n (j+1)).val (step n j).val=_
  rw [Real.dist_eq,step_val hn (Nat.succ_le_of_lt hj),step_val hn hj.le]
  push_cast
  rw [show ((j:ℝ)+1)/(n:ℝ)-(j:ℝ)/n=1/n by ring,abs_of_nonneg (by positivity)]

theorem close_not_opposite (u v : Circle) (h : dist u v<1) :
    (u:ℂ)≠ -(v:ℂ) := by
  intro he
  change dist (u:ℂ) (v:ℂ)<1 at h
  rw [dist_eq_norm,he,show -(v:ℂ)-(v:ℂ)=(-2:ℂ)*(v:ℂ) by ring,norm_mul,circleNorm] at h
  norm_num at h

/-- A compact homotopy into the circle changes its endpoints by a
continuous real phase. Each step uses the proved non-antipodal lift. -/
theorem homotopy_correction {X : Type*} [MetricSpace X] [CompactSpace X]
    (H : I × X → Circle) (hH : Continuous H) :
    ∃ a : X → ℝ, Continuous a ∧ ∀ x,
      H (⟨1,by norm_num⟩,x)=H (⟨0,by norm_num⟩,x)*unitExp (a x) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hH) 1 (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hn : 0<N := by
    have hh := div_pos (by norm_num : (0:ℝ)<1) hδ
    exact_mod_cast (hh.trans hN)
  have hsmall : 1/(N:ℝ)<δ := by
    have hpos : 0<(N:ℝ) := by exact_mod_cast hn
    apply (div_lt_iff₀ hpos).mpr
    have he := (div_lt_iff₀ hδ).mp hN
    linarith
  let G (j : ℕ) (x : X) := H (step N j,x)
  have hG (j : ℕ) : Continuous (G j) := hH.comp (continuous_const.prodMk continuous_id)
  have he (j : ℕ) (hj : j<N) (x : X) : (G (j+1) x:ℂ)≠ -(G j x:ℂ) := by
    apply close_not_opposite
    apply hd
    rw [Prod.dist_eq,dist_self,step_dist hn hj,max_eq_left (by positivity)]
    exact hsmall
  have hex : ∀ j≤N, ∃ a : X → ℝ, Continuous a ∧ ∀ x, G j x=G 0 x*unitExp (a x) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ => 0,continuous_const,fun x => by simp [unitExp]⟩
    | succ j ih =>
      intro hj
      have hj' : j<N := Nat.lt_of_succ_le hj
      obtain ⟨a,ha,ha'⟩ := ih hj'.le
      obtain ⟨b,hb,hb'⟩ := continuous_phase_correction (G (j+1)) (G j)
        (hG _) (hG _) (he j hj')
      refine ⟨fun x => a x+b x,ha.add hb,?_⟩
      intro x
      have hb'' : G (j+1) x=G j x*unitExp (b x) := hb' x
      rw [hb'' ,ha' x,unitExp_add,mul_assoc]
  obtain ⟨a,ha,ha'⟩ := hex N le_rfl
  refine ⟨a,ha,?_⟩
  intro x
  have hz : step N 0=(⟨0,by norm_num⟩:I) := Subtype.ext (step_zero N)
  have ho : step N N=(⟨1,by norm_num⟩:I) := Subtype.ext (step_end hn)
  have h := ha' x
  change H (step N N,x)=H (step N 0,x)*unitExp (a x) at h
  simpa only [hz,ho] using h

def shrink (t : I) (x : Torus) : Torus :=
  (diskOf (t.val • x.1.val) (by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul t.property.2 (diskNorm x.1) (norm_nonneg _) zero_le_one).trans (by norm_num)),x.2)

theorem shrink_continuous : Continuous (fun p : I × Torus => shrink p.1 p.2) := by
  apply Continuous.prodMk
  · exact ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _
  · exact continuous_snd.comp continuous_snd

theorem shrink_zero (x : Torus) : shrink ⟨0,by norm_num⟩ x=(zeroDisk,x.2) := by
  apply Prod.ext
  · apply Subtype.ext
    change (0:ℝ) • x.1.val=0
    simp
  · rfl

theorem shrink_one (x : Torus) : shrink ⟨1,by norm_num⟩ x=x := by
  apply Prod.ext
  · apply Subtype.ext
    change (1:ℝ) • x.1.val=x.1.val
    simp
  · rfl

/-- The tube's meridional exponent is zero; the whole map has a real
correction relative to its restriction to the core. -/
theorem tube_core_correction (F : Torus → Circle) (hF : Continuous F) :
    ∃ a : Torus → ℝ, Continuous a ∧ ∀ x,
      F x=F (zeroDisk,x.2)*unitExp (a x) := by
  obtain ⟨a,ha,he⟩ := homotopy_correction
    (fun p : I × Torus => F (shrink p.1 p.2)) (hF.comp shrink_continuous)
  exact ⟨a,ha,fun x => by simpa only [shrink_zero,shrink_one] using he x⟩

instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def param : AddCircle (1:ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (by norm_num)

theorem param_value (s : ℝ) : param (s:AddCircle (1:ℝ))=Circle.exp (2*Real.pi*s) := by
  change AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0) (s:AddCircle (1:ℝ)) = _
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  congr 1
  ring

/-- An angle lift on the core with integral increment k gives a
single-valued continuous real correction of w^k on the circle. -/
theorem core_character (F : Circle → Circle)
    (l : AngleLift (fun t => F (Circle.exp (2*Real.pi*t)))) (k : ℤ)
    (hk : increment l=(k:ℝ)) :
    ∃ b : Circle → ℝ, Continuous b ∧ ∀ w, F w=w^k*unitExp (b w) := by
  let g (t : ℝ) := l.angle t-(k:ℝ)*(2*Real.pi*t)
  have hend : l.angle 1-l.angle 0=(k:ℝ)*(2*Real.pi) := by
    exact (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hk
  have hg : g 0=g 1 := by
    dsimp [g]
    linarith
  have hgc : ContinuousOn g (Icc 0 1) :=
    l.continuous_angle.sub (by fun_prop)
  let b := AddCircle.liftIco (1:ℝ) 0 g ∘ param.symm
  have hb : Continuous b := (AddCircle.liftIco_zero_continuous hg hgc).comp param.symm.continuous
  refine ⟨b,hb,?_⟩
  intro w
  obtain ⟨s,hs,he⟩ := AddCircle.eq_coe_Ico (param.symm w)
  have hw : param (s:AddCircle (1:ℝ))=w := by rw [he,param.apply_symm_apply]
  have hb' : b w=g s := by
    change AddCircle.liftIco (1:ℝ) 0 g (param.symm w)=_
    rw [← he]
    exact AddCircle.liftIco_zero_coe_apply hs
  rw [← hw,param_value]
  change F (unitExp (2*Real.pi*s)) = (unitExp (2*Real.pi*s))^k * unitExp (b (unitExp (2*Real.pi*s)))
  rw [← unitExp_zpow,← unitExp_add]
  rw [show (b (Circle.exp (2*Real.pi*s)))=g s by rw [← param_value,hw,hb']]
  have hangle := l.covers s ⟨hs.1,hs.2.le⟩
  change F (Circle.exp (2*Real.pi*s))=Circle.exp ((k:ℝ)*(2*Real.pi*s)+g s)
  rw [show (k:ℝ)*(2*Real.pi*s)+g s=l.angle s by unfold g; ring]
  exact hangle.symm

theorem boundary_from_core (F : Torus → Circle) (hF : Continuous F)
    (l : AngleLift (fun t => F (zeroDisk,Circle.exp (2*Real.pi*t)))) (k : ℤ)
    (hk : increment l=(k:ℝ)) :
    Nonempty (BoundaryCharacter (F ∘ fillingInclusion) 0 k) := by
  obtain ⟨a,ha,he⟩ := tube_core_correction F hF
  obtain ⟨b,hb,hb'⟩ := core_character (fun w => F (zeroDisk,w)) l k hk
  refine ⟨{ correction := fun x => b x.2+a (fillingInclusion x)
            continuous_correction := (hb.comp continuous_snd).add
              (ha.comp fillingInclusion_continuous)
            formula := ?_ }⟩
  intro x
  change F (fillingInclusion x)=x.1^(0:ℤ)*x.2^k*
    unitExp (b x.2+a (fillingInclusion x))
  rw [he (fillingInclusion x)]
  change F (zeroDisk,x.2)*unitExp (a (fillingInclusion x))=_
  rw [hb' x.2,zpow_zero,one_mul,unitExp_add,mul_assoc]

/-- Red-angle character on any actual source black tube with the
certified core parametrization. The tube itself and the reciprocal
black character are not supplied by this theorem. -/
theorem red_on_source_tube (R : Radii)
    (h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r)
    (T : Torus → Torus) (hT : Continuous T)
    (hc : ∀ t : ℝ, T (zeroDisk,Circle.exp (2*Real.pi*t))=blackInTorus R h (blackLoop t)) :
    Nonempty (BoundaryCharacter (fun b => (T (fillingInclusion b)).2) 0 (-1)) := by
  let F : Torus → Circle := fun x => (T x).2
  have he : (fun t => F (zeroDisk,Circle.exp (2*Real.pi*t))) =
      fun t => (blackInTorus R h (blackLoop t)).2 := by
    funext t
    exact congrArg Prod.snd (hc t)
  have hdeg := actual_exterior_degree R h
  rw [← he] at hdeg
  obtain ⟨l',hl'⟩ := hdeg
  exact boundary_from_core F (continuous_snd.comp hT) l' (-1) (by simpa using hl')

#print axioms homotopy_correction
#print axioms shrink_continuous
#print axioms tube_core_correction
#print axioms core_character
#print axioms boundary_from_core
#print axioms red_on_source_tube
end KnotGeometry.TubeBoundaryCharacter
