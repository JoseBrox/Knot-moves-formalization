import KnotGeometry.SphereFilling
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.NormedSpace.HomeomorphBall
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
Boundary-relative point transport in the actual disk. A small bump
translation is a global homeomorphism, proved by the Banach contraction
theorem. The orbit of a point under moves supported in an open connected
region is relatively open and relatively closed. Apply this to a disk
with finitely many punctures, and transport three ordered punctures
without touching the boundary. This does not assume a braid or a
geometric surgery move.
-/
noncomputable section
namespace KnotGeometry.DiskPointTransport
open Set Metric Function

def bump (p : ℂ) (r : ℝ) (z : ℂ) : ℝ := max 0 (1-‖z-p‖/r)

theorem max_zero_lipschitz (a b : ℝ) : |max 0 a-max 0 b|≤|a-b| := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · rw [max_eq_right ha,max_eq_right hb]
  · rw [max_eq_right ha,max_eq_left (le_of_not_ge hb),sub_zero,abs_of_nonneg ha]
    have h := le_abs_self (a-b)
    linarith
  · rw [max_eq_left (le_of_not_ge ha),max_eq_right hb,zero_sub,abs_neg,abs_of_nonneg hb]
    have h := neg_le_abs (a-b)
    linarith
  · rw [max_eq_left (le_of_not_ge ha),max_eq_left (le_of_not_ge hb),sub_self,abs_zero]
    exact abs_nonneg _

theorem bump_lipschitz (p : ℂ) (r : ℝ) (hr : 0<r) (z w : ℂ) :
    |bump p r z-bump p r w|≤‖z-w‖/r := by
  unfold bump
  apply (max_zero_lipschitz _ _).trans
  rw [show 1-‖z-p‖/r-(1-‖w-p‖/r)= -(‖z-p‖-‖w-p‖)/r by ring,
    abs_div,abs_neg,abs_of_pos hr]
  apply (div_le_div_iff_of_pos_right hr).mpr
  simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z-p) (w-p)

theorem bump_center (p : ℂ) (r : ℝ) : bump p r p=1 := by simp [bump]

theorem bump_off (p : ℂ) (r : ℝ) (hr : 0<r) (z : ℂ) (hz : r≤‖z-p‖) :
    bump p r z=0 := by
  unfold bump
  apply max_eq_left
  have h : 1 ≤ ‖z-p‖/r := (le_div_iff₀ hr).mpr (by simpa using hz)
  linarith

def move (p : ℂ) (r : ℝ) (d z : ℂ) : ℂ := z+bump p r z • d

theorem move_continuous (p : ℂ) (r : ℝ) (d : ℂ) : Continuous (move p r d) := by
  unfold move bump
  fun_prop

def inverseEquation (p : ℂ) (r : ℝ) (d y z : ℂ) : ℂ :=
  y-bump p r z • d

def contractionConstant (r : ℝ) (hr : 0<r) (d : ℂ) : NNReal :=
  ⟨‖d‖/r,div_nonneg (norm_nonneg _) hr.le⟩

theorem inverse_contracts (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) (y : ℂ) :
    ContractingWith (contractionConstant r hr d) (inverseEquation p r d y) := by
  constructor
  · change ‖d‖/r<1
    exact (div_lt_one hr).mpr hd
  · apply LipschitzWith.of_dist_le_mul
    intro z w
    change dist (y-bump p r z • d) (y-bump p r w • d)≤(‖d‖/r)*dist z w
    rw [dist_eq_norm,dist_eq_norm]
    have he : (y-bump p r z • d)-(y-bump p r w • d)=(bump p r w-bump p r z) • d := by
      rw [sub_smul]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    calc
      _ ≤ (‖z-w‖/r)*‖d‖ := mul_le_mul_of_nonneg_right (bump_lipschitz p r hr z w) (norm_nonneg _)
      _ = _ := by ring

def moveInverse (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) (y : ℂ) : ℂ :=
  (inverse_contracts p r hr d hd y).fixedPoint (inverseEquation p r d y)

theorem moveInverse_fixed (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) (y : ℂ) :
    inverseEquation p r d y (moveInverse p r hr d hd y)=moveInverse p r hr d hd y :=
  (inverse_contracts p r hr d hd y).fixedPoint_isFixedPt

theorem moveInverse_continuous (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) :
    Continuous (moveInverse p r hr d hd) := by
  let K := contractionConstant r hr d
  have hk : 0<1-(K:ℝ) := sub_pos.mpr ((div_lt_one hr).mpr hd)
  let L : NNReal := ⟨1/(1-(K:ℝ)),by positivity⟩
  apply (show LipschitzWith L (moveInverse p r hr d hd) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := (inverse_contracts p r hr d hd x).fixedPoint_lipschitz_in_map
    (inverse_contracts p r hr d hd y) (C:=dist x y) (fun z => by
      unfold inverseEquation
      rw [dist_sub_right])
  change dist (moveInverse p r hr d hd x) (moveInverse p r hr d hd y)≤
    (1/(1-(K:ℝ)))*dist x y
  calc
    _ ≤ dist x y/(1-(K:ℝ)) := he
    _ = _ := by ring

/-- A small bump translation is an actual ambient homeomorphism. -/
def pointMove (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) : ℂ ≃ₜ ℂ where
  toFun := move p r d
  invFun := moveInverse p r hr d hd
  left_inv := by
    intro z
    change moveInverse p r hr d hd (move p r d z)=z
    symm
    apply (inverse_contracts p r hr d hd (move p r d z)).fixedPoint_unique
    change inverseEquation p r d (move p r d z) z=z
    unfold inverseEquation move
    abel
  right_inv := by
    intro y
    have he := moveInverse_fixed p r hr d hd y
    change y-bump p r (moveInverse p r hr d hd y) • d=moveInverse p r hr d hd y at he
    change moveInverse p r hr d hd y+bump p r (moveInverse p r hr d hd y) • d=y
    exact (sub_eq_iff_eq_add.mp he).symm
  continuous_toFun := move_continuous p r d
  continuous_invFun := moveInverse_continuous p r hr d hd

theorem pointMove_center (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r) :
    pointMove p r hr d hd p=p+d := by
  change p+bump p r p • d=p+d
  rw [bump_center,one_smul]

theorem pointMove_off (p : ℂ) (r : ℝ) (hr : 0<r) (d : ℂ) (hd : ‖d‖<r)
    (z : ℂ) (hz : r≤‖z-p‖) : pointMove p r hr d hd z=z := by
  change z+bump p r z • d=z
  rw [bump_off p r hr z hz,zero_smul,add_zero]

def Supported (O : Set ℂ) (F : ℂ ≃ₜ ℂ) : Prop := ∀ z, z∉O → F z=z

theorem supported_trans {O : Set ℂ} {F G : ℂ ≃ₜ ℂ}
    (hF : Supported O F) (hG : Supported O G) : Supported O (F.trans G) := by
  intro z hz
  change G (F z)=z
  rw [hF z hz,hG z hz]

theorem supported_symm {O : Set ℂ} {F : ℂ ≃ₜ ℂ} (hF : Supported O F) :
    Supported O F.symm := by
  intro z hz
  apply F.injective
  rw [F.apply_symm_apply,hF z hz]

theorem supported_inside {O : Set ℂ} {F : ℂ ≃ₜ ℂ} (hF : Supported O F)
    {z : ℂ} (hz : z∈O) : F z∈O := by
  by_contra hn
  have he : F z=z := F.injective (hF (F z) hn)
  rw [he] at hn
  exact hn hz

theorem local_move {O : Set ℂ} (ho : IsOpen O) {p : ℂ} (hp : p∈O) :
    ∃ r : ℝ, 0<r ∧ ∀ z∈ball p r, ∃ F : ℂ ≃ₜ ℂ, Supported O F ∧ F p=z := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho p hp
  refine ⟨r,hr,?_⟩
  intro z hz
  have hd : ‖z-p‖<r := by simpa only [mem_ball,dist_eq_norm] using hz
  refine ⟨pointMove p r hr (z-p) hd,?_,?_⟩
  · intro x hx
    apply pointMove_off
    by_contra hn
    exact hx (hb (by simpa only [mem_ball,dist_eq_norm] using (lt_of_not_ge hn)))
  · rw [pointMove_center]
    abel

def orbit (O : Set ℂ) (p : ℂ) : Set ℂ :=
  {z | ∃ F : ℂ ≃ₜ ℂ, Supported O F ∧ F p=z}

theorem orbit_subset {O : Set ℂ} {p : ℂ} (hp : p∈O) : orbit O p⊆O := by
  rintro z ⟨F,hF,rfl⟩
  exact supported_inside hF hp

theorem orbit_self (O : Set ℂ) (p : ℂ) : p∈orbit O p :=
  ⟨Homeomorph.refl _,fun _ _ => rfl,rfl⟩

theorem orbit_open {O : Set ℂ} (ho : IsOpen O) {p : ℂ} (hp : p∈O) :
    IsOpen (orbit O p) := by
  apply Metric.isOpen_iff.mpr
  rintro z ⟨F,hF,rfl⟩
  obtain ⟨r,hr,h⟩ := local_move ho (supported_inside hF hp)
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨G,hG,he⟩ := h y hy
  exact ⟨F.trans G,supported_trans hF hG,he⟩

theorem orbit_remainder_open {O : Set ℂ} (ho : IsOpen O) (p : ℂ) :
    IsOpen (O \ orbit O p) := by
  apply Metric.isOpen_iff.mpr
  rintro z ⟨hz,hn⟩
  obtain ⟨r,hr,h⟩ := local_move ho hz
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨G,hG,he⟩ := h y hy
  refine ⟨he ▸ supported_inside hG hz,?_⟩
  rintro ⟨F,hF,hFy⟩
  apply hn
  refine ⟨F.trans G.symm,supported_trans hF (supported_symm hG),?_⟩
  change G.symm (F p)=z
  rw [hFy,← he,G.symm_apply_apply]

/-- Transitivity of supported ambient maps on an open preconnected
    region, derived from the explicit local construction. -/
theorem move_in_open {O : Set ℂ} (ho : IsOpen O) (hc : IsPreconnected O)
    {p q : ℂ} (hp : p∈O) (hq : q∈O) :
    ∃ F : ℂ ≃ₜ ℂ, Supported O F ∧ F p=q := by
  have hd : Disjoint (orbit O p) (O \ orbit O p) := by
    rw [Set.disjoint_left]
    exact fun _ hx hy => hy.2 hx
  have hu : O⊆orbit O p ∪ (O \ orbit O p) := by
    intro x hx
    by_cases h : x∈orbit O p
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  exact hc.subset_left_of_subset_union (orbit_open ho hp) (orbit_remainder_open ho p)
    hd hu ⟨p,hp,orbit_self O p⟩ hq

def unitOpen : Set ℂ := ball 0 1

theorem punctured_disk_connected (S : Set ℂ) (hS : S.Finite) :
    IsConnected (unitOpen \ S) := by
  let f : ℂ → ℂ := fun z => ((Homeomorph.unitBall z : ↥(ball (0:ℂ) 1)):ℂ)
  have hf : Continuous f := continuous_subtype_val.comp (Homeomorph.unitBall : ℂ ≃ₜ _).continuous
  have hi : Function.Injective f := Subtype.val_injective.comp
    (Homeomorph.unitBall : ℂ ≃ₜ _).injective
  have hcount : (f ⁻¹' S).Countable := hS.countable.preimage hi
  have hc := (hcount.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num : 1<Module.rank ℝ ℂ)).isConnected
  have he : f '' (f ⁻¹' S)ᶜ = unitOpen \ S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(Homeomorph.unitBall x).property,hx⟩
    · rintro ⟨hz,hn⟩
      let x : ℂ := (Homeomorph.unitBall : ℂ ≃ₜ _).symm ⟨z,hz⟩
      have he : f x=z := congrArg (fun y : ↥(ball (0:ℂ) 1) => y.val)
        ((Homeomorph.unitBall : ℂ ≃ₜ _).apply_symm_apply ⟨z,hz⟩)
      exact ⟨x,by change f x∉S; rwa [he],he⟩
  rw [← he]
  exact hc.image f hf.continuousOn

/-- A point can be moved to any other point of the open disk while
    fixing every member of an arbitrary finite obstacle set. -/
theorem point_avoid (S : Set ℂ) (hS : S.Finite) (p q : ℂ)
    (hp : ‖p‖<1) (hq : ‖q‖<1) (hpS : p∉S) (hqS : q∉S) :
    ∃ F : ℂ ≃ₜ ℂ, Supported unitOpen F ∧ (∀ z∈S,F z=z) ∧ F p=q := by
  have ho : IsOpen (unitOpen \ S) := isOpen_ball.sdiff hS.isClosed
  have hc := (punctured_disk_connected S hS).isPreconnected
  have hp' : p∈unitOpen \ S := ⟨by simpa [unitOpen,mem_ball,dist_zero_right] using hp,hpS⟩
  have hq' : q∈unitOpen \ S := ⟨by simpa [unitOpen,mem_ball,dist_zero_right] using hq,hqS⟩
  obtain ⟨F,hF,he⟩ := move_in_open ho hc hp' hq'
  exact ⟨F,fun z hz => hF z (fun h => hz h.1),
    fun z hz => hF z (fun h => h.2 hz),he⟩

theorem match_disjoint_triples (a b : Fin 3 → ℂ)
    (ha : ∀ i, ‖a i‖<1) (hb : ∀ i, ‖b i‖<1)
    (hia : Function.Injective a) (hib : Function.Injective b)
    (hdis : ∀ i j, a i≠b j) :
    ∃ F : ℂ ≃ₜ ℂ, Supported unitOpen F ∧ ∀ i,F (a i)=b i := by
  obtain ⟨F0,hF0,hfix0,h0⟩ := point_avoid {a 1,a 2} (by simp) (a 0) (b 0)
    (ha 0) (hb 0)
    (by simp [hia.ne (by decide : (0:Fin 3)≠1),hia.ne (by decide : (0:Fin 3)≠2)])
    (by simp [(hdis 1 0).symm,(hdis 2 0).symm])
  obtain ⟨F1,hF1,hfix1,h1⟩ := point_avoid {b 0,a 2} (by simp) (a 1) (b 1)
    (ha 1) (hb 1)
    (by simp [hdis 1 0,hia.ne (by decide : (1:Fin 3)≠2)])
    (by simp [hib.ne (by decide : (1:Fin 3)≠0),(hdis 2 1).symm])
  obtain ⟨F2,hF2,hfix2,h2⟩ := point_avoid {b 0,b 1} (by simp) (a 2) (b 2)
    (ha 2) (hb 2)
    (by simp [hdis 2 0,hdis 2 1])
    (by simp [hib.ne (by decide : (2:Fin 3)≠0),hib.ne (by decide : (2:Fin 3)≠1)])
  refine ⟨(F0.trans F1).trans F2,supported_trans (supported_trans hF0 hF1) hF2,?_⟩
  intro i
  fin_cases i
  · change F2 (F1 (F0 (a 0)))=b 0
    rw [h0,hfix1 (b 0) (by simp),hfix2 (b 0) (by simp)]
  · change F2 (F1 (F0 (a 1)))=b 1
    rw [hfix0 (a 1) (by simp),h1,hfix2 (b 1) (by simp)]
  · change F2 (F1 (F0 (a 2)))=b 2
    rw [hfix0 (a 2) (by simp),hfix1 (a 2) (by simp),h2]

theorem fresh_point (S : Set ℂ) (hS : S.Finite) : ∃ z : ℂ, ‖z‖<1 ∧ z∉S := by
  obtain ⟨z,hz,hn⟩ := (punctured_disk_connected S hS).nonempty
  exact ⟨z,by simpa [unitOpen,mem_ball,dist_zero_right] using hz,hn⟩

/-- No disjointness between the two configurations is required. Move
    first to a third configuration chosen away from both. -/
theorem match_triples (a b : Fin 3 → ℂ)
    (ha : ∀ i, ‖a i‖<1) (hb : ∀ i, ‖b i‖<1)
    (hia : Function.Injective a) (hib : Function.Injective b) :
    ∃ F : ℂ ≃ₜ ℂ, Supported unitOpen F ∧ ∀ i,F (a i)=b i := by
  let S := range a ∪ range b
  have hS : S.Finite := (finite_range a).union (finite_range b)
  obtain ⟨x,hx,hxS⟩ := fresh_point S hS
  obtain ⟨y,hy,hyS⟩ := fresh_point (insert x S) (hS.insert x)
  obtain ⟨z,hz,hzS⟩ := fresh_point (insert y (insert x S)) ((hS.insert x).insert y)
  have hyx : y≠x := fun h => hyS (Or.inl h)
  have hzx : z≠x := fun h => hzS (Or.inr (Or.inl h))
  have hzy : z≠y := fun h => hzS (Or.inl h)
  have hy' : y∉S := fun h => hyS (Or.inr h)
  have hz' : z∉S := fun h => hzS (Or.inr (Or.inr h))
  let c : Fin 3 → ℂ := ![x,y,z]
  have hc : ∀ i, ‖c i‖<1 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hci : Function.Injective c := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hyx h.symm)
    · exact False.elim (hzx h.symm)
    · exact False.elim (hyx h)
    · rfl
    · exact False.elim (hzy h.symm)
    · exact False.elim (hzx h)
    · exact False.elim (hzy h)
    · rfl
  have hcS : ∀ i,c i∉S := by
    intro i
    fin_cases i
    · exact hxS
    · exact hy'
    · exact hz'
  have hac : ∀ i j,a i≠c j := by
    intro i j he
    exact hcS j (he ▸ (Or.inl (mem_range_self i) : a i∈S))
  have hcb : ∀ i j,c i≠b j := by
    intro i j he
    exact hcS i (he.symm ▸ (Or.inr (mem_range_self j) : b j∈S))
  obtain ⟨F,hF,he⟩ := match_disjoint_triples a c ha hc hia hci hac
  obtain ⟨G,hG,hg⟩ := match_disjoint_triples c b hc hb hci hib hcb
  refine ⟨F.trans G,supported_trans hF hG,?_⟩
  intro i
  change G (F (a i))=b i
  rw [he i,hg i]

theorem disk_preserved {F : ℂ ≃ₜ ℂ} (hF : Supported unitOpen F) (z : Disk) :
    ‖F z.val‖≤1 := by
  by_cases h : z.val∈unitOpen
  · have hh := supported_inside hF h
    exact (by simpa [unitOpen,mem_ball,dist_zero_right] using hh : ‖F z.val‖<1).le
  · rw [hF _ h]
    exact diskNorm z

def restrictDisk (F : ℂ ≃ₜ ℂ) (hF : Supported unitOpen F) : Disk ≃ₜ Disk where
  toFun z := diskOf (F z.val) (disk_preserved hF z)
  invFun z := diskOf (F.symm z.val) (disk_preserved (supported_symm hF) z)
  left_inv z := Subtype.ext (F.symm_apply_apply z.val)
  right_inv z := Subtype.ext (F.apply_symm_apply z.val)
  continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (F.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem restrictDisk_boundary (F : ℂ ≃ₜ ℂ) (hF : Supported unitOpen F) (w : Circle) :
    restrictDisk F hF (asDisk w)=asDisk w := by
  apply Subtype.ext
  change F w.val=w.val
  apply hF
  simp [unitOpen,mem_ball,dist_zero_right,circleNorm]

#print axioms inverse_contracts
#print axioms moveInverse_continuous
#print axioms pointMove
#print axioms pointMove_center
#print axioms pointMove_off
#print axioms move_in_open
#print axioms punctured_disk_connected
#print axioms point_avoid
#print axioms match_disjoint_triples
#print axioms match_triples
#print axioms restrictDisk
#print axioms restrictDisk_boundary
end KnotGeometry.DiskPointTransport
