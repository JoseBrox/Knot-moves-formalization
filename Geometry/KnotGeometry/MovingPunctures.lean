import KnotGeometry.DiskPointTransport
import KnotGeometry.RelativeExteriorConjugation
import KnotGeometry.SolidTorusExtension

/-!
A continuous family of boundary-relative disk coordinate changes
near an ordered triple of distinct interior punctures. All moves
have explicit mutually separated support disks; inversion of the
joint map uses compactness of the solid torus, not pointwise choice
of unrelated homeomorphisms.
-/
noncomputable section
namespace KnotGeometry.MovingPunctures
open Set Metric DiskPointTransport RelativeExteriorConjugation
open SolidTorusExtension

structure Supports (a : Fin 3 → ℂ) where
  r : ℝ
  pos : 0<r
  room : ∀ i, ‖a i‖+r<1
  separate : ∀ i j, i≠j → 2*r<‖a i-a j‖

/-- A common positive radius for disjoint support balls. -/
theorem supports_exist (a : Fin 3 → ℂ) (ha : ∀ i, ‖a i‖<1)
    (hi : Function.Injective a) : Nonempty (Supports a) := by
  let d01 := ‖a 0-a 1‖
  let d02 := ‖a 0-a 2‖
  let d12 := ‖a 1-a 2‖
  have h01 : 0<d01 := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (by decide)))
  have h02 : 0<d02 := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (by decide)))
  have h12 : 0<d12 := norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne (by decide)))
  let b := min (1-‖a 0‖) (min (1-‖a 1‖) (1-‖a 2‖))
  let d := min d01 (min d02 d12)
  let r := min b d/4
  have hb : 0<b := lt_min (sub_pos.mpr (ha 0)) (lt_min (sub_pos.mpr (ha 1)) (sub_pos.mpr (ha 2)))
  have hd : 0<d := lt_min h01 (lt_min h02 h12)
  have hr : 0<r := div_pos (lt_min hb hd) (by norm_num)
  have hrb : 4*r≤b := by
    have hh : min b d≤b := min_le_left _ _
    dsimp [r]
    linarith
  have hrd : 4*r≤d := by
    have hh : min b d≤d := min_le_right _ _
    dsimp [r]
    linarith
  have hroom : ∀ i, ‖a i‖+r<1 := by
    intro i
    have he : b≤1-‖a i‖ := by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hd01 : d≤d01 := min_le_left _ _
  have hd02 : d≤d02 := (min_le_right _ _).trans (min_le_left _ _)
  have hd12 : d≤d12 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨r,hr,hroom,?_⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change 2*r<d01; linarith
  · change 2*r<d02; linarith
  · rw [norm_sub_rev]; change 2*r<d01; linarith
  · exact (hij rfl).elim
  · change 2*r<d12; linarith
  · rw [norm_sub_rev]; change 2*r<d02; linarith
  · rw [norm_sub_rev]; change 2*r<d12; linarith
  · exact (hij rfl).elim

variable {a : Fin 3 → ℂ} (S : Supports a)

def oneMove (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) (i : Fin 3) : ℂ ≃ₜ ℂ :=
  pointMove (a i) S.r S.pos (d i) (hd i)

theorem one_center (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) (i : Fin 3) :
    oneMove S d hd i (a i)=a i+d i := pointMove_center _ _ _ _ _

theorem one_off (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r)
    (i j : Fin 3) (hne : j≠i) (v : ℂ) (hv : ‖v‖≤S.r) :
    oneMove S d hd i (a j+v)=a j+v := by
  apply pointMove_off
  have he := norm_add_le (a j+v-a i) (-v)
  rw [show a j+v-a i+-v=a j-a i by ring,norm_neg] at he
  linarith [S.separate j i hne]

theorem one_other (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r)
    (i j : Fin 3) (hne : j≠i) :
    oneMove S d hd i (a j)=a j := by
  simpa only [add_zero] using one_off S d hd i j hne 0 (by rw [norm_zero]; exact S.pos.le)

theorem one_supported (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) (i : Fin 3) :
    Supported unitOpen (oneMove S d hd i) := by
  intro z hz
  apply pointMove_off
  have hz' : 1≤‖z‖ := by
    apply le_of_not_gt
    intro h
    apply hz
    simpa [unitOpen,mem_ball,dist_zero_right] using h
  have h := norm_add_le (z-a i) (a i)
  rw [sub_add_cancel] at h
  linarith [S.room i]

def tripleMove (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) : ℂ ≃ₜ ℂ :=
  ((oneMove S d hd 0).trans (oneMove S d hd 1)).trans (oneMove S d hd 2)

theorem triple_supported (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) :
    Supported unitOpen (tripleMove S d hd) :=
  supported_trans (supported_trans (one_supported S d hd 0) (one_supported S d hd 1))
    (one_supported S d hd 2)

theorem triple_centers (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖<S.r) (i : Fin 3) :
    tripleMove S d hd (a i)=a i+d i := by
  fin_cases i
  · change oneMove S d hd 2 (oneMove S d hd 1 (oneMove S d hd 0 (a 0)))=a 0+d 0
    rw [one_center,one_off S d hd 1 0 (by decide) _ (hd 0).le,
      one_off S d hd 2 0 (by decide) _ (hd 0).le]
  · change oneMove S d hd 2 (oneMove S d hd 1 (oneMove S d hd 0 (a 1)))=a 1+d 1
    rw [one_other S d hd 0 1 (by decide),one_center,
      one_off S d hd 2 1 (by decide) _ (hd 1).le]
  · change oneMove S d hd 2 (oneMove S d hd 1 (oneMove S d hd 0 (a 2)))=a 2+d 2
    rw [one_other S d hd 0 2 (by decide),one_other S d hd 1 2 (by decide),one_center]

theorem move_joint {X : Type*} [TopologicalSpace X] (p : ℂ) (r : ℝ)
    (d z : X → ℂ) (hd : Continuous d) (hz : Continuous z) :
    Continuous (fun x => move p r (d x) (z x)) := by
  unfold move bump
  exact hz.add ((continuous_const.max (continuous_const.sub
    ((hz.sub continuous_const).norm.div_const r))).smul hd)

variable (d : Circle → Fin 3 → ℂ) (hd : ∀ w i, ‖d w i‖<S.r)

def diskMotion (w : Circle) : Disk ≃ₜ Disk :=
  restrictDisk (tripleMove S (d w) (hd w)) (triple_supported S (d w) (hd w))

theorem motion_joint (hc : ∀ i, Continuous (fun w => d w i)) :
    Continuous (fun x : Torus => diskMotion S d hd x.2 x.1) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : Torus =>
    move (a 2) S.r (d x.2 2)
      (move (a 1) S.r (d x.2 1) (move (a 0) S.r (d x.2 0) x.1.val)))
  exact move_joint _ _ _ _ ((hc 2).comp continuous_snd)
    (move_joint _ _ _ _ ((hc 1).comp continuous_snd)
      (move_joint _ _ _ _ ((hc 0).comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)))

def motion (hc : ∀ i, Continuous (fun w => d w i)) : Torus ≃ₜ Torus :=
  fibreHomeo (diskMotion S d hd) (motion_joint S d hd hc)

theorem motion_boundary (hc : ∀ i, Continuous (fun w => d w i)) (v w : Circle) :
    motion S d hd hc (asDisk v,w)=(asDisk v,w) :=
  fibre_boundary _ _ (fun u z => restrictDisk_boundary _ _ z) v w

theorem motion_angle (hc : ∀ i, Continuous (fun w => d w i)) (x : Torus) :
    (motion S d hd hc x).2=x.2 := rfl

theorem motion_centers (hc : ∀ i, Continuous (fun w => d w i))
    (ha : ∀ i, ‖a i‖≤1) (w : Circle) (i : Fin 3) :
    (motion S d hd hc (diskOf (a i) (ha i),w)).1.val=a i+d w i :=
  triple_centers S (d w) (hd w) i

/-- Jointly continuous angular coordinate for a small closed arc
centred at parameter 2. On the complementary arc the parameter
returns continuously to its initial value. -/
def fold (s : ℝ) : ℝ := 2-s+2*max 0 (min 2 (s-1))

theorem fold_middle (s : ℝ) (hl : 1≤s) (hh : s≤3) : fold s=s := by
  unfold fold
  rw [min_eq_right (by linarith : s-1≤2),max_eq_right (by linarith : 0≤s-1)]
  ring

def folded (ε s : ℝ) : ℝ := max (2-ε) (min (2+ε) (fold s))

def arcCoord (ε : ℝ) (w : Circle) : ℝ :=
  AddCircle.liftIco (4:ℝ) 0 (folded ε) (meridianParam.symm w)

theorem arcCoord_continuous (ε : ℝ) : Continuous (arcCoord ε) := by
  have hc : Continuous (folded ε) := by unfold folded fold; fun_prop
  have he : folded ε 0=folded ε 4 := by
    unfold folded
    have h0 : fold 0=2 := by norm_num [fold]
    have h4 : fold 4=2 := by norm_num [fold]
    rw [h0,h4]
  exact (AddCircle.liftIco_zero_continuous he hc.continuousOn).comp meridianParam.symm.continuous

theorem arcCoord_range (ε : ℝ) (he : 0≤ε) (w : Circle) :
    |arcCoord ε w-2|≤ε := by
  obtain ⟨s,hs,hw⟩ := AddCircle.eq_coe_Ico (meridianParam.symm w)
  unfold arcCoord
  rw [← hw,AddCircle.liftIco_zero_coe_apply hs]
  apply abs_le.mpr
  have hl := le_max_left (2-ε) (min (2+ε) (fold s))
  have hh : folded ε s≤2+ε := max_le (by linarith) (min_le_left _ _)
  change 2-ε≤folded ε s at hl
  constructor <;> linarith

theorem arcCoord_value (ε s : ℝ) (hε : ε<1) (hs : |s-2|≤ε) :
    arcCoord ε (meridianParam (s:AddCircle (4:ℝ)))=s := by
  obtain ⟨hl,hh⟩ := abs_le.mp hs
  have hm : s∈Ico (0:ℝ) 4 := ⟨by linarith,by linarith⟩
  rw [arcCoord,meridianParam.symm_apply_apply,AddCircle.liftIco_zero_coe_apply hm]
  unfold folded
  rw [fold_middle s (by linarith) (by linarith),
    min_eq_right (by linarith : s≤2+ε),max_eq_right (by linarith : 2-ε≤s)]

#print axioms supports_exist
#print axioms triple_supported
#print axioms triple_centers
#print axioms move_joint
#print axioms motion_joint
#print axioms motion
#print axioms motion_boundary
#print axioms motion_centers
#print axioms arcCoord_continuous
#print axioms arcCoord_range
#print axioms arcCoord_value
end KnotGeometry.MovingPunctures
