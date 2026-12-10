import KnotGeometry.RelativeChartMotion
import Mathlib.Topology.Order.IntermediateValue

/-! Amend a strip homeomorphism by blending its transverse fibres with
 the identity, keeping the end faces and all its fixed marked lanes.
 The original and target strip charts need not agree away from the
 marked strip. This is a relative ambient extension, not an isotopy
 extension assertion for arbitrary embeddings. -/
noncomputable section
namespace KnotGeometry.RelativeFibreBlend
open Set
set_option linter.unusedSectionVars false

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
variable (l h : ℝ) (hlh : l < h)
abbrev I := ↥(Icc l h)
abbrev K := B × I l h

def lo : I l h := ⟨l,le_rfl,hlh.le⟩
def hi : I l h := ⟨h,hlh.le,le_rfl⟩

variable (F : K (B := B) l h ≃ₜ K (B := B) l h)
variable (hbase : ∀ p,(F p).1=p.1)
variable (hlow : ∀ b,F (b,lo l h hlh)=(b,lo l h hlh))
variable (hhigh : ∀ b,F (b,hi l h hlh)=(b,hi l h hlh))

include hbase hlow hhigh in
theorem fibre_strict (b : B) : StrictMono (fun x : I l h => (F (b,x)).2.val) := by
  have hc : Continuous (fun x : I l h => (F (b,x)).2.val) :=
    continuous_subtype_val.comp (F.continuous.snd.comp (continuous_const.prodMk continuous_id))
  have hinj : Function.Injective (fun x : I l h => (F (b,x)).2.val) := by
    intro x y he
    have he' : F (b,x)=F (b,y) := Prod.ext (by rw [hbase,hbase]) (Subtype.ext he)
    exact congrArg Prod.snd (F.injective he')
  letI : Fact (l≤h) := ⟨hlh.le⟩
  apply hc.strictMono_of_inj_boundedOrder _ hinj
  change (F (b,lo l h hlh)).2.val≤(F (b,hi l h hlh)).2.val
  rw [hlow,hhigh]
  exact hlh.le

variable (w : B → ℝ) (hw : Continuous w) (hwb : ∀ b,0≤w b ∧ w b≤1)

def value (p : K (B := B) l h) : ℝ := (1-w p.1)*(F p).2.val+w p.1*p.2.val

include hw in
theorem value_continuous : Continuous (value l h F w) :=
  ((continuous_const.sub (hw.comp continuous_fst)).mul (continuous_subtype_val.comp F.continuous.snd)).add
    ((hw.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))

include hwb in
theorem value_bounds (p : K (B := B) l h) : value l h F w p∈Icc l h := by
  have ha := (F p).2.property
  have hb := p.2.property
  have hw0 := (hwb p.1).1
  have hw1 := sub_nonneg.mpr (hwb p.1).2
  unfold value
  constructor
  · nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hb.1),mul_nonneg hw1 (sub_nonneg.mpr ha.1)]
  · nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hb.2),mul_nonneg hw1 (sub_nonneg.mpr ha.2)]

include hbase hlow hhigh hwb in
theorem value_strict (b : B) : StrictMono (fun x : I l h => value l h F w (b,x)) := by
  intro x y hxy
  have hm := fibre_strict l h hlh F hbase hlow hhigh b hxy
  change (1-w b)*(F (b,x)).2.val+w b*x.val < (1-w b)*(F (b,y)).2.val+w b*y.val
  rcases eq_or_lt_of_le (hwb b).1 with hz|hz
  · rw [← hz]; simpa using hm
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr (hwb b).2))
      (mul_lt_mul_of_pos_left (show x.val<y.val from hxy) hz)

def map (p : K (B := B) l h) : K (B := B) l h := (p.1,⟨value l h F w p,value_bounds l h F w hwb p⟩)

include hw in
theorem map_continuous : Continuous (map l h F w hwb) :=
  continuous_fst.prodMk ((value_continuous l h F w hw).subtype_mk _)

include hbase hlow hhigh hw hwb in
theorem map_bijective : Function.Bijective (map l h F w hwb) := by
  constructor
  · rintro ⟨b,x⟩ ⟨c,y⟩ he
    have hb : b=c := congrArg Prod.fst he
    subst c
    exact Prod.ext rfl ((value_strict l h hlh F hbase hlow hhigh w hwb b).injective
      (congrArg (fun q : K (B := B) l h => q.2.val) he))
  · rintro ⟨b,y⟩
    have hc : Continuous (fun x : I l h => value l h F w (b,x)) :=
      (value_continuous l h F w hw).comp (continuous_const.prodMk continuous_id)
    have hlo : value l h F w (b,lo l h hlh)=l := by unfold value; rw [hlow]; dsimp [lo]; ring
    have hhi : value l h F w (b,hi l h hlh)=h := by unfold value; rw [hhigh]; dsimp [hi]; ring
    have he : y.val∈Icc (value l h F w (b,lo l h hlh)) (value l h F w (b,hi l h hlh)) := by
      rw [hlo,hhi]; exact y.property
    letI : PreconnectedSpace (I l h) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨x,hx⟩ := intermediate_value_univ (lo l h hlh) (hi l h hlh) hc he
    exact ⟨(b,x),Prod.ext rfl (Subtype.ext hx)⟩

def blend : K (B := B) l h ≃ₜ K (B := B) l h :=
  (Equiv.ofBijective _ (map_bijective l h hlh F hbase hlow hhigh w hw hwb)).toHomeomorphOfContinuousClosed
    (map_continuous l h F w hw hwb) (map_continuous l h F w hw hwb).isClosedMap

theorem blend_full (p : K (B := B) l h) (hp : w p.1=1) : blend l h hlh F hbase hlow hhigh w hw hwb p=p := by
  change map l h F w hwb p=p
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change value l h F w p=p.2.val
  simp [value,hp]

theorem blend_zero (p : K (B := B) l h) (hp : w p.1=0) : blend l h hlh F hbase hlow hhigh w hw hwb p=F p := by
  change map l h F w hwb p=F p
  refine Prod.ext ?_ ?_
  · exact (hbase p).symm
  apply Subtype.ext
  change value l h F w p=(F p).2.val
  simp [value,hp]

theorem blend_fixed (p : K (B := B) l h) (hp : F p=p) : blend l h hlh F hbase hlow hhigh w hw hwb p=p := by
  change map l h F w hwb p=p
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change value l h F w p=p.2.val
  rw [value,hp]; ring

section Ambient
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (A C : RelativeChartMotion.Chart (X := X) (K := K (B := B) l h))
variable (G : X ≃ₜ X) (hG : ∀ p,G (A.map p)=C.map (F p))

/-- The correction on the target chart is identity off its interior;
 its defining map is the desired blend composed with the old inverse. -/
theorem correction_fixed
    (hside : ∀ p,p∉C.inside → w p.1=0 ∨ F p=p)
    (hinv : ∀ p,p∉C.inside → F.symm p∉C.inside)
    (p : K (B := B) l h) (hp : p∉C.inside) :
    (F.symm.trans (blend l h hlh F hbase hlow hhigh w hw hwb)) p=p := by
  change blend l h hlh F hbase hlow hhigh w hw hwb (F.symm p)=p
  rcases hside (F.symm p) (hinv p hp) with hw0|he
  · rw [blend_zero _ _ _ _ _ _ _ _ _ _ _ hw0,F.apply_symm_apply]
  · rw [blend_fixed _ _ _ _ _ _ _ _ _ _ _ he,← he,F.apply_symm_apply]

variable (hside : ∀ p,p∉C.inside → w p.1=0 ∨ F p=p)
variable (hinv : ∀ p,p∉C.inside → F.symm p∉C.inside)

def correction : X ≃ₜ X := RelativeChartMotion.ambient C
    (F.symm.trans (blend l h hlh F hbase hlow hhigh w hw hwb))
    (correction_fixed l h hlh F hbase hlow hhigh w hw hwb C hside hinv)

theorem correction_off (x : X) (hx : x∉RelativeChartMotion.interiorImage C) :
    correction l h hlh F hbase hlow hhigh w hw hwb C hside hinv x=x :=
  RelativeChartMotion.ambient_fixed _ _ _ x hx

theorem correction_marked (p : K (B := B) l h) (hp : F p=p) :
    correction l h hlh F hbase hlow hhigh w hw hwb C hside hinv (C.map p)=C.map p := by
  unfold correction
  rw [RelativeChartMotion.ambient_on]
  change C.map (blend l h hlh F hbase hlow hhigh w hw hwb (F.symm p))=C.map p
  have he : F.symm p=p := by apply F.injective; rw [F.apply_symm_apply,hp]
  rw [he,blend_fixed _ _ _ _ _ _ _ _ _ _ _ hp]

include hG hlh hbase hlow hhigh hw hwb hside hinv in
/-- A single new ambient homeomorphism agrees with the prescribed target
 chart on all plateau fibres, preserves the entire image of any link
 meeting the target chart only on fixed marks, and retains the old map
 outside the target interior. -/
theorem relative_comparison (S T : Set X) (hST : G '' S=T)
    (hmark : ∀ p,C.map p∈T → F p=p) :
    ∃ H : X ≃ₜ X,H '' S=T ∧
      (∀ p,w p.1=1 → H (A.map p)=C.map p) ∧
      (∀ x,G x∉RelativeChartMotion.interiorImage C → H x=G x) ∧
      (∀ x∈S,H x=G x) := by
  let E := correction l h hlh F hbase hlow hhigh w hw hwb C hside hinv
  have hfix (x : X) (hx : x∈T) : E x=x := by
    by_cases hm : x∈RelativeChartMotion.interiorImage C
    · obtain ⟨p,_,rfl⟩ := hm
      exact correction_marked l h hlh F hbase hlow hhigh w hw hwb C hside hinv p (hmark p hx)
    · exact correction_off l h hlh F hbase hlow hhigh w hw hwb C hside hinv x hm
  refine ⟨G.trans E,?_,?_,?_,?_⟩
  · change (fun x => E (G x)) '' S=T
    rw [← image_image,hST,image_congr hfix,image_id']
  · intro p hp
    change E (G (A.map p))=C.map p
    rw [hG]
    change RelativeChartMotion.ambient C _ _ (C.map (F p))=C.map p
    rw [RelativeChartMotion.ambient_on]
    change C.map (blend l h hlh F hbase hlow hhigh w hw hwb (F.symm (F p)))=C.map p
    rw [F.symm_apply_apply,blend_full _ _ _ _ _ _ _ _ _ _ _ hp]
  · intro x hx
    exact correction_off l h hlh F hbase hlow hhigh w hw hwb C hside hinv (G x) hx
  · intro x hx
    exact hfix (G x) (hST ▸ mem_image_of_mem G hx)
end Ambient

#print axioms fibre_strict
#print axioms map_bijective
#print axioms blend_full
#print axioms correction_marked
#print axioms relative_comparison
end KnotGeometry.RelativeFibreBlend
