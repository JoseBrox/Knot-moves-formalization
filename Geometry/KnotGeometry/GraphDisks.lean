import KnotGeometry.PolygonRealization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
Real-parameter semantics of finite bilinear graph-disk certificates.
All checks use rational arithmetic. The height is a finite sum of
products of clamped affine ramps, continuous on the whole plane.
A rectilinear polygon edge split at the ramp knots has affine height
difference on every resulting piece. The root certificate records
all intersections, not just their algebraic sum.
-/
noncomputable section

open Set
open KnotGeometry.PolygonRealization

namespace KnotGeometry.GraphDisks

def mix {K : Type*} [Ring K] (a b s : K) := (1-s)*a+s*b

theorem mix_ge {a b k s : ℝ} (ha : k ≤ a) (hb : k ≤ b)
    (hs : 0 ≤ s) (ht : s ≤ 1) : k ≤ mix a b s := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha),
    mul_nonneg hs (sub_nonneg.mpr hb)]

theorem mix_le {a b k s : ℝ} (ha : a ≤ k) (hb : b ≤ k)
    (hs : 0 ≤ s) (ht : s ≤ 1) : mix a b s ≤ k := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha),
    mul_nonneg hs (sub_nonneg.mpr hb)]

theorem mix_lt {a b k s : ℝ} (ha : a ≤ k) (hb : b ≤ k)
    (h : a < k ∨ b < k) (hs : 0 < s) (ht : s < 1) : mix a b s < k := by
  unfold mix
  rcases h with h | h
  · nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h),
      mul_nonneg hs.le (sub_nonneg.mpr hb)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr ha),
      mul_pos hs (sub_pos.mpr h)]

theorem mix_gt {a b k s : ℝ} (ha : k ≤ a) (hb : k ≤ b)
    (h : k < a ∨ k < b) (hs : 0 < s) (ht : s < 1) : k < mix a b s := by
  unfold mix
  rcases h with h | h
  · nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h),
      mul_nonneg hs.le (sub_nonneg.mpr hb)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr ha),
      mul_pos hs (sub_pos.mpr h)]

theorem mix_parameter {u v t : ℝ} (huv : u < v) (hu : u ≤ t) (hv : t ≤ v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ t = mix u v s := by
  refine ⟨(t-u)/(v-u),div_nonneg (sub_nonneg.mpr hu) (sub_pos.mpr huv).le,?_,?_⟩
  · exact (div_le_one (sub_pos.mpr huv)).mpr (by linarith)
  · unfold mix
    field_simp [(sub_pos.mpr huv).ne']
    <;> ring

inductive Ramp where
  | one
  | interval (lo hi : ℚ)
  deriving DecidableEq, Repr

def Ramp.evalQ : Ramp → ℚ → ℚ
  | .one,_ => 1
  | .interval l h,x => max 0 (min 1 ((x-l)/(h-l)))

def Ramp.evalR : Ramp → ℝ → ℝ
  | .one,_ => 1
  | .interval l h,x => max 0 (min 1 ((x-(l : ℝ))/((h : ℝ)-(l : ℝ))))

theorem Ramp.eval_cast (r : Ramp) (x : ℚ) : (r.evalQ x : ℝ) = r.evalR x := by
  cases r <;> simp [Ramp.evalQ,Ramp.evalR]

theorem Ramp.continuous_eval (r : Ramp) : Continuous r.evalR := by
  cases r <;> unfold Ramp.evalR <;> fun_prop

def Ramp.ok (r : Ramp) (a b : ℚ) : Prop :=
  match r with
  | .one => True
  | .interval l h => l < h ∧
      (max a b ≤ l ∨ h ≤ min a b ∨ (l ≤ min a b ∧ max a b ≤ h))

instance (r : Ramp) (a b : ℚ) : Decidable (r.ok a b) := by
  cases r <;> unfold Ramp.ok <;> infer_instance

def clamped (l h x : ℝ) := max 0 (min 1 ((x-l)/(h-l)))

theorem clamped_low {l h x : ℝ} (hh : l < h) (hx : x ≤ l) :
    clamped l h x = 0 := by
  unfold clamped
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hh).le))

theorem clamped_high {l h x : ℝ} (hh : l < h) (hx : h ≤ x) :
    clamped l h x = 1 := by
  have he : 1 ≤ (x-l)/(h-l) := (le_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith)
  simp [clamped,min_eq_left he]

theorem clamped_middle {l h x : ℝ} (hh : l < h) (hx : l ≤ x) (hx' : x ≤ h) :
    clamped l h x = (x-l)/(h-l) := by
  have h₁ := div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hh).le
  have h₂ : (x-l)/(h-l) ≤ 1 := (div_le_one (sub_pos.mpr hh)).mpr (by linarith)
  simp [clamped,min_eq_right h₂,max_eq_right h₁]

theorem Ramp.affine (r : Ramp) (a b : ℚ) (h : r.ok a b)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    r.evalR (mix (a : ℝ) (b : ℝ) s) =
      mix (r.evalR a) (r.evalR b) s := by
  cases r with
  | one => simp [Ramp.evalR,mix]
  | interval l u =>
    change l < u ∧ _ at h
    have hh : (l : ℝ) < u := by exact_mod_cast h.1
    change clamped l u (mix (a : ℝ) (b : ℝ) s) =
      mix (clamped l u a) (clamped l u b) s
    rcases h.2 with he | he | he
    · have ha : (a : ℝ) ≤ l := by exact_mod_cast (le_max_left a b).trans he
      have hb : (b : ℝ) ≤ l := by exact_mod_cast (le_max_right a b).trans he
      rw [clamped_low hh (mix_le ha hb hs ht),clamped_low hh ha,clamped_low hh hb]
      simp [mix]
    · have ha : (u : ℝ) ≤ a := by exact_mod_cast he.trans (min_le_left a b)
      have hb : (u : ℝ) ≤ b := by exact_mod_cast he.trans (min_le_right a b)
      rw [clamped_high hh (mix_ge ha hb hs ht),clamped_high hh ha,clamped_high hh hb]
      simp [mix]
    · have ha : (l : ℝ) ≤ a := by exact_mod_cast he.1.trans (min_le_left a b)
      have hb : (l : ℝ) ≤ b := by exact_mod_cast he.1.trans (min_le_right a b)
      have hc : (a : ℝ) ≤ u := by exact_mod_cast (le_max_left a b).trans he.2
      have hd : (b : ℝ) ≤ u := by exact_mod_cast (le_max_right a b).trans he.2
      rw [clamped_middle hh (mix_ge ha hb hs ht) (mix_le hc hd hs ht),
        clamped_middle hh ha hc,clamped_middle hh hb hd]
      unfold mix
      ring

structure Term where
  c : ℚ
  rx : Ramp
  ry : Ramp
  deriving Repr

abbrev Q3 := ℚ × ℚ × ℚ
abbrev Q2 := ℚ × ℚ

def castP (p : Q3) : R3 := (p.1,p.2.1,p.2.2)
def castXY (p : Q2) : R2 := (p.1,p.2)

def mixP (a b : R3) (s : ℝ) : R3 :=
  (mix a.1 b.1 s,mix a.2.1 b.2.1 s,mix a.2.2 b.2.2 s)

def mixQ (a b : Q3) (s : ℚ) : Q3 :=
  (mix a.1 b.1 s,mix a.2.1 b.2.1 s,mix a.2.2 b.2.2 s)

theorem cast_mix (a b : Q3) (s : ℚ) :
    castP (mixQ a b s) = mixP (castP a) (castP b) s := by
  simp [castP,mixQ,mixP,mix]

def vQ (p : V) : Q3 := (p.x,p.y,p.z)

@[simp] theorem cast_vQ (p : V) : castP (vQ p) = point p := by
  simp [castP,vQ,point]

def atQ (a b : V) (t : ℚ) : Q3 := mixQ (vQ a) (vQ b) t
def atR (a b : V) (t : ℝ) : R3 := mixP (point a) (point b) t

theorem at_cast (a b : V) (t : ℚ) : castP (atQ a b t) = atR a b t := by
  simp [atQ,atR,cast_mix]

theorem at_affine (a b : V) (u v : ℚ) (s : ℝ) :
    atR a b (mix (u : ℝ) (v : ℝ) s) = mixP (castP (atQ a b u)) (castP (atQ a b v)) s := by
  rw [at_cast,at_cast]
  simp [atR,mixP,mix]
  constructor <;> try ring
  constructor <;> ring

def Term.evalQ (t : Term) (p : Q2) : ℚ :=
  t.c*t.rx.evalQ p.1*t.ry.evalQ p.2
def Term.evalR (t : Term) (p : R2) : ℝ :=
  (t.c : ℝ)*t.rx.evalR p.1*t.ry.evalR p.2

def heightQ (ts : List Term) (p : Q2) : ℚ :=
  (ts.map (fun t => t.evalQ p)).sum
def heightR (ts : List Term) (p : R2) : ℝ :=
  (ts.map (fun t => t.evalR p)).sum

theorem height_cast (ts : List Term) (p : Q2) :
    (heightQ ts p : ℝ) = heightR ts (castXY p) := by
  induction ts with
  | nil => simp [heightQ,heightR]
  | cons t ts ih =>
    simp only [heightQ,heightR,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]
    simp [Term.evalQ,Term.evalR,castXY,Ramp.eval_cast]

theorem height_continuous (ts : List Term) : Continuous (heightR ts) := by
  induction ts with
  | nil => simpa [heightR] using (continuous_const : Continuous (fun _ : R2 => (0 : ℝ)))
  | cons t ts ih =>
    change Continuous (fun p : R2 => t.evalR p+heightR ts p)
    exact ((continuous_const.mul (t.rx.continuous_eval.comp continuous_fst)).mul
      (t.ry.continuous_eval.comp continuous_snd)).add ih

def affineOK (ts : List Term) (a b : Q3) : Prop :=
  (a.1=b.1 ∨ a.2.1=b.2.1) ∧
  ts.all (fun t => decide (t.rx.ok a.1 b.1 ∧ t.ry.ok a.2.1 b.2.1)) = true

instance (ts : List Term) (a b : Q3) : Decidable (affineOK ts a b) := by
  unfold affineOK
  infer_instance

theorem height_affine (ts : List Term) (a b : Q3) (h : affineOK ts a b)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    heightR ts (projection (mixP (castP a) (castP b) s)) =
      mix (heightR ts (projection (castP a))) (heightR ts (projection (castP b))) s := by
  induction ts with
  | nil => simp [heightR,mix]
  | cons t ts ih =>
    have ha := of_decide_eq_true (List.all_eq_true.mp h.2 t (by simp))
    have hb : affineOK ts a b := ⟨h.1,List.all_eq_true.mpr (fun x hx =>
      List.all_eq_true.mp h.2 x (by simp [hx]))⟩
    change t.evalR (projection (mixP (castP a) (castP b) s)) +
      heightR ts (projection (mixP (castP a) (castP b) s)) =
      mix (t.evalR (projection (castP a)) + heightR ts (projection (castP a)))
        (t.evalR (projection (castP b)) + heightR ts (projection (castP b))) s
    rw [ih hb]
    unfold Term.evalR projection mixP castP
    rw [t.rx.affine a.1 b.1 ha.1 s hs ht,t.ry.affine a.2.1 b.2.1 ha.2 s hs ht]
    rcases h.1 with h | h
    · simp [h,mix] <;> ring
    · simp [h,mix] <;> ring

structure Rectangle where
  xmin : ℚ
  xmax : ℚ
  ymin : ℚ
  ymax : ℚ
  terms : List Term
  xKnots : List ℚ
  yKnots : List ℚ

def Rectangle.insideQ (g : Rectangle) (p : Q3) : Prop :=
  g.xmin ≤ p.1 ∧ p.1 ≤ g.xmax ∧ g.ymin ≤ p.2.1 ∧ p.2.1 ≤ g.ymax
instance (g : Rectangle) (p : Q3) : Decidable (g.insideQ p) := by unfold Rectangle.insideQ; infer_instance

def Rectangle.insideR (g : Rectangle) (p : R3) : Prop :=
  (g.xmin : ℝ) ≤ p.1 ∧ p.1 ≤ (g.xmax : ℝ) ∧
    (g.ymin : ℝ) ≤ p.2.1 ∧ p.2.1 ≤ (g.ymax : ℝ)

def Rectangle.innerQ (g : Rectangle) (p : Q3) : Prop :=
  g.xmin < p.1 ∧ p.1 < g.xmax ∧ g.ymin < p.2.1 ∧ p.2.1 < g.ymax
instance (g : Rectangle) (p : Q3) : Decidable (g.innerQ p) := by unfold Rectangle.innerQ; infer_instance

def Rectangle.innerR (g : Rectangle) (p : R3) : Prop :=
  (g.xmin : ℝ) < p.1 ∧ p.1 < (g.xmax : ℝ) ∧
    (g.ymin : ℝ) < p.2.1 ∧ p.2.1 < (g.ymax : ℝ)

def Rectangle.diffQ (g : Rectangle) (p : Q3) : ℚ :=
  p.2.2-heightQ g.terms (p.1,p.2.1)
def Rectangle.diffR (g : Rectangle) (p : R3) : ℝ :=
  p.2.2-heightR g.terms (projection p)

theorem inside_cast (g : Rectangle) (p : Q3) : g.insideR (castP p) ↔ g.insideQ p := by
  simp [Rectangle.insideR,Rectangle.insideQ,castP]
theorem inner_cast (g : Rectangle) (p : Q3) : g.innerR (castP p) ↔ g.innerQ p := by
  simp [Rectangle.innerR,Rectangle.innerQ,castP]
theorem diff_cast (g : Rectangle) (p : Q3) : (g.diffQ p : ℝ) = g.diffR (castP p) := by
  rw [Rectangle.diffQ,Rat.cast_sub,height_cast]
  rfl

def onDisk (g : Rectangle) (p : R3) : Prop := g.insideR p ∧ g.diffR p = 0

def onDiskQ (g : Rectangle) (p : Q3) : Prop := g.insideQ p ∧ g.diffQ p = 0
instance (g : Rectangle) (p : Q3) : Decidable (onDiskQ g p) := by unfold onDiskQ; infer_instance

theorem onDisk_cast (g : Rectangle) (p : Q3) : onDisk g (castP p) ↔ onDiskQ g p := by
  rw [onDisk,onDiskQ,inside_cast,← diff_cast]
  norm_cast

theorem diff_affine (g : Rectangle) (a b : Q3) (h : affineOK g.terms a b)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    g.diffR (mixP (castP a) (castP b) s) =
      mix (g.diffR (castP a)) (g.diffR (castP b)) s := by
  unfold Rectangle.diffR
  rw [height_affine _ _ _ h s hs ht]
  simp [mixP,mix]
  ring

/-! The actual embedded disk and an ambient flattening map. -/
abbrev DiskDomain (g : Rectangle) :=
  {p : R2 // (g.xmin : ℝ) ≤ p.1 ∧ p.1 ≤ (g.xmax : ℝ) ∧
    (g.ymin : ℝ) ≤ p.2 ∧ p.2 ≤ (g.ymax : ℝ)}

def graph (g : Rectangle) (p : DiskDomain g) : R3 :=
  (p.val.1,p.val.2,heightR g.terms p.val)

def graphHomeo (g : Rectangle) : DiskDomain g ≃ₜ ↥(range (graph g)) where
  toFun := fun p => ⟨graph g p,⟨p,rfl⟩⟩
  invFun := fun q => ⟨projection q.val,by
    obtain ⟨p,hp⟩ := q.property
    rw [← hp]
    exact p.property⟩
  left_inv := by intro p; rfl
  right_inv := by
    intro q
    apply Subtype.ext
    obtain ⟨p,hp⟩ := q.property
    rw [← hp]
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).prodMk
        ((height_continuous g.terms).comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

theorem graph_range (g : Rectangle) (p : R3) : p ∈ range (graph g) ↔ onDisk g p := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.property,sub_self _⟩
  · rintro ⟨h,hh⟩
    refine ⟨⟨projection p,h⟩,?_⟩
    have hz := sub_eq_zero.mp hh
    exact Prod.ext rfl (Prod.ext rfl hz.symm)

/-- Global vertical shear flattening the exact graph, with explicit inverse. -/
def flatten (g : Rectangle) : R3 ≃ₜ R3 where
  toFun := fun p => (p.1,p.2.1,g.diffR p)
  invFun := fun p => (p.1,p.2.1,p.2.2+heightR g.terms (projection p))
  left_inv := by intro p; simp [Rectangle.diffR,projection]
  right_inv := by intro p; simp [Rectangle.diffR,projection]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub ((height_continuous g.terms).comp
      (continuous_fst.prodMk continuous_snd.fst))))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add ((height_continuous g.terms).comp
      (continuous_fst.prodMk continuous_snd.fst))))

theorem flatten_graph (g : Rectangle) (p : DiskDomain g) :
    flatten g (graph g p) = (p.val.1,p.val.2,0) := by
  change (_,_,_ - _) = _
  simp [graph,projection]

/-! Finite piece certificates. -/

def strictlyOutside (g : Rectangle) (a b : Q3) : Prop :=
  (a.1 ≤ g.xmin ∧ b.1 ≤ g.xmin ∧ (a.1 < g.xmin ∨ b.1 < g.xmin)) ∨
  (g.xmax ≤ a.1 ∧ g.xmax ≤ b.1 ∧ (g.xmax < a.1 ∨ g.xmax < b.1)) ∨
  (a.2.1 ≤ g.ymin ∧ b.2.1 ≤ g.ymin ∧ (a.2.1 < g.ymin ∨ b.2.1 < g.ymin)) ∨
  (g.ymax ≤ a.2.1 ∧ g.ymax ≤ b.2.1 ∧ (g.ymax < a.2.1 ∨ g.ymax < b.2.1))

instance (g : Rectangle) (a b : Q3) : Decidable (strictlyOutside g a b) := by
  unfold strictlyOutside
  infer_instance

theorem outside_sound (g : Rectangle) (a b : Q3) (h : strictlyOutside g a b)
    (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ¬ g.insideR (mixP (castP a) (castP b) s) := by
  intro hi
  rcases h with h | h | h | h
  · have hh : mix (a.1 : ℝ) (b.1 : ℝ) s < (g.xmin : ℝ) :=
      mix_lt (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
        (by exact_mod_cast h.2.2) hs ht
    exact (not_lt_of_ge hi.1) hh
  · have hh : (g.xmax : ℝ) < mix (a.1 : ℝ) (b.1 : ℝ) s :=
      mix_gt (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
        (by exact_mod_cast h.2.2) hs ht
    exact (not_lt_of_ge hi.2.1) hh
  · have hh : mix (a.2.1 : ℝ) (b.2.1 : ℝ) s < (g.ymin : ℝ) :=
      mix_lt (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
        (by exact_mod_cast h.2.2) hs ht
    exact (not_lt_of_ge hi.2.2.1) hh
  · have hh : (g.ymax : ℝ) < mix (a.2.1 : ℝ) (b.2.1 : ℝ) s :=
      mix_gt (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
        (by exact_mod_cast h.2.2) hs ht
    exact (not_lt_of_ge hi.2.2.2) hh

def sameSign (a b : ℚ) : Prop := (0<a ∧ 0<b) ∨ (a<0 ∧ b<0)
instance (a b : ℚ) : Decidable (sameSign a b) := by unfold sameSign; infer_instance

theorem sameSign_sound (a b : ℚ) (h : sameSign a b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    mix (a : ℝ) (b : ℝ) s ≠ 0 := by
  intro he
  rcases h with h | h
  · have ha : 0 < (a : ℝ) := by exact_mod_cast h.1
    have hb : 0 < (b : ℝ) := by exact_mod_cast h.2
    have hm : 0 < min (a : ℝ) (b : ℝ) := lt_min ha hb
    have hh := mix_ge (min_le_left (a : ℝ) (b : ℝ)) (min_le_right (a : ℝ) (b : ℝ)) hs ht
    linarith
  · have ha : (a : ℝ) < 0 := by exact_mod_cast h.1
    have hb : (b : ℝ) < 0 := by exact_mod_cast h.2
    have hm : max (a : ℝ) (b : ℝ) < 0 := max_lt ha hb
    have hh := mix_le (le_max_left (a : ℝ) (b : ℝ)) (le_max_right (a : ℝ) (b : ℝ)) hs ht
    linarith

inductive Claim where
  | outside
  | noHit
  | hit (r : ℚ) (up : Bool)
  deriving DecidableEq, Repr

structure Piece where
  lo : ℚ
  hi : ℚ
  claim : Claim
  deriving Repr

def Piece.root (p : Piece) : List ℚ :=
  match p.claim with | .hit r _ => [r] | _ => []

def Piece.ok (g : Rectangle) (a b : V) (p : Piece) : Prop :=
  p.lo < p.hi ∧
  let u := atQ a b p.lo
  let v := atQ a b p.hi
  affineOK g.terms u v ∧
  match p.claim with
  | .outside => strictlyOutside g u v ∧ ¬onDiskQ g u ∧ ¬onDiskQ g v
  | .noHit => sameSign (g.diffQ u) (g.diffQ v)
  | .hit r up => p.lo < r ∧ r < p.hi ∧ onDiskQ g (atQ a b r) ∧
      g.innerQ (atQ a b r) ∧
      (if up then g.diffQ u < 0 ∧ 0 < g.diffQ v else 0 < g.diffQ u ∧ g.diffQ v < 0)

instance (g : Rectangle) (a b : V) (p : Piece) : Decidable (p.ok g a b) := by
  unfold Piece.ok
  cases p.claim <;> infer_instance

theorem piece_affine (g : Rectangle) (a b : V) (p : Piece) (h : p.ok g a b)
    (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    g.diffR (atR a b (mix (p.lo : ℝ) (p.hi : ℝ) s)) =
      mix (g.diffQ (atQ a b p.lo) : ℝ) (g.diffQ (atQ a b p.hi) : ℝ) s := by
  rw [at_affine,diff_affine _ _ _ h.2.1 s hs ht,← diff_cast,← diff_cast]

theorem Piece.sound (g : Rectangle) (a b : V) (p : Piece) (h : p.ok g a b)
    (t : ℝ) (ht : (p.lo : ℝ) ≤ t) (ht' : t ≤ (p.hi : ℝ)) :
    onDisk g (atR a b t) ↔ ∃ r ∈ p.root, t = (r : ℝ) := by
  have huv : (p.lo : ℝ) < p.hi := by exact_mod_cast h.1
  obtain ⟨s,hs,hs',he⟩ := mix_parameter huv ht ht'
  have hf := piece_affine g a b p h s hs hs'
  rw [← he] at hf
  cases hc : p.claim with
  | outside =>
    have hh := h.2.2
    rw [hc] at hh
    simp only [Piece.root,hc,List.not_mem_nil,false_and,exists_false]
    refine ⟨?_,False.elim⟩
    intro hz
    rcases eq_or_lt_of_le hs with e | e
    · have hu : t = (p.lo : ℝ) := by rw [he,← e]; simp [mix]
      rw [hu,← at_cast,onDisk_cast] at hz
      exact hh.2.1 hz
    rcases lt_or_eq_of_le hs' with ee | ee
    · rw [he,at_affine] at hz
      exact outside_sound _ _ _ hh.1 s e ee hz.1
    · have hv : t = (p.hi : ℝ) := by rw [he,ee]; simp [mix]
      rw [hv,← at_cast,onDisk_cast] at hz
      exact hh.2.2 hz
  | noHit =>
    have hh := h.2.2
    rw [hc] at hh
    simp only [Piece.root,hc,List.not_mem_nil,false_and,exists_false]
    refine ⟨?_,False.elim⟩
    intro hz
    exact sameSign_sound _ _ hh s hs hs' (hf.symm.trans hz.2)
  | hit r up =>
    have hh := h.2.2
    rw [hc] at hh
    have hr : (p.lo : ℝ) < r := by exact_mod_cast hh.1
    have hr' : (r : ℝ) < p.hi := by exact_mod_cast hh.2.1
    have hz : onDisk g (atR a b (r : ℝ)) := by
      rw [← at_cast,onDisk_cast]
      exact hh.2.2.1
    obtain ⟨q,hq,hq',hqeq⟩ := mix_parameter huv hr.le hr'.le
    have hg := piece_affine g a b p h q hq hq'
    rw [← hqeq] at hg
    have hne : (g.diffQ (atQ a b p.lo) : ℝ) ≠ (g.diffQ (atQ a b p.hi) : ℝ) := by
      have hp := hh.2.2.2.2
      split at hp
      · exact_mod_cast (ne_of_lt (hp.1.trans hp.2))
      · exact_mod_cast (ne_of_gt (hp.2.trans hp.1))
    simp only [Piece.root,hc,List.mem_singleton,exists_eq_left]
    constructor
    · intro ht0
      have heq : mix (g.diffQ (atQ a b p.lo) : ℝ) (g.diffQ (atQ a b p.hi) : ℝ) s =
          mix (g.diffQ (atQ a b p.lo) : ℝ) (g.diffQ (atQ a b p.hi) : ℝ) q :=
        hf.symm.trans (ht0.2.trans (hz.2.symm.trans hg))
      have hh' : (s-q)*((g.diffQ (atQ a b p.hi) : ℝ)-(g.diffQ (atQ a b p.lo) : ℝ)) = 0 := by
        unfold mix at heq
        linear_combination heq
      have he' : s=q := sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right
        (sub_ne_zero.mpr hne.symm))
      rw [he,hqeq,he']
    · intro e
      rw [e]
      exact hz

def cover (start finish : ℚ) : List Piece → Prop
  | [] => start=finish
  | p::ps => p.lo=start ∧ p.lo<p.hi ∧ cover p.hi finish ps

instance coverDecidable (u v : ℚ) (ps : List Piece) : Decidable (cover u v ps) := by
  induction ps generalizing u with
  | nil => unfold cover; infer_instance
  | cons p ps ih =>
    letI := ih p.hi
    unfold cover
    infer_instance

theorem cover_point (u v : ℚ) (ps : List Piece) (h : cover u v ps)
    (t : ℝ) (ht : (u : ℝ) ≤ t) (ht' : t ≤ (v : ℝ)) (hn : u < v) :
    ∃ p ∈ ps, (p.lo : ℝ) ≤ t ∧ t ≤ (p.hi : ℝ) := by
  induction ps generalizing u with
  | nil =>
    have he : u=v := h
    exact (hn.ne he).elim
  | cons p ps ih =>
    rcases h with ⟨he,hp,hrest⟩
    subst u
    by_cases hle : t ≤ (p.hi : ℝ)
    · exact ⟨p,by simp,ht,hle⟩
    · have hlt : p.hi < v := by
        have h' : (p.hi : ℝ) < (v : ℝ) := (lt_of_not_ge hle).trans_le ht'
        exact_mod_cast h'
      obtain ⟨q,hq,hqa,hqb⟩ := ih p.hi hrest (le_of_lt (lt_of_not_ge hle)) hlt
      exact ⟨q,by simp [hq],hqa,hqb⟩

theorem cover_bounds (u v : ℚ) (ps : List Piece) (h : cover u v ps) :
    u ≤ v ∧ ∀ p ∈ ps, u ≤ p.lo ∧ p.hi ≤ v := by
  induction ps generalizing u with
  | nil =>
    have he : u=v := h
    simp [he]
  | cons p ps ih =>
    rcases h with ⟨he,hp,hr⟩
    subst u
    have hh := ih p.hi hr
    refine ⟨hp.le.trans hh.1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨le_rfl,hh.1⟩
    · exact ⟨hp.le.trans (hh.2 q hq).1,(hh.2 q hq).2⟩

def edgeOK (g : Rectangle) (a b : V) (ps : List Piece) : Prop :=
  cover 0 1 ps ∧ ps.all (fun p => decide (p.ok g a b)) = true
instance (g : Rectangle) (a b : V) (ps : List Piece) : Decidable (edgeOK g a b ps) := by
  unfold edgeOK; infer_instance

theorem edge_sound (g : Rectangle) (a b : V) (ps : List Piece) (h : edgeOK g a b ps)
    (t : Time) :
    onDisk g (atR a b t.val) ↔ ∃ r ∈ ps.flatMap Piece.root, t.val = (r : ℝ) := by
  constructor
  · intro hh
    obtain ⟨p,hp,hl,hu⟩ := cover_point 0 1 ps h.1 t.val
      (by simpa using t.property.1) (by simpa using t.property.2) (by norm_num)
    have hc : p.ok g a b := of_decide_eq_true (List.all_eq_true.mp h.2 p hp)
    obtain ⟨r,hr,he⟩ := (p.sound g a b hc t.val hl hu).mp hh
    exact ⟨r,List.mem_flatMap.mpr ⟨p,hp,hr⟩,he⟩
  · rintro ⟨r,hr,he⟩
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hr
    have hc : p.ok g a b := of_decide_eq_true (List.all_eq_true.mp h.2 p hp)
    cases hcl : p.claim with
    | outside => simp [Piece.root,hcl] at hm
    | noHit => simp [Piece.root,hcl] at hm
    | hit q up =>
      have hrq : r=q := by simpa [Piece.root,hcl] using hm
      subst r
      have hh := hc.2.2
      rw [hcl] at hh
      rw [he,← at_cast,onDisk_cast]
      exact hh.2.2.1

#print axioms graphHomeo
#print axioms graph_range
#print axioms flatten
#print axioms flatten_graph
#print axioms height_affine
#print axioms Piece.sound
#print axioms edge_sound

end KnotGeometry.GraphDisks
