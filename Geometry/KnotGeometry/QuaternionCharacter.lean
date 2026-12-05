import KnotGeometry.MiterTube
import Mathlib.Analysis.Quaternion

/-!
A concrete global circle-valued map on the complement of an embedded
polygon, using quaternion transport of successive radial directions.
For a point outside the polygon, neighboring unit radial directions
are never antipodal. The normalized quaternion 1-v*u sends the pure
unit u to the pure unit v; the product around the closed polygon
commutes with its initial radial direction. The real part and its
imaginary coefficient in that direction determine a unit complex
number.

This is a construction of a continuous map, not an assumption of a
linking-number or Seifert-surface theorem. Its meridian normalization,
behavior at infinity and reciprocal linking degree remain separate
obligations.
-/
noncomputable section
namespace KnotGeometry.QuaternionCharacter
open Set PolygonCycle PolygonRealization
open scoped Quaternion

abbrev Q := Quaternion ℝ

def pure (p : R3) : Q := ⟨0,p.1,p.2.1,p.2.2⟩

theorem pure_continuous : Continuous pure := by
  let e1 : Q := ⟨0,1,0,0⟩
  let e2 : Q := ⟨0,0,1,0⟩
  let e3 : Q := ⟨0,0,0,1⟩
  have he : pure = fun p : R3 => p.1 • e1+p.2.1 • e2+p.2.2 • e3 := by
    funext p
    apply Quaternion.ext <;> simp [pure,e1,e2,e3]
  rw [he]
  exact ((continuous_fst.smul continuous_const).add
    (continuous_snd.fst.smul continuous_const)).add
      (continuous_snd.snd.smul continuous_const)

theorem pure_injective : Function.Injective pure := by
  intro p q h
  exact Prod.ext (congrArg (fun q : Q => q.imI) h)
    (Prod.ext (congrArg (fun q : Q => q.imJ) h) (congrArg (fun q : Q => q.imK) h))

def normalize (a : Q) : Q := ‖a‖⁻¹ • a

theorem normalize_norm (a : Q) (ha : a≠0) : ‖normalize a‖=1 := by
  rw [normalize,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

theorem normalize_scale (a : Q) (ha : a≠0) : ‖a‖ • normalize a=a := by
  rw [normalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]

theorem normalize_continuous {X : Type*} [TopologicalSpace X] (f : X → Q)
    (hf : Continuous f) (hn : ∀ x,f x≠0) : Continuous (fun x => normalize (f x)) :=
  (hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hf

def PureUnit (a : Q) : Prop := a.re=0 ∧ ‖a‖=1

theorem pure_square {a : Q} (ha : PureUnit a) : a*a=-1 := by
  have hs := Quaternion.sq_eq_neg_normSq.mpr ha.1
  rw [Quaternion.normSq_eq_norm_mul_self,ha.2,mul_one] at hs
  simpa only [pow_two,Quaternion.coe_one] using hs

def transportRaw (u v : Q) : Q := 1-v*u

theorem raw_nonzero {u v : Q} (hu : PureUnit u) (h : v≠ -u) :
    transportRaw u v≠0 := by
  intro he
  have hv : v*u=1 := (sub_eq_zero.mp he).symm
  have hh := congrArg (fun q : Q => q*u) hv
  change v*u*u=1*u at hh
  rw [mul_assoc,pure_square hu,mul_neg,mul_one,one_mul] at hh
  exact h (neg_eq_iff_eq_neg.mp hh)

def transport (u v : Q) : Q := normalize (transportRaw u v)

theorem transport_norm {u v : Q} (hu : PureUnit u) (h : v≠ -u) :
    ‖transport u v‖=1 :=
  normalize_norm _ (raw_nonzero hu h)

theorem raw_intertwines {u v : Q} (hu : PureUnit u) (hv : PureUnit v) :
    transportRaw u v*u=v*transportRaw u v := by
  unfold transportRaw
  rw [sub_mul,one_mul,mul_assoc,pure_square hu,mul_neg,mul_one,
    mul_sub,mul_one,← mul_assoc,pure_square hv,neg_mul,one_mul]
  abel

theorem transport_intertwines {u v : Q} (hu : PureUnit u) (hv : PureUnit v) :
    transport u v*u=v*transport u v := by
  unfold transport normalize
  rw [smul_mul_assoc,mul_smul_comm,raw_intertwines hu hv]

theorem transport_continuous {X : Type*} [TopologicalSpace X] (u v : X → Q)
    (hu : Continuous u) (hv : Continuous v)
    (hp : ∀ x,PureUnit (u x)) (hn : ∀ x,v x≠ -(u x)) :
    Continuous (fun x => transport (u x) (v x)) :=
  normalize_continuous _ (continuous_const.sub (hv.mul hu))
    (fun x => raw_nonzero (hp x) (hn x))

def product (u : ℕ → Q) : ℕ → Q
  | 0 => 1
  | n+1 => transport (u n) (u (n+1))*product u n

theorem product_norm (u : ℕ → Q) (hu : ∀ n,PureUnit (u n))
    (hn : ∀ n,u (n+1)≠ -(u n)) (n : ℕ) :
    ‖product u n‖=1 := by
  induction n with
  | zero => exact norm_one
  | succ n ih =>
    rw [product,norm_mul,transport_norm (hu n) (hn n),ih,mul_one]

theorem product_intertwines (u : ℕ → Q) (hu : ∀ n,PureUnit (u n)) (n : ℕ) :
    product u n*u 0=u n*product u n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,mul_assoc,ih,← mul_assoc,transport_intertwines (hu n) (hu (n+1)),
      mul_assoc]

theorem product_continuous {X : Type*} [TopologicalSpace X]
    (u : X → ℕ → Q) (hc : ∀ n,Continuous (fun x => u x n))
    (hu : ∀ x n,PureUnit (u x n)) (hn : ∀ x n,u x (n+1)≠ -(u x n)) (n : ℕ) :
    Continuous (fun x => product (u x) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (transport_continuous (fun x => u x n) (fun x => u x (n+1))
      (hc n) (hc (n+1)) (fun x => hu x n) (fun x => hn x n)).mul ih

def imagDot (a u : Q) : ℝ := a.imI*u.imI+a.imJ*u.imJ+a.imK*u.imK

theorem imagDot_continuous {X : Type*} [TopologicalSpace X] (a u : X → Q)
    (ha : Continuous a) (hu : Continuous u) : Continuous (fun x => imagDot (a x) (u x)) :=
  (((Quaternion.continuous_imI.comp ha).mul (Quaternion.continuous_imI.comp hu)).add
    ((Quaternion.continuous_imJ.comp ha).mul (Quaternion.continuous_imJ.comp hu))).add
      ((Quaternion.continuous_imK.comp ha).mul (Quaternion.continuous_imK.comp hu))

def coord (a u : Q) : ℂ := ⟨a.re,imagDot a u⟩

theorem coord_continuous {X : Type*} [TopologicalSpace X] (a u : X → Q)
    (ha : Continuous a) (hu : Continuous u) : Continuous (fun x => coord (a x) (u x)) := by
  have he : (fun x => coord (a x) (u x))=
      fun x => ((a x).re:ℂ)+(imagDot (a x) (u x):ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [coord,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [he]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp ha)).add
    ((Complex.continuous_ofReal.comp (imagDot_continuous a u ha hu)).mul continuous_const)

/-- The normalized holonomy lies in the copy of the unit complex
circle whose imaginary axis is the initial radial direction. -/
theorem coord_norm (a u : Q) (ha : ‖a‖=1) (hu : PureUnit u)
    (hc : a*u=u*a) : ‖coord a u‖=1 := by
  have hI := congrArg (fun q : Q => q.imI) hc
  have hJ := congrArg (fun q : Q => q.imJ) hc
  have hK := congrArg (fun q : Q => q.imK) hc
  simp only [Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK,hu.1,
    zero_mul,mul_zero,add_zero,zero_add] at hI hJ hK
  have h1 : a.imJ*u.imK-a.imK*u.imJ=0 := by linarith
  have h2 : a.imK*u.imI-a.imI*u.imK=0 := by linarith
  have h3 : a.imI*u.imJ-a.imJ*u.imI=0 := by linarith
  have hA := Quaternion.normSq_eq_norm_mul_self a
  have hU := Quaternion.normSq_eq_norm_mul_self u
  rw [ha,mul_one,Quaternion.normSq_def'] at hA
  rw [hu.2,mul_one,Quaternion.normSq_def',hu.1,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hU
  have hid : (imagDot a u)^2+
      (a.imJ*u.imK-a.imK*u.imJ)^2+
      (a.imK*u.imI-a.imI*u.imK)^2+
      (a.imI*u.imJ-a.imJ*u.imI)^2 =
      (a.imI^2+a.imJ^2+a.imK^2)*(u.imI^2+u.imJ^2+u.imK^2) := by
    unfold imagDot
    ring
  rw [h1,h2,h3,hU,mul_one] at hid
  norm_num at hid
  have hC := Complex.sq_norm (coord a u)
  rw [Complex.normSq_apply] at hC
  change ‖coord a u‖^2=a.re*a.re+imagDot a u*imagDot a u at hC
  have hn : ‖coord a u‖^2=1 := by linarith
  nlinarith [norm_nonneg (coord a u)]

def circleCoord (a u : Q) (ha : ‖a‖=1) (hu : PureUnit u)
    (hc : a*u=u*a) : Circle :=
  circleOf (coord a u) (coord_norm a u ha hu hc)

/-! Apply the construction to the actual polygon, not merely a
sequence of hypothetical radial directions. -/

abbrev Complement (P : Polygon) := {p : R3 // p∉range (polygonMap P)}

def delta (v : V) (p : R3) : Q :=
  pure ((v.x:ℝ)-p.1,(v.y:ℝ)-p.2.1,(v.z:ℝ)-p.2.2)

theorem delta_continuous (v : V) : Continuous (delta v) :=
  pure_continuous.comp ((continuous_const.sub continuous_fst).prodMk
    ((continuous_const.sub continuous_snd.fst).prodMk (continuous_const.sub continuous_snd.snd)))

theorem vertex_delta_ne (P : Polygon) (p : Complement P) (i : Edge P.n) :
    delta (P.at i) p.val≠0 := by
  intro h
  have hx := congrArg (fun q : Q => q.imI) h
  have hy := congrArg (fun q : Q => q.imJ) h
  have hz := congrArg (fun q : Q => q.imK) h
  change ((P.at i).x:ℝ)-p.val.1=0 at hx
  change ((P.at i).y:ℝ)-p.val.2.1=0 at hy
  change ((P.at i).z:ℝ)-p.val.2.2=0 at hz
  have hp : point (P.at i)=p.val := Prod.ext (by change ((P.at i).x:ℝ)=p.val.1; linarith)
    (Prod.ext (by change ((P.at i).y:ℝ)=p.val.2.1; linarith)
      (by change ((P.at i).z:ℝ)=p.val.2.2; linarith))
  apply p.property
  refine ⟨sample i zeroTime,?_⟩
  change segment (P.at i) (P.at (next i)) zeroTime=p.val
  rw [segment_zero,hp]

def radial (P : Polygon) (p : Complement P) (i : Edge P.n) : Q :=
  normalize (delta (P.at i) p.val)

theorem radial_unit (P : Polygon) (p : Complement P) (i : Edge P.n) :
    PureUnit (radial P p i) := by
  refine ⟨?_,normalize_norm _ (vertex_delta_ne P p i)⟩
  change (‖delta (P.at i) p.val‖⁻¹:ℝ) • (0:ℝ)=0
  simp

theorem radial_continuous (P : Polygon) (i : Edge P.n) :
    Continuous (fun p : Complement P => radial P p i) :=
  normalize_continuous _ ((delta_continuous (P.at i)).comp continuous_subtype_val)
    (fun p => vertex_delta_ne P p i)

/-- Opposite endpoint directions imply the point lies on that closed
edge. This supplies nonvanishing of every transport denominator. -/
theorem radial_nonantipodal (P : Polygon) (p : Complement P) (i : Edge P.n) :
    radial P p (next i)≠ -(radial P p i) := by
  intro he
  let a := P.at i
  let b := P.at (next i)
  let A := ‖delta a p.val‖
  let B := ‖delta b p.val‖
  have hA : 0<A := norm_pos_iff.mpr (vertex_delta_ne P p i)
  have hB : 0<B := norm_pos_iff.mpr (vertex_delta_ne P p (next i))
  have ha : A • radial P p i=delta a p.val :=
    normalize_scale _ (vertex_delta_ne P p i)
  have hb : B • radial P p (next i)=delta b p.val :=
    normalize_scale _ (vertex_delta_ne P p (next i))
  have hsum : B • delta a p.val + A • delta b p.val=0 := by
    rw [← ha,← hb,he]
    simp only [smul_neg,smul_smul]
    rw [mul_comm B A,add_neg_cancel]
  have hx := congrArg (fun q : Q => q.imI) hsum
  have hy := congrArg (fun q : Q => q.imJ) hsum
  have hz := congrArg (fun q : Q => q.imK) hsum
  change B*((a.x:ℝ)-p.val.1)+A*((b.x:ℝ)-p.val.1)=0 at hx
  change B*((a.y:ℝ)-p.val.2.1)+A*((b.y:ℝ)-p.val.2.1)=0 at hy
  change B*((a.z:ℝ)-p.val.2.2)+A*((b.z:ℝ)-p.val.2.2)=0 at hz
  have hd : 0<A+B := add_pos hA hB
  let t : Time := ⟨A/(A+B),div_nonneg hA.le hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hcoord (x y z : ℝ) (h : B*(x-z)+A*(y-z)=0) : lerp x y t.val=z := by
    change (1-A/(A+B))*x+A/(A+B)*y=z
    field_simp [hd.ne'] <;> linarith
  apply p.property
  refine ⟨sample i t,?_⟩
  change segment a b t=p.val
  exact Prod.ext (hcoord _ _ _ hx) (Prod.ext (hcoord _ _ _ hy) (hcoord _ _ _ hz))

def edgeNat (P : Polygon) (n : ℕ) : Edge P.n :=
  ⟨n%(P.n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem edgeNat_next (P : Polygon) (n : ℕ) :
    edgeNat P (n+1)=next (edgeNat P n) := by
  apply Fin.ext
  let N := P.n+1
  let k := n%N
  have hN : 0<N := Nat.succ_pos _
  have hk : k<N := Nat.mod_lt _ hN
  have he : (n+1)%N=(k+1)%N := by
    dsimp [k]
    rw [Nat.add_mod n 1 N,Nat.add_mod (n%N) 1 N,Nat.mod_mod]
  change (n+1)%N=(next (edgeNat P n)).val
  unfold next
  by_cases hh : k+1<N
  · have hh' : (edgeNat P n).val+1<P.n+1 := hh
    rw [dif_pos hh',he,Nat.mod_eq_of_lt hh]
    rfl
  · have hh' : ¬ (edgeNat P n).val+1<P.n+1 := hh
    have hk' : k+1=N := by omega
    rw [dif_neg hh',he,hk',Nat.mod_self]
    rfl

theorem edgeNat_closed (P : Polygon) : edgeNat P (P.n+1)=edgeNat P 0 := by
  apply Fin.ext
  simp [edgeNat]

def directions (P : Polygon) (p : Complement P) (n : ℕ) : Q :=
  radial P p (edgeNat P n)

theorem directions_nonantipodal (P : Polygon) (p : Complement P) (n : ℕ) :
    directions P p (n+1)≠ -(directions P p n) := by
  unfold directions
  rw [edgeNat_next]
  exact radial_nonantipodal P p _

def holonomy (P : Polygon) (p : Complement P) : Q :=
  product (directions P p) (P.n+1)

theorem holonomy_norm (P : Polygon) (p : Complement P) : ‖holonomy P p‖=1 :=
  product_norm _ (fun n => radial_unit P p _) (directions_nonantipodal P p) _

theorem holonomy_commutes (P : Polygon) (p : Complement P) :
    holonomy P p*directions P p 0=directions P p 0*holonomy P p := by
  have he := product_intertwines (directions P p) (fun n => radial_unit P p _) (P.n+1)
  have hc : directions P p (P.n+1)=directions P p 0 := by
    unfold directions
    rw [edgeNat_closed]
  rw [hc] at he
  exact he

theorem holonomy_continuous (P : Polygon) : Continuous (holonomy P) :=
  product_continuous (directions P) (fun n => radial_continuous P _)
    (fun p n => radial_unit P p _) (directions_nonantipodal P) _

/-- An explicitly defined continuous circle-valued map on the
complement of every realized polygon. No auxiliary surface edges or
branch choices occur in this construction. -/
def polygonCharacter (P : Polygon) (p : Complement P) : Circle :=
  circleCoord (holonomy P p) (directions P p 0)
    (holonomy_norm P p) (radial_unit P p _) (holonomy_commutes P p)

theorem polygonCharacter_continuous (P : Polygon) : Continuous (polygonCharacter P) :=
  (coord_continuous (holonomy P) (fun p => directions P p 0)
    (holonomy_continuous P) (radial_continuous P _)).subtype_mk _

#print axioms pure_injective
#print axioms normalize_norm
#print axioms raw_nonzero
#print axioms transport_intertwines
#print axioms product_norm
#print axioms product_intertwines
#print axioms coord_norm
#print axioms radial_nonantipodal
#print axioms edgeNat_closed
#print axioms holonomy_commutes
#print axioms polygonCharacter
#print axioms polygonCharacter_continuous
end KnotGeometry.QuaternionCharacter
