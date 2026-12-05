import KnotGeometry.PolygonRealization
import Mathlib.Topology.PartialHomeomorph

/-!
Explicit transverse charts for a rectilinear PL edge, with mitered
normal sections at the endpoints. The inverse is rational with a
strictly positive denominator on the whole open normal strip.
Adjacent edges with the same cross-section have a common separating
plane. This supplies local embedding and open-interior arguments
without a general tubular-neighborhood or invariance-of-domain axiom.
-/
noncomputable section
namespace KnotGeometry.MiterEdge
open Set
abbrev Space := ℝ × ℝ × ℝ

structure Data where
  x : ℝ
  y : ℝ
  z0 : ℝ
  z1 : ℝ
  dx : ℝ
  dy : ℝ
  L : ℝ
  a : ℝ
  b : ℝ
  unit : dx^2+dy^2=1
  long : 4≤L
  abnd : |a|≤1
  bbnd : |b|≤1

namespace Data
variable (E : Data)

def normalCoord (p : Space) : ℝ := -E.dy*(p.1-E.x)+E.dx*(p.2.1-E.y)
def longCoord (p : Space) : ℝ := E.dx*(p.1-E.x)+E.dy*(p.2.1-E.y)
def den (u : ℝ) : ℝ := E.L+u*(E.b-E.a)

theorem den_pos (u : ℝ) (hu : |u|<1) : 0<E.den u := by
  have hd : |E.b-E.a|≤2 := (abs_sub _ _).trans (by linarith [E.abnd,E.bbnd])
  have hm : |u*(E.b-E.a)|<2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hd (abs_nonneg u)
    linarith
  have hn := neg_le_abs (u*(E.b-E.a))
  unfold den
  linarith [E.long]

def xi (q : Space) : ℝ := E.L*q.1+q.2.1*(E.a+(E.b-E.a)*q.1)

def forward (q : Space) : Space :=
  (E.x+E.dx*E.xi q-E.dy*q.2.1,
   E.y+E.dy*E.xi q+E.dx*q.2.1,
   E.z0+(E.z1-E.z0)*q.1+q.2.2)

def timeInv (p : Space) : ℝ :=
  (E.longCoord p-E.a*E.normalCoord p)/E.den (E.normalCoord p)

def inverse (p : Space) : Space :=
  (E.timeInv p,E.normalCoord p,p.2.2-E.z0-(E.z1-E.z0)*E.timeInv p)

def source (_E : Data) : Set Space := {q | |q.2.1|<1}
def target : Set Space := {p | |E.normalCoord p|<1}

theorem normal_forward (q : Space) : E.normalCoord (E.forward q)=q.2.1 := by
  unfold normalCoord forward
  dsimp only
  linear_combination q.2.1*E.unit

theorem long_forward (q : Space) : E.longCoord (E.forward q)=E.xi q := by
  unfold longCoord forward
  dsimp only
  linear_combination E.xi q*E.unit

theorem timeInv_forward (q : Space) (hq : q∈E.source) : E.timeInv (E.forward q)=q.1 := by
  unfold timeInv
  rw [E.long_forward,E.normal_forward]
  apply (div_eq_iff (E.den_pos _ hq).ne').mpr
  unfold xi den
  ring

theorem inverse_forward (q : Space) (hq : q∈E.source) : E.inverse (E.forward q)=q := by
  apply Prod.ext
  · exact E.timeInv_forward q hq
  · apply Prod.ext
    · exact E.normal_forward q
    · change E.z0+(E.z1-E.z0)*q.1+q.2.2-E.z0-
        (E.z1-E.z0)*E.timeInv (E.forward q)=q.2.2
      rw [E.timeInv_forward q hq]
      ring

theorem xi_inverse (p : Space) (hp : p∈E.target) : E.xi (E.inverse p)=E.longCoord p := by
  have he := (div_mul_cancel₀ (E.longCoord p-E.a*E.normalCoord p)
    (E.den_pos _ hp).ne')
  change E.timeInv p*E.den (E.normalCoord p)=E.longCoord p-E.a*E.normalCoord p at he
  change E.L*E.timeInv p+E.normalCoord p*(E.a+(E.b-E.a)*E.timeInv p)=E.longCoord p
  unfold den at he
  linear_combination he

theorem forward_inverse (p : Space) (hp : p∈E.target) : E.forward (E.inverse p)=p := by
  apply Prod.ext
  · change E.x+E.dx*E.xi (E.inverse p)-E.dy*E.normalCoord p=p.1
    rw [E.xi_inverse p hp]
    unfold longCoord normalCoord
    linear_combination (p.1-E.x)*E.unit
  · apply Prod.ext
    · change E.y+E.dy*E.xi (E.inverse p)+E.dx*E.normalCoord p=p.2.1
      rw [E.xi_inverse p hp]
      unfold longCoord normalCoord
      linear_combination (p.2.1-E.y)*E.unit
    · change E.z0+(E.z1-E.z0)*E.timeInv p+
        (p.2.2-E.z0-(E.z1-E.z0)*E.timeInv p)=p.2.2
      ring

theorem normal_continuous : Continuous E.normalCoord := by unfold normalCoord; fun_prop
theorem long_continuous : Continuous E.longCoord := by unfold longCoord; fun_prop
theorem forward_continuous : Continuous E.forward := by unfold forward xi; fun_prop

theorem timeInv_continuousOn : ContinuousOn E.timeInv E.target := by
  have hc : Continuous (fun p => E.den (E.normalCoord p)) := by
    unfold den
    exact continuous_const.add (E.normal_continuous.mul continuous_const)
  exact (E.long_continuous.sub (continuous_const.mul E.normal_continuous)).continuousOn.div
    hc.continuousOn (fun p hp => (E.den_pos _ hp).ne')

theorem inverse_continuousOn : ContinuousOn E.inverse E.target := by
  exact E.timeInv_continuousOn.prodMk
    (E.normal_continuous.continuousOn.prodMk
      ((continuous_snd.snd.sub continuous_const).continuousOn.sub
        (continuousOn_const.mul E.timeInv_continuousOn)))

theorem source_open : IsOpen E.source :=
  isOpen_lt continuous_snd.fst.abs continuous_const

theorem target_open : IsOpen E.target :=
  isOpen_lt E.normal_continuous.abs continuous_const

/-- A genuine open local chart, including the miter cross-sections
and both sides of each endpoint plane. -/
def chart : PartialHomeomorph Space Space where
  toFun := E.forward
  invFun := E.inverse
  source := E.source
  target := E.target
  map_source' q hq := by change |E.normalCoord (E.forward q)|<1; rw [E.normal_forward]; exact hq
  map_target' p hp := hp
  left_inv' := E.inverse_forward
  right_inv' := E.forward_inverse
  open_source := E.source_open
  open_target := E.target_open
  continuousOn_toFun := E.forward_continuous.continuousOn
  continuousOn_invFun := E.inverse_continuousOn

theorem forward_injectiveOn : Set.InjOn E.forward E.source := by
  intro p hp q hq he
  exact (E.inverse_forward p hp).symm.trans ((congrArg E.inverse he).trans (E.inverse_forward q hq))

def startSide (p : Space) : ℝ := E.longCoord p-E.a*E.normalCoord p
def endSide (p : Space) : ℝ := E.longCoord p-E.L-E.b*E.normalCoord p

theorem startSide_forward (q : Space) : E.startSide (E.forward q)=q.1*E.den q.2.1 := by
  rw [startSide,E.long_forward,E.normal_forward]
  unfold xi den
  ring

theorem endSide_forward (q : Space) : E.endSide (E.forward q)=(q.1-1)*E.den q.2.1 := by
  rw [endSide,E.long_forward,E.normal_forward]
  unfold xi den
  ring

theorem startSide_inverse (p : Space) (hp : p∈E.target) :
    E.startSide p=(E.inverse p).1*E.den (E.inverse p).2.1 := by
  rw [← E.startSide_forward (E.inverse p),E.forward_inverse p hp]

theorem endSide_inverse (p : Space) (hp : p∈E.target) :
    E.endSide p=((E.inverse p).1-1)*E.den (E.inverse p).2.1 := by
  rw [← E.endSide_forward (E.inverse p),E.forward_inverse p hp]

def plane (x y nx ny : ℝ) (p : Space) : ℝ :=
  (p.1-x)*ny-(p.2.1-y)*nx

theorem startSide_plane (p : Space) :
    E.startSide p=plane E.x E.y (E.a*E.dx-E.dy) (E.a*E.dy+E.dx) p := by
  unfold startSide longCoord normalCoord plane
  ring

theorem endSide_plane (p : Space) :
    E.endSide p=plane (E.x+E.L*E.dx) (E.y+E.L*E.dy)
      (E.b*E.dx-E.dy) (E.b*E.dy+E.dx) p := by
  unfold endSide longCoord normalCoord plane
  linear_combination E.L*E.unit

structure Join (E F : Data) : Prop where
  x_eq : E.x+E.L*E.dx=F.x
  y_eq : E.y+E.L*E.dy=F.y
  z_eq : E.z1=F.z0
  nx_eq : E.b*E.dx-E.dy=F.a*F.dx-F.dy
  ny_eq : E.b*E.dy+E.dx=F.a*F.dy+F.dx

theorem join_face {F : Data} (h : Join E F) (u v : ℝ) :
    E.forward (1,u,v)=F.forward (0,u,v) := by
  apply Prod.ext
  · change E.x+E.dx*(E.L*1+u*(E.a+(E.b-E.a)*1))-E.dy*u =
      F.x+F.dx*(F.L*0+u*(F.a+(F.b-F.a)*0))-F.dy*u
    linear_combination h.x_eq+u*h.nx_eq
  · apply Prod.ext
    · change E.y+E.dy*(E.L*1+u*(E.a+(E.b-E.a)*1))+E.dx*u =
        F.y+F.dy*(F.L*0+u*(F.a+(F.b-F.a)*0))+F.dx*u
      linear_combination h.y_eq+u*h.ny_eq
    · change E.z0+(E.z1-E.z0)*1+v=F.z0+(F.z1-F.z0)*0+v
      linarith [h.z_eq]

theorem join_plane {F : Data} (h : Join E F) (p : Space) :
    E.endSide p=F.startSide p := by
  rw [E.endSide_plane,F.startSide_plane,h.x_eq,h.y_eq,h.nx_eq,h.ny_eq]

/-- Points with t in [0,1) of the incoming edge cannot coincide
with points at t in [0,1) of the outgoing edge. -/
theorem adjacent_disjoint {F : Data} (h : Join E F) (q r : Space)
    (hq : q∈E.source) (hr : r∈F.source) (ht : q.1<1) (ht' : 0≤r.1) :
    E.forward q≠F.forward r := by
  intro he
  have hp := E.join_plane h (E.forward q)
  rw [E.endSide_forward,he,F.startSide_forward] at hp
  have ha := mul_neg_of_neg_of_pos (sub_neg.mpr ht) (E.den_pos _ hq)
  have hb := mul_nonneg ht' (F.den_pos _ hr).le
  linarith

/-! Local openness, including the actual corner across the shared
miter section. Use both open charts to cover a neighborhood of a
point on that section. -/
def crossInterior (ρ : ℝ) : Set Space :=
  {q | q.2.1^2+q.2.2^2<ρ^2}

theorem cross_open (ρ : ℝ) : IsOpen (crossInterior ρ) :=
  isOpen_lt ((continuous_snd.fst.pow 2).add (continuous_snd.snd.pow 2)) continuous_const

def block (ρ : ℝ) : Set Space :=
  E.forward '' {q | 0≤q.1 ∧ q.1≤1 ∧ q∈crossInterior ρ}

theorem cross_source (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1)
    (q : Space) (hq : q∈crossInterior ρ) : q∈E.source := by
  change |q.2.1|<1
  change q.2.1^2+q.2.2^2<ρ^2 at hq
  have hr : ρ^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ') (show 0≤1+ρ by linarith)]
  by_contra hn
  push_neg at hn
  have hm : 0 ≤ |q.2.1|+1 := by positivity
  have hp := mul_nonneg (sub_nonneg.mpr hn) hm
  have hh : 1 ≤ |q.2.1|^2 := by nlinarith
  rw [sq_abs] at hh
  nlinarith [sq_nonneg q.2.2]

theorem edge_open_patch (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1)
    (q : Space) (hq : q∈crossInterior ρ) (h0 : 0<q.1) (h1 : q.1<1) :
    ∃ U : Set Space, IsOpen U ∧ E.forward q∈U ∧ U⊆E.block ρ := by
  let V : Set Space := {q | 0<q.1 ∧ q.1<1} ∩ crossInterior ρ
  have hv : IsOpen V := ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter (cross_open ρ)
  have hs : V⊆E.source := fun p hp => E.cross_source ρ hρ hρ' p hp.2
  refine ⟨E.forward '' V,E.chart.isOpen_image_of_subset_source hv hs,
    ⟨q,⟨⟨h0,h1⟩,hq⟩,rfl⟩,?_⟩
  rintro p ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1.1.le,hx.1.2.le,hx.2⟩,rfl⟩

theorem vertex_open_patch {F : Data} (h : Join E F)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1) (u v : ℝ)
    (hc : u^2+v^2<ρ^2) :
    ∃ U : Set Space, IsOpen U ∧ E.forward (1,u,v)∈U ∧ U⊆E.block ρ ∪ F.block ρ := by
  let V : Set Space := {q | 0<q.1} ∩ crossInterior ρ
  let W : Set Space := {q | q.1<1} ∩ crossInterior ρ
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter (cross_open ρ)
  have hW : IsOpen W := (isOpen_lt continuous_fst continuous_const).inter (cross_open ρ)
  have hVs : V⊆E.source := fun p hp => E.cross_source ρ hρ hρ' p hp.2
  have hWs : W⊆F.source := fun p hp => F.cross_source ρ hρ hρ' p hp.2
  let U := (E.forward '' V)∩(F.forward '' W)
  refine ⟨U,(E.chart.isOpen_image_of_subset_source hV hVs).inter
    (F.chart.isOpen_image_of_subset_source hW hWs),?_,?_⟩
  · refine ⟨⟨(1,u,v),⟨by norm_num,hc⟩,rfl⟩,?_⟩
    exact ⟨(0,u,v),⟨by norm_num,hc⟩,(E.join_face h u v).symm⟩
  · rintro p ⟨⟨q,hq,hq'⟩,⟨r,hr,hr'⟩⟩
    have hE := E.endSide_forward q
    rw [hq'] at hE
    have hF := F.startSide_forward r
    rw [hr'] at hF
    have hh := hE.symm.trans ((E.join_plane h p).trans hF)
    by_cases hside : q.1≤1
    · left
      exact ⟨q,⟨hq.1.le,hside,hq.2⟩,hq'⟩
    · right
      have ha := mul_pos (sub_pos.mpr (lt_of_not_ge hside)) (E.den_pos _ (hVs hq))
      have hb : 0<r.1 := by
        apply pos_of_mul_pos_right (show 0<r.1*F.den r.2.1 by linarith)
          (F.den_pos _ (hWs hr)).le
      exact ⟨r,⟨hb.le,hr.1.le,hr.2⟩,hr'⟩

#print axioms den_pos
#print axioms inverse_forward
#print axioms forward_inverse
#print axioms chart
#print axioms forward_injectiveOn
#print axioms join_face
#print axioms join_plane
#print axioms adjacent_disjoint
#print axioms edge_open_patch
#print axioms vertex_open_patch
end Data
end KnotGeometry.MiterEdge
