import KnotGeometry.SquarePhaseDegree
import KnotGeometry.PolygonCycle
import KnotGeometry.MiterTube

/-! A cyclic parametrization of the ordinary square perimeter, with
the complete right edge carrying the first interval. This is the
boundary chart for a meridian disk with a prescribed attaching arc. -/
noncomputable section
namespace KnotGeometry.SquareBoundaryChart
open Set PolygonCycle
open SquarePhaseDegree (XY Perimeter square_mem bound)
open scoped Topology

def corner (i : Edge 3) : XY :=
  if i.val=0 then (1,-1) else if i.val=1 then (1,1) else if i.val=2 then (-1,1) else (-1,-1)

def edgeVal (i : Edge 3) (t : Time) : XY :=
  ((1-t.val)*(corner i).1+t.val*(corner (next i)).1,
   (1-t.val)*(corner i).2+t.val*(corner (next i)).2)

theorem edge_coords (t : Time) :
    edgeVal 0 t=(1,2*t.val-1) ∧
    edgeVal 1 t=(1-2*t.val,1) ∧
    edgeVal 2 t=(-1,1-2*t.val) ∧
    edgeVal 3 t=(2*t.val-1,-1) := by
  constructor
  · change ((1-t.val)*(1:ℝ)+t.val*(1:ℝ),(1-t.val)*(-1:ℝ)+t.val*(1:ℝ))=(1,2*t.val-1)
    apply Prod.ext <;> ring
  constructor
  · change ((1-t.val)*(1:ℝ)+t.val*(-1:ℝ),(1-t.val)*(1:ℝ)+t.val*(1:ℝ))=(1-2*t.val,1)
    apply Prod.ext <;> ring
  constructor
  · change ((1-t.val)*(-1:ℝ)+t.val*(-1:ℝ),(1-t.val)*(1:ℝ)+t.val*(-1:ℝ))=(-1,1-2*t.val)
    apply Prod.ext <;> ring
  · change ((1-t.val)*(-1:ℝ)+t.val*(1:ℝ),(1-t.val)*(-1:ℝ)+t.val*(-1:ℝ))=(2*t.val-1,-1)
    apply Prod.ext <;> ring

theorem linear_bound (t : Time) : |2*t.val-1|≤1 := by
  apply abs_le.mpr
  constructor <;> linarith [t.property.1,t.property.2]

theorem edge_mem (i : Edge 3) (t : Time) :
    edgeVal i t∈SquarePhaseDegree.squareSet := by
  apply (square_mem _).mpr
  obtain ⟨h0,h1,h2,h3⟩ := edge_coords t
  have h := linear_bound t
  have hn : |1-2*t.val|≤1 := by
    rw [show 1-2*t.val= -(2*t.val-1) by ring,abs_neg]
    exact h
  fin_cases i
  · change max |(edgeVal 0 t).1| |(edgeVal 0 t).2|=1
    rw [h0]
    norm_num only [abs_one,abs_neg]
    exact max_eq_left h
  · change max |(edgeVal 1 t).1| |(edgeVal 1 t).2|=1
    rw [h1]
    norm_num only [abs_one,abs_neg]
    exact max_eq_right hn
  · change max |(edgeVal 2 t).1| |(edgeVal 2 t).2|=1
    rw [h2]
    norm_num only [abs_one,abs_neg]
    exact max_eq_left hn
  · change max |(edgeVal 3 t).1| |(edgeVal 3 t).2|=1
    rw [h3]
    norm_num only [abs_one,abs_neg]
    exact max_eq_right h

def edgeMap (i : Edge 3) (t : Time) : Perimeter := ⟨edgeVal i t,edge_mem i t⟩

theorem edgeMap_joint : Continuous (fun p : Sample 3 => edgeMap p.1 p.2) := by
  have h : Continuous (fun p : Sample 3 => (corner p.1)) :=
    (continuous_of_discreteTopology : Continuous corner).comp continuous_fst
  have h' : Continuous (fun p : Sample 3 => corner (next p.1)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Edge 3 => corner (next i))).comp continuous_fst
  have ht : Continuous (fun p : Sample 3 => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply Continuous.subtype_mk
  change Continuous (fun p : Sample 3 => edgeVal p.1 p.2)
  unfold edgeVal
  exact (((continuous_const.sub ht).mul h.fst).add (ht.mul h'.fst)).prodMk
    (((continuous_const.sub ht).mul h.snd).add (ht.mul h'.snd))

theorem edge_seam (i : Edge 3) : edgeMap i oneTime=edgeMap (next i) zeroTime := by
  apply Subtype.ext
  change edgeVal i oneTime=edgeVal (next i) zeroTime
  simp [edgeVal,zeroTime,oneTime]

def param : Domain 3 → Perimeter :=
  Quot.lift (fun p : Sample 3 => edgeMap p.1 p.2) (by
    intro x y he
    cases he with
    | join i => exact edge_seam i)

theorem param_continuous : Continuous param := continuous_quot_lift _ edgeMap_joint

theorem edge_injective (i j : Edge 3) (t u : Time)
    (ht : t.val<1) (hu : u.val<1) (h : edgeVal i t=edgeVal j u) :
    i=j ∧ t=u := by
  have ht₀ := t.property.1
  have hu₀ := u.property.1
  obtain ⟨a,b,c,d⟩ := edge_coords t
  obtain ⟨a',b',c',d'⟩ := edge_coords u
  fin_cases i <;> fin_cases j
  · change edgeVal 0 t=edgeVal 0 u at h
    rw [a,a'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (1:ℝ)=(1:ℝ) at hx
    change 2*t.val-1=2*u.val-1 at hy
    exact ⟨rfl,Subtype.ext (by linarith)⟩
  · change edgeVal 0 t=edgeVal 1 u at h
    rw [a,b'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (1:ℝ)=1-2*u.val at hx
    change 2*t.val-1=(1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 0 t=edgeVal 2 u at h
    rw [a,c'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (1:ℝ)=(-1:ℝ) at hx
    change 2*t.val-1=1-2*u.val at hy
    exfalso
    linarith
  · change edgeVal 0 t=edgeVal 3 u at h
    rw [a,d'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (1:ℝ)=2*u.val-1 at hx
    change 2*t.val-1=(-1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 1 t=edgeVal 0 u at h
    rw [b,a'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 1-2*t.val=(1:ℝ) at hx
    change (1:ℝ)=2*u.val-1 at hy
    exfalso
    linarith
  · change edgeVal 1 t=edgeVal 1 u at h
    rw [b,b'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 1-2*t.val=1-2*u.val at hx
    change (1:ℝ)=(1:ℝ) at hy
    exact ⟨rfl,Subtype.ext (by linarith)⟩
  · change edgeVal 1 t=edgeVal 2 u at h
    rw [b,c'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 1-2*t.val=(-1:ℝ) at hx
    change (1:ℝ)=1-2*u.val at hy
    exfalso
    linarith
  · change edgeVal 1 t=edgeVal 3 u at h
    rw [b,d'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 1-2*t.val=2*u.val-1 at hx
    change (1:ℝ)=(-1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 2 t=edgeVal 0 u at h
    rw [c,a'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (-1:ℝ)=(1:ℝ) at hx
    change 1-2*t.val=2*u.val-1 at hy
    exfalso
    linarith
  · change edgeVal 2 t=edgeVal 1 u at h
    rw [c,b'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (-1:ℝ)=1-2*u.val at hx
    change 1-2*t.val=(1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 2 t=edgeVal 2 u at h
    rw [c,c'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (-1:ℝ)=(-1:ℝ) at hx
    change 1-2*t.val=1-2*u.val at hy
    exact ⟨rfl,Subtype.ext (by linarith)⟩
  · change edgeVal 2 t=edgeVal 3 u at h
    rw [c,d'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (-1:ℝ)=2*u.val-1 at hx
    change 1-2*t.val=(-1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 3 t=edgeVal 0 u at h
    rw [d,a'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 2*t.val-1=(1:ℝ) at hx
    change (-1:ℝ)=2*u.val-1 at hy
    exfalso
    linarith
  · change edgeVal 3 t=edgeVal 1 u at h
    rw [d,b'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 2*t.val-1=1-2*u.val at hx
    change (-1:ℝ)=(1:ℝ) at hy
    exfalso
    linarith
  · change edgeVal 3 t=edgeVal 2 u at h
    rw [d,c'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 2*t.val-1=(-1:ℝ) at hx
    change (-1:ℝ)=1-2*u.val at hy
    exfalso
    linarith
  · change edgeVal 3 t=edgeVal 3 u at h
    rw [d,d'] at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 2*t.val-1=2*u.val-1 at hx
    change (-1:ℝ)=(-1:ℝ) at hy
    exact ⟨rfl,Subtype.ext (by linarith)⟩

theorem param_injective : Function.Injective param := by
  intro p q h
  obtain ⟨i,t,ht,rfl⟩ := halfOpen p
  obtain ⟨j,u,hu,rfl⟩ := halfOpen q
  have he : edgeVal i t=edgeVal j u := congrArg Subtype.val h
  obtain ⟨rfl,rfl⟩ := edge_injective i j t u ht hu he
  rfl

theorem param_surjective : Function.Surjective param := by
  intro p
  have hp := (square_mem p.val).mp p.property
  obtain ⟨ha,hb⟩ := bound p
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  by_cases hx : |p.val.1|=1
  · rcases le_or_gt 0 p.val.1 with h|h
    · have h₁ : p.val.1=1 := by rwa [abs_of_nonneg h] at hx
      let t : Time := ⟨(p.val.2+1)/2,by constructor <;> linarith [hb'.1,hb'.2]⟩
      refine ⟨sample 0 t,Subtype.ext ?_⟩
      change edgeVal 0 t=p.val
      rw [(edge_coords t).1]
      apply Prod.ext
      · exact h₁.symm
      · dsimp [t]; ring
    · have h₁ : p.val.1= -1 := by rw [abs_of_neg h] at hx; linarith
      let t : Time := ⟨(1-p.val.2)/2,by constructor <;> linarith [hb'.1,hb'.2]⟩
      refine ⟨sample 2 t,Subtype.ext ?_⟩
      change edgeVal 2 t=p.val
      rw [(edge_coords t).2.2.1]
      apply Prod.ext
      · exact h₁.symm
      · dsimp [t]; ring
  · have hy : |p.val.2|=1 := by
      rcases le_total |p.val.1| |p.val.2| with h|h
      · rwa [max_eq_right h] at hp
      · rw [max_eq_left h] at hp
        exact (hx hp).elim
    rcases le_or_gt 0 p.val.2 with h|h
    · have h₂ : p.val.2=1 := by rwa [abs_of_nonneg h] at hy
      let t : Time := ⟨(1-p.val.1)/2,by constructor <;> linarith [ha'.1,ha'.2]⟩
      refine ⟨sample 1 t,Subtype.ext ?_⟩
      change edgeVal 1 t=p.val
      rw [(edge_coords t).2.1]
      apply Prod.ext
      · dsimp [t]; ring
      · exact h₂.symm
    · have h₂ : p.val.2= -1 := by rw [abs_of_neg h] at hy; linarith
      let t : Time := ⟨(p.val.1+1)/2,by constructor <;> linarith [ha'.1,ha'.2]⟩
      refine ⟨sample 3 t,Subtype.ext ?_⟩
      change edgeVal 3 t=p.val
      rw [(edge_coords t).2.2.2]
      apply Prod.ext
      · dsimp [t]; ring
      · exact h₂.symm

def perimeterHomeo : Domain 3 ≃ₜ Perimeter :=
  (Equiv.ofBijective param ⟨param_injective,param_surjective⟩).toHomeomorphOfContinuousClosed
    param_continuous param_continuous.isClosedMap

theorem perimeter_right (v : Time) : perimeterHomeo (sample 0 v)=SquarePhaseDegree.right v := by
  apply Subtype.ext
  change edgeVal 0 v=(1,2*v.val-1)
  exact (edge_coords v).1

def timeHomeo : Perimeter ≃ₜ AddCircle (4:ℝ) :=
  perimeterHomeo.symm.trans
    ((Equiv.ofBijective (toAddCircle 3) ⟨toAddCircle_injective 3,toAddCircle_surjective 3⟩).toHomeomorphOfContinuousClosed
      (continuous_toAddCircle 3) (continuous_toAddCircle 3).isClosedMap)

theorem right_time (v : Time) : timeHomeo (SquarePhaseDegree.right v)=(v.val:AddCircle (4:ℝ)) := by
  rw [← perimeter_right]
  change toAddCircle 3 (perimeterHomeo.symm (perimeterHomeo (sample 0 v)))=_
  rw [Homeomorph.symm_apply_apply]
  change (↑(timeCoord (0:Edge 3) v):AddCircle (4:ℝ))=_
  simp [timeCoord]

#print axioms edge_coords
#print axioms edgeMap_joint
#print axioms edge_seam
#print axioms edge_injective
#print axioms param_injective
#print axioms param_surjective
#print axioms perimeterHomeo
#print axioms perimeter_right
#print axioms timeHomeo
#print axioms right_time
end KnotGeometry.SquareBoundaryChart
