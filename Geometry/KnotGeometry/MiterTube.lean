import KnotGeometry.MiterEdge
import KnotGeometry.FramingCoordinates

/-!
Glue the explicit mitered edge charts around an embedded polygon.
Small radius separates all nonadjacent pairs by compactness, adjacent
pairs by the common miter plane, and points of one edge by its explicit
inverse. Openness of the actual tube interior includes its vertices.
The tube is built from the given polygon, rather than a hypothesized
tubular neighborhood.
-/
noncomputable section
namespace KnotGeometry.MiterTube
open Set PolygonCycle PolygonRealization MiterEdge
open scoped Topology
set_option maxHeartbeats 4000000

def prev {n : ℕ} (i : Edge n) : Edge n :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨n,by omega⟩

theorem next_prev {n : ℕ} (i : Edge n) : next (prev i)=i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : 0 < i.val
  · have hv : (prev i).val = i.val-1 := by simp [prev,h]
    have hh : (prev i).val+1 < n+1 := by omega
    unfold next
    rw [dif_pos hh]
    change (prev i).val+1=i.val
    omega
  · have hv : (prev i).val=n := by simp [prev,h]
    have hh : ¬ (prev i).val+1 < n+1 := by omega
    unfold next
    rw [dif_neg hh]
    change 0=i.val
    omega

theorem prev_next {n : ℕ} (i : Edge n) : prev (next i)=i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val+1 < n+1
  · have hv : (next i).val=i.val+1 := by simp [next,h]
    have hh : 0 < (next i).val := by omega
    unfold prev
    rw [dif_pos hh]
    change (next i).val-1=i.val
    omega
  · have hv : (next i).val=0 := by simp [next,h]
    have hh : ¬ 0 < (next i).val := by omega
    unfold prev
    rw [dif_neg hh]
    change n=i.val
    omega

theorem next_injective (n : ℕ) : Function.Injective (@next n) := by
  intro i j h
  have he := congrArg (@prev n) h
  simpa only [prev_next] using he

theorem half_sample_injective {n : ℕ} {i j : Edge n} {t u : Time}
    (ht : t.val<1) (hu : u.val<1) (h : sample i t=sample j u) :
    i=j ∧ t=u := by
  have he := congrArg (toAddCircle n) h
  exact time_inj ht hu ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    (time_mem i t ht) (time_mem j u hu)).mp he)

/-- Equality of two closed edge parameters can occur only on the same
edge or adjacent edges, including the cyclic last-to-first seam. -/
theorem sample_incidence {n : ℕ} {i j : Edge n} {t u : Time}
    (h : sample i t=sample j u) : i=j ∨ next i=j ∨ next j=i := by
  rcases lt_or_eq_of_le t.property.2 with ht|ht
  · rcases lt_or_eq_of_le u.property.2 with hu|hu
    · exact Or.inl (half_sample_injective ht hu h).1
    · have he : u=oneTime := Subtype.ext hu
      subst u
      rw [sample_end] at h
      exact Or.inr (Or.inr (half_sample_injective (by norm_num [zeroTime]) ht h.symm).1)
  · have he : t=oneTime := Subtype.ext ht
    subst t
    rw [sample_end] at h
    rcases lt_or_eq_of_le u.property.2 with hu|hu
    · exact Or.inr (Or.inl (half_sample_injective (by norm_num [zeroTime]) hu h).1)
    · have he : u=oneTime := Subtype.ext hu
      subst u
      rw [sample_end] at h
      exact Or.inl (next_injective n (vertex_injective n h))

/-- Uniform avoidance for a closed bad set with compact auxiliary
parameters. This also applies to a whole family of tube points. -/
theorem small_parameter {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (B : Set (ℝ × X)) (hB : IsClosed B) (h0 : ∀ x : X,(0,x)∉B) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, |ρ|<ε → ∀ x : X,(ρ,x)∉B := by
  let V := (Prod.fst '' B)ᶜ
  have hv : IsOpen V := (isClosedMap_fst_of_compactSpace B hB).isOpen_compl
  have hz : (0:ℝ)∈V := by
    rintro ⟨⟨r,x⟩,h,he⟩
    change r=0 at he
    subst r
    exact h0 x h
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp hv 0 hz
  refine ⟨ε,hε,?_⟩
  intro ρ hρ x hb
  have hh : ρ∈Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball,Real.dist_eq] using hρ
  exact (h hh) ⟨(ρ,x),hb,rfl⟩

structure Frames (P : Polygon) where
  edge : Edge P.n → MiterEdge.Data
  core_eq : ∀ i (t : Time), (edge i).forward (t.val,0,0)=segment (P.at i) (P.at (next i)) t
  join : ∀ i, MiterEdge.Data.Join (edge i) (edge (next i))

variable {P : Polygon} (D : Frames P)

def normalStart (i : Edge P.n) : R2 :=
  let E := D.edge i
  (E.a*E.dx-E.dy,E.a*E.dy+E.dx)

def normalEnd (i : Edge P.n) : R2 :=
  let E := D.edge i
  (E.b*E.dx-E.dy,E.b*E.dy+E.dx)

def normalSample (s : Sample P.n) : R2 :=
  (lerp (normalStart D s.1).1 (normalEnd D s.1).1 s.2.val,
   lerp (normalStart D s.1).2 (normalEnd D s.1).2 s.2.val)

theorem normal_seam (i : Edge P.n) :
    normalSample D (i,oneTime)=normalSample D (next i,zeroTime) := by
  have h := D.join i
  apply Prod.ext
  · simpa [normalSample,normalStart,normalEnd,lerp,oneTime,zeroTime] using h.nx_eq
  · simpa [normalSample,normalStart,normalEnd,lerp,oneTime,zeroTime] using h.ny_eq

def field : Domain P.n → R2 :=
  Quot.lift (normalSample D) (by intro a b h; cases h with | join i => exact normal_seam D i)

theorem field_continuous : Continuous (field D) := by
  apply continuous_quot_lift
  have h0 : Continuous (fun s : Sample P.n => normalStart D s.1) :=
    (continuous_of_discreteTopology : Continuous (normalStart D)).comp continuous_fst
  have h1 : Continuous (fun s : Sample P.n => normalEnd D s.1) :=
    (continuous_of_discreteTopology : Continuous (normalEnd D)).comp continuous_fst
  have ht : Continuous (fun s : Sample P.n => s.2.val) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (normalSample D)
  unfold normalSample lerp
  exact (((continuous_const.sub ht).mul h0.fst).add (ht.mul h1.fst)).prodMk
    (((continuous_const.sub ht).mul h0.snd).add (ht.mul h1.snd))

/-- The tube in the original three-space, with the original polygon
parameter and an honest normal disk. -/
def spatial (ρ : ℝ) (z : Disk) (p : Domain P.n) : R3 :=
  let c := polygonMap P p
  let n := field D p
  (c.1+ρ*z.val.re*n.1,c.2.1+ρ*z.val.re*n.2,c.2.2+ρ*z.val.im)

theorem spatial_joint : Continuous (fun x : ℝ × (Disk × Domain P.n) =>
    spatial D x.1 x.2.1 x.2.2) := by
  have hc := (continuous_polygonMap P).comp (continuous_snd.snd :
    Continuous (fun x : ℝ × (Disk × Domain P.n) => x.2.2))
  have hn := (field_continuous D).comp (continuous_snd.snd :
    Continuous (fun x : ℝ × (Disk × Domain P.n) => x.2.2))
  have hz : Continuous (fun x : ℝ × (Disk × Domain P.n) => x.2.1.val) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hu := continuous_fst.mul (Complex.continuous_re.comp hz)
  have hv := continuous_fst.mul (Complex.continuous_im.comp hz)
  exact (hc.fst.add (hu.mul hn.fst)).prodMk
    ((hc.snd.fst.add (hu.mul hn.snd)).prodMk (hc.snd.snd.add hv))

theorem spatial_zero (z : Disk) (p : Domain P.n) :
    spatial D 0 z p=polygonMap P p := by
  simp [spatial]

theorem spatial_core (ρ : ℝ) (p : Domain P.n) :
    spatial D ρ FramingCoordinates.zeroDisk p=polygonMap P p := by
  simp [spatial,FramingCoordinates.zeroDisk,diskOf]

def samplePoint (ρ : ℝ) (z : Disk) (t : Time) : R3 :=
  (t.val,ρ*z.val.re,ρ*z.val.im)

theorem spatial_sample (ρ : ℝ) (z : Disk) (i : Edge P.n) (t : Time) :
    spatial D ρ z (sample i t)=(D.edge i).forward (samplePoint ρ z t) := by
  change ((segment (P.at i) (P.at (next i)) t).1+
      ρ*z.val.re*(normalSample D (i,t)).1,
    (segment (P.at i) (P.at (next i)) t).2.1+
      ρ*z.val.re*(normalSample D (i,t)).2,
    (segment (P.at i) (P.at (next i)) t).2.2+ρ*z.val.im)=_
  rw [← D.core_eq i t]
  apply Prod.ext
  · unfold normalSample normalStart normalEnd lerp samplePoint MiterEdge.Data.forward MiterEdge.Data.xi
    dsimp only
    ring
  · apply Prod.ext
    · unfold normalSample normalStart normalEnd lerp samplePoint MiterEdge.Data.forward MiterEdge.Data.xi
      dsimp only
      ring
    · unfold samplePoint MiterEdge.Data.forward
      dsimp only
      ring

def tube (ρ : ℝ) (x : Torus) : R3 :=
  spatial D ρ x.1 ((domainHomeo P.n).symm x.2)

theorem tube_joint : Continuous (fun x : ℝ × Torus => tube D x.1 x.2) :=
  (spatial_joint D).comp (continuous_fst.prodMk
    (continuous_snd.fst.prodMk ((domainHomeo P.n).symm.continuous.comp continuous_snd.snd)))

theorem tube_continuous (ρ : ℝ) : Continuous (tube D ρ) :=
  (tube_joint D).comp (continuous_const.prodMk continuous_id)

theorem tube_core (ρ : ℝ) (w : Circle) :
    tube D ρ (FramingCoordinates.zeroDisk,w)=polygonMap P ((domainHomeo P.n).symm w) :=
  spatial_core D ρ _

abbrev Samples (P : Polygon) := Sample P.n × Disk

local instance samplesCompact : CompactSpace (Samples P) := by
  infer_instance

def evalSample (ρ : ℝ) (s : Samples P) : R3 :=
  spatial D ρ s.2 (sample s.1.1 s.1.2)

theorem eval_joint : Continuous (fun x : ℝ × Samples P => evalSample D x.1 x.2) := by
  have hs : Continuous (fun s : Sample P.n => sample s.1 s.2) :=
    continuous_quot_mk
  exact (spatial_joint D).comp (continuous_fst.prodMk
    (continuous_snd.snd.prodMk (hs.comp continuous_snd.fst)))

def distant (i j : Edge P.n) : Prop := i≠j ∧ next i≠j ∧ next j≠i

def bad : Set (ℝ × (Samples P × Samples P)) :=
  {x | distant x.2.1.1.1 x.2.2.1.1 ∧ evalSample D x.1 x.2.1=evalSample D x.1 x.2.2}

theorem bad_closed : IsClosed (bad D) := by
  let A : Set (Edge P.n × Edge P.n) := {ij | distant ij.1 ij.2}
  have hA : IsClosed A := isClosed_discrete A
  have hp : Continuous (fun x : ℝ × (Samples P × Samples P) =>
      (x.2.1.1.1,x.2.2.1.1)) :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd.fst)).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_snd.snd))
  have h1 := (eval_joint D).comp (continuous_fst.prodMk
    (continuous_snd.fst : Continuous (fun x : ℝ × (Samples P × Samples P) => x.2.1)))
  have h2 := (eval_joint D).comp (continuous_fst.prodMk
    (continuous_snd.snd : Continuous (fun x : ℝ × (Samples P × Samples P) => x.2.2)))
  exact (hA.preimage hp).inter (isClosed_eq h1 h2)

theorem bad_zero (hi : Function.Injective (polygonMap P)) (x : Samples P × Samples P) :
    (0,x)∉bad D := by
  rintro ⟨hd,he⟩
  change evalSample D 0 x.1=evalSample D 0 x.2 at he
  unfold evalSample at he
  rw [spatial_zero,spatial_zero] at he
  rcases sample_incidence (hi he) with h|h|h
  · exact hd.1 h
  · exact hd.2.1 h
  · exact hd.2.2 h

theorem separate_distant (hi : Function.Injective (polygonMap P)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, |ρ|<ε →
      ∀ a b : Samples P, distant a.1.1 b.1.1 → evalSample D ρ a≠evalSample D ρ b := by
  obtain ⟨ε,hε,he⟩ := small_parameter (bad D) (bad_closed D) (bad_zero D hi)
  exact ⟨ε,hε,fun ρ hρ a b hd hh => he ρ hρ (a,b) ⟨hd,hh⟩⟩

theorem sample_source (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1)
    (z : Disk) (i : Edge P.n) (t : Time) :
    samplePoint ρ z t∈(D.edge i).source := by
  change |ρ*z.val.re|<1
  rw [abs_mul,abs_of_pos hρ]
  have h := (Complex.abs_re_le_norm z.val).trans (diskNorm z)
  have he := mul_le_mul_of_nonneg_left h hρ.le
  linarith

theorem samplePoint_injective (ρ : ℝ) (hρ : 0<ρ)
    (z w : Disk) (t u : Time) (h : samplePoint ρ z t=samplePoint ρ w u) :
    z=w ∧ t=u := by
  have ht : t=u := Subtype.ext (congrArg Prod.fst h)
  have hre : ρ*z.val.re=ρ*w.val.re := congrArg (fun p : R3 => p.2.1) h
  have him : ρ*z.val.im=ρ*w.val.im := congrArg (fun p : R3 => p.2.2) h
  exact ⟨Subtype.ext (Complex.ext (mul_left_cancel₀ hρ.ne' hre)
    (mul_left_cancel₀ hρ.ne' him)),ht⟩

/-- All-real-parameter injectivity for sufficiently small tube radius. -/
theorem tube_injective (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1)
    (hd : ∀ a b : Samples P, distant a.1.1 b.1.1 → evalSample D ρ a≠evalSample D ρ b) :
    Function.Injective (tube D ρ) := by
  rintro ⟨z,w⟩ ⟨z',w'⟩ he
  obtain ⟨i,t,ht,hw⟩ := halfOpen ((domainHomeo P.n).symm w)
  obtain ⟨j,u,hu,hw'⟩ := halfOpen ((domainHomeo P.n).symm w')
  change spatial D ρ z ((domainHomeo P.n).symm w)=spatial D ρ z' ((domainHomeo P.n).symm w') at he
  rw [hw,hw',spatial_sample,spatial_sample] at he
  have hs := sample_source D ρ hρ hρ' z i t
  have hs' := sample_source D ρ hρ hρ' z' j u
  by_cases h : i=j
  · subst j
    have hh := (D.edge i).forward_injectiveOn hs hs' he
    obtain ⟨rfl,rfl⟩ := samplePoint_injective ρ hρ z z' t u hh
    exact Prod.ext rfl ((domainHomeo P.n).symm.injective (hw.trans hw'.symm))
  by_cases h' : next i=j
  · subst j
    exact False.elim ((D.edge i).adjacent_disjoint (D.join i) _ _ hs hs' ht u.property.1 he)
  by_cases h'' : next j=i
  · subst i
    exact False.elim ((D.edge j).adjacent_disjoint (D.join j) _ _ hs' hs hu t.property.1 he.symm)
  exact False.elim (hd ((i,t),z) ((j,u),z') ⟨h,h',h''⟩ (by
    unfold evalSample
    rw [spatial_sample,spatial_sample]
    exact he))

theorem cross_of_disk (ρ : ℝ) (hρ : 0<ρ) (z : Disk) (t : Time) (hz : ‖z.val‖<1) :
    samplePoint ρ z t∈MiterEdge.Data.crossInterior ρ := by
  change (ρ*z.val.re)^2+(ρ*z.val.im)^2<ρ^2
  have he := Complex.sq_norm z.val
  rw [Complex.normSq_apply] at he
  have hh : ‖z.val‖^2<1 := by
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0<1+‖z.val‖ by positivity)]
  have hp := mul_lt_mul_of_pos_left hh (sq_pos_of_pos hρ)
  nlinarith [congrArg (fun x : ℝ => ρ^2*x) he]

theorem disk_of_cross (ρ u v : ℝ) (hρ : 0<ρ) (h : u^2+v^2<ρ^2) :
    ‖(⟨u/ρ,v/ρ⟩:ℂ)‖<1 := by
  have he := Complex.sq_norm (⟨u/ρ,v/ρ⟩:ℂ)
  rw [Complex.normSq_apply] at he
  simp only [pow_two] at he
  have he' : ‖(⟨u/ρ,v/ρ⟩:ℂ)‖^2=(u/ρ)^2+(v/ρ)^2 := by
    simpa only [pow_two] using he
  have hh : (u/ρ)^2+(v/ρ)^2<1 := by
    rw [div_pow,div_pow,← add_div]
    exact (div_lt_one (sq_pos_of_pos hρ)).mpr h
  by_contra hn
  push_neg at hn
  have hp := mul_nonneg (sub_nonneg.mpr hn)
    (show 0≤‖(⟨u/ρ,v/ρ⟩:ℂ)‖+1 by positivity)
  nlinarith

theorem tube_interior_blocks (ρ : ℝ) (hρ : 0<ρ) :
    tube D ρ '' tubeInterior = ⋃ i : Edge P.n,(D.edge i).block ρ := by
  ext p
  constructor
  · rintro ⟨⟨z,w⟩,hz,rfl⟩
    obtain ⟨i,t,_,hw⟩ := halfOpen ((domainHomeo P.n).symm w)
    apply mem_iUnion.mpr
    refine ⟨i,samplePoint ρ z t,⟨t.property.1,t.property.2,cross_of_disk ρ hρ z t hz⟩,?_⟩
    change (D.edge i).forward (samplePoint ρ z t)=spatial D ρ z ((domainHomeo P.n).symm w)
    rw [hw,spatial_sample]
  · intro hp
    obtain ⟨i,⟨q,hq,rfl⟩⟩ := mem_iUnion.mp hp
    let t : Time := ⟨q.1,hq.1,hq.2.1⟩
    have hz := disk_of_cross ρ q.2.1 q.2.2 hρ hq.2.2
    let z := diskOf (⟨q.2.1/ρ,q.2.2/ρ⟩:ℂ) hz.le
    refine ⟨(z,domainHomeo P.n (sample i t)),hz,?_⟩
    change spatial D ρ z ((domainHomeo P.n).symm (domainHomeo P.n (sample i t)))=_
    rw [Homeomorph.symm_apply_apply,spatial_sample]
    congr 1
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change ρ*(q.2.1/ρ)=q.2.1
        field_simp [hρ.ne']
      · change ρ*(q.2.2/ρ)=q.2.2
        field_simp [hρ.ne']

theorem tube_interior_open (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1) :
    IsOpen (tube D ρ '' tubeInterior) := by
  rw [tube_interior_blocks D ρ hρ]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨i,⟨q,hq,rfl⟩⟩ := mem_iUnion.mp hp
  have hmem : (D.edge i).block ρ ⊆ ⋃ j : Edge P.n,(D.edge j).block ρ :=
    subset_iUnion (fun j : Edge P.n => (D.edge j).block ρ) i
  rcases lt_or_eq_of_le hq.1 with h0|h0
  · rcases lt_or_eq_of_le hq.2.1 with h1|h1
    · obtain ⟨U,hU,hp,hsub⟩ := (D.edge i).edge_open_patch ρ hρ hρ' q hq.2.2 h0 h1
      exact mem_nhds_iff.mpr ⟨U,hsub.trans hmem,hU,hp⟩
    · obtain ⟨U,hU,hp,hsub⟩ := (D.edge i).vertex_open_patch (D.join i) ρ hρ hρ'
        q.2.1 q.2.2 hq.2.2
      have he : q=(1,q.2.1,q.2.2) := Prod.ext h1 rfl
      rw [← he] at hp
      exact mem_nhds_iff.mpr ⟨U,hsub.trans (union_subset hmem (subset_iUnion (fun j : Edge P.n => (D.edge j).block ρ) (next i))),hU,hp⟩
  · have hj : MiterEdge.Data.Join (D.edge (prev i)) (D.edge i) := by
      simpa only [next_prev] using D.join (prev i)
    obtain ⟨U,hU,hp,hsub⟩ := (D.edge (prev i)).vertex_open_patch hj ρ hρ hρ'
      q.2.1 q.2.2 hq.2.2
    rw [(D.edge (prev i)).join_face hj] at hp
    have he : q=(0,q.2.1,q.2.2) := Prod.ext h0.symm rfl
    rw [← he] at hp
    exact mem_nhds_iff.mpr ⟨U,hsub.trans (union_subset (subset_iUnion (fun j : Edge P.n => (D.edge j).block ρ) (prev i)) hmem),hU,hp⟩

/-- A genuine embedded product tube for every polygon with the checked
miter frames. Its normal framing is a reference framing, not yet the
intrinsic preferred longitude. -/
theorem framed_tube_exists (hi : Function.Injective (polygonMap P)) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ r : ℝ, 0<r → r≤ρ →
      Function.Injective (tube D r) ∧ IsOpen (tube D r '' tubeInterior) := by
  obtain ⟨ε,hε,h⟩ := separate_distant D hi
  let ρ := min (ε/2) (1/2)
  have hp : 0<ρ := lt_min (by positivity) (by norm_num)
  have hε' : ρ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hρ' : ρ<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ρ,hp,hρ',?_⟩
  intro r hr hr'
  exact ⟨tube_injective D r hr (hr'.trans_lt hρ')
    (h r (by rw [abs_of_pos hr]; exact hr'.trans_lt hε')),
    tube_interior_open D r hr (hr'.trans hρ'.le)⟩

#print axioms next_prev
#print axioms sample_incidence
#print axioms small_parameter
#print axioms field_continuous
#print axioms spatial_sample
#print axioms tube_joint
#print axioms tube_core
#print axioms separate_distant
#print axioms tube_injective
#print axioms tube_interior_blocks
#print axioms tube_interior_open
#print axioms framed_tube_exists
end KnotGeometry.MiterTube
