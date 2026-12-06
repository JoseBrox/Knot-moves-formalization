import KnotGeometry.BlueRadialBand
import KnotGeometry.BlueEnlargedUpper
import KnotGeometry.BlueFilledCollar

/-! Choose the actual preferred A system at a common small radius
for the radialized detour band. All nonmarked upper edges are avoided
even at the doubled tube radius; the red tube and the blue closed
tube are avoided. This is a geometric existence statement for the
actual source link, not an assumption that a new band is admissible. -/
noncomputable section
namespace KnotGeometry.BlueRadialAdmissible
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open IntrinsicFraming BlueReferenceSystem BluePreferredSystem
open BlueRoundCoordinates SphericalRedTube Figure2Realizations
open BlueActualDetour BlueEnlargedUpper
open MiterTube (spatial spatial_zero small_parameter)
open BlueRadialBand (band band_joint qAt q_bounds q_injective q_zero flat_y flat_value
  flat_box source_sides zero_intersection blue_avoid)
open BlueBandAvoidance (sampleEval sampleEval_continuous separation sample_interior_unique
  upperTime_inside lowerTime_inside lowerEdge)
open StereographicExterior
open StraightenedRegions
open scoped Topology
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

abbrev Rect := BlueActualDetour.Rect
abbrev Upper := BlueReferenceSystem.P 0
abbrev Lower := BlueReferenceSystem.P 1
abbrev Red := BlueReferenceSystem.P 2

def doubleEval {P : Polygon} (D : MiterTube.Frames P) (j : Edge P.n)
    (x : ℝ × (Disk × Time)) : R3 :=
  sampleEval D j (2*x.1,x.2)

theorem doubleEval_continuous {P : Polygon} (D : MiterTube.Frames P) (j : Edge P.n) :
    Continuous (doubleEval D j) :=
  (sampleEval_continuous D j).comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

theorem upper_bound (j : Edge Upper.n) (hj : j≠BlueParallelBand.edge) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p z t,
      band ρ p≠spatial (frames 0) (2*ρ) z (sample j t) := by
  have hz (p : Rect) (q : Disk × Time) :
      band 0 p≠doubleEval (frames 0) j (0,q) := by
    intro h
    change band 0 p=spatial (frames 0) (2*0) q.1 (sample j q.2) at h
    rw [mul_zero,spatial_zero] at h
    have hh := (BlueBandAvoidance.zero_upper p _ (zero_intersection p 0 _ h)).2
    exact hj (sample_interior_unique (upperTime_inside p.2) hh).1
  obtain ⟨e,he,h⟩ := separation (fun x : ℝ × Rect => band x.1 x.2)
    (doubleEval (frames 0) j) band_joint (doubleEval_continuous _ _) hz
  exact ⟨e,he,fun ρ hρ hr p z t => h ρ hρ hr p (z,t)⟩

theorem upper_small_bound (j : Edge Upper.n) (hj : j≠BlueParallelBand.edge) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p z t,
      band ρ p≠spatial (frames 0) ρ z (sample j t) := by
  have hz (p : Rect) (q : Disk × Time) :
      band 0 p≠sampleEval (frames 0) j (0,q) := by
    intro h
    change band 0 p=spatial (frames 0) 0 q.1 (sample j q.2) at h
    rw [spatial_zero] at h
    have hh := (BlueBandAvoidance.zero_upper p _ (zero_intersection p 0 _ h)).2
    exact hj (sample_interior_unique (upperTime_inside p.2) hh).1
  obtain ⟨e,he,h⟩ := separation (fun x : ℝ × Rect => band x.1 x.2)
    (sampleEval (frames 0) j) band_joint (sampleEval_continuous _ _) hz
  exact ⟨e,he,fun ρ hρ hr p z t => h ρ hρ hr p (z,t)⟩

theorem red_bound :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p t,
      band ρ p≠MiterTube.tube (frames 2) ρ t := by
  apply separation (fun x : ℝ × Rect => band x.1 x.2)
    (fun x : ℝ × Torus => MiterTube.tube (frames 2) x.1 x.2)
    band_joint (MiterTube.tube_joint _)
  intro p t h
  change band 0 p=spatial (frames 2) 0 t.1 ((domainHomeo Red.n).symm t.2) at h
  rw [spatial_zero] at h
  exact BlueBandAvoidance.zero_red p _ (zero_intersection p 2 _ h)

theorem all_bounds :
    ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
      (∀ j : Edge Upper.n,j≠BlueParallelBand.edge → ∀ p z t,
        band ρ p≠spatial (frames 0) ρ z (sample j t)) ∧
      (∀ j : Edge Upper.n,j≠BlueParallelBand.edge → ∀ p z t,
        band ρ p≠spatial (frames 0) (2*ρ) z (sample j t)) ∧
      (∀ p t,band ρ p≠MiterTube.tube (frames 2) ρ t) := by
  classical
  have hu (j : Edge Upper.n) : ∃ ε : ℝ,0<ε ∧
    ∀ ρ : ℝ,0<ρ → ρ≤ε → j≠BlueParallelBand.edge → ∀ p z t,
      band ρ p≠spatial (frames 0) ρ z (sample j t) := by
    by_cases hj : j=BlueParallelBand.edge
    · exact ⟨1,by norm_num,fun _ _ _ h => (h hj).elim⟩
    · obtain ⟨e,he,h⟩ := upper_small_bound j hj
      exact ⟨e,he,fun ρ hρ hr _ => h ρ hρ hr⟩
  have hv (j : Edge Upper.n) : ∃ ε : ℝ,0<ε ∧
    ∀ ρ : ℝ,0<ρ → ρ≤ε → j≠BlueParallelBand.edge → ∀ p z t,
      band ρ p≠spatial (frames 0) (2*ρ) z (sample j t) := by
    by_cases hj : j=BlueParallelBand.edge
    · exact ⟨1,by norm_num,fun _ _ _ h => (h hj).elim⟩
    · obtain ⟨e,he,h⟩ := upper_bound j hj
      exact ⟨e,he,fun ρ hρ hr _ => h ρ hρ hr⟩
  choose e he heu using hu
  choose f hf hfl using hv
  obtain ⟨a,ha,haa⟩ := LinkReferenceTubes.finite_radius e he
  obtain ⟨b,hb,hbb⟩ := LinkReferenceTubes.finite_radius f hf
  obtain ⟨c,hc,hcc⟩ := red_bound
  let d := min (1/4) (min a (min b c))
  have hd : 0<d := lt_min (by norm_num) (lt_min ha (lt_min hb hc))
  refine ⟨d,hd,min_le_left _ _,?_⟩
  intro ρ hp hr
  have hda : ρ≤a := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdb : ρ≤b := hr.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hdc : ρ≤c := hr.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  exact ⟨fun j hj => heu j ρ hp (hda.trans (haa j)) hj,
    fun j hj => hfl j ρ hp (hdb.trans (hbb j)) hj,hcc ρ hp hdc⟩

theorem cap_choice :
    ∃ R : Radii,
      (∀ i w,‖(blueSphere (LinkReferenceTubes.core idx i w)).val.1‖<R.r) ∧
      (∀ p : Rect,‖(blueSphere (BlueParallelBand.band 0 p)).val.1‖<R.r) ∧
      (∀ p : Rect,‖(blueSphere (band 0 p)).val.1‖<R.r) := by
  let K := blueRetained ∪
    (range (fun p : Rect => blueSphere (BlueParallelBand.band 0 p)) ∪
     range (fun p : Rect => blueSphere (band 0 p)))
  have hb₁ : Continuous (fun p : Rect => BlueParallelBand.band 0 p) := by
    have h : (fun p : Rect => BlueParallelBand.band 0 p) = BlueSourceBand.band 0 :=
      funext BlueParallelBand.band_zero
    rw [h]
    exact BlueSourceBand.band_continuous 0
  have hb₂ : Continuous (fun p : Rect => band 0 p) :=
    BlueActualDetour.slice_continuous _ band_joint (0:ℝ)
  have hOld : Continuous (fun p : Rect => blueSphere (BlueParallelBand.band 0 p)) :=
    blueSphere_continuous.comp hb₁
  have hNew : Continuous (fun p : Rect => blueSphere (band 0 p)) :=
    blueSphere_continuous.comp hb₂
  have hk : IsCompact K := blue_retained_compact.union
    ((isCompact_range hOld).union (isCompact_range hNew))
  have hn : ∀ p ∈ K,p.val.2≠0 := by
    intro p hp
    rcases hp with hp|⟨q,rfl⟩|⟨q,rfl⟩
    · exact blue_retained_avoids p hp
    · exact BlueBandAvoidance.zero_band_avoids_blue q
    · exact blue_avoid 0 q
  obtain ⟨r,hr,hr',hh⟩ := compact_in_cap K hk hn
  let s := (r+1)/2
  have hs : 0<s := by dsimp [s]; linarith
  have hs' : s<1 := by dsimp [s]; linarith
  refine ⟨radii s hs hs',?_,?_,?_⟩
  · intro i w
    have he := hh _ (Or.inl (BlueReferenceSystem.core_retained i w))
    change ‖(blueSphere (LinkReferenceTubes.core idx i w)).val.1‖<s
    dsimp [s]
    linarith
  · intro p
    have he := hh _ (Or.inr (Or.inl ⟨p,rfl⟩))
    change ‖(blueSphere (BlueParallelBand.band 0 p)).val.1‖<s
    dsimp [s]
    linarith
  · intro p
    have he := hh _ (Or.inr (Or.inr ⟨p,rfl⟩))
    change ‖(blueSphere (band 0 p)).val.1‖<s
    dsimp [s]
    linarith

theorem radial_cap_bound (R : Radii) (hR : ∀ p : Rect,‖(blueSphere (band 0 p)).val.1‖<R.r) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p : Rect,
      ‖(blueSphere (band ρ p)).val.1‖<R.r := by
  let F : ℝ × Rect → ℝ := fun x => ‖(blueSphere (band x.1 x.2)).val.1‖
  have hf : Continuous F := ((continuous_fst.comp (continuous_subtype_val.comp
    (blueSphere_continuous.comp band_joint))).norm)
  let B : Set (ℝ × Rect) := {x | R.r≤F x}
  have hB : IsClosed B := isClosed_le continuous_const hf
  obtain ⟨e,he,h⟩ := small_parameter B hB (fun p => not_le_of_gt (hR p))
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr p
  have ha : |ρ|<e := by rw [abs_of_pos hp]; linarith
  exact lt_of_not_ge (h ρ ha p)

theorem enlarged_at (R : Radii)
    (hR : ∀ i w,‖(blueSphere (LinkReferenceTubes.core idx i w)).val.1‖<R.r)
    (hBand : ∀ p : BlueActualDetour.Rect,‖(blueSphere (BlueParallelBand.band 0 p)).val.1‖<R.r)
    (δ : ℝ) (hδ : 0<δ) : ∃ A : Enlarged,A.D.R=R ∧ A.D.ρ≤δ := by
  classical
  obtain ⟨d,hd,hd',havoid⟩ := BlueBandAvoidance.all_edge_bounds
  obtain ⟨b,hb,hbnd⟩ := BlueBandAvoidance.band_cap_bound R hBand
  obtain ⟨e,he,hs⟩ := LinkReferenceTubes.system_radius idx idx_injective
    panelA_realized.good goodFrames
  let O : Set R3 := {p | ‖(blueSphere p).val.1‖<R.r}
  have ho : IsOpen O := isOpen_lt ((continuous_fst.comp
    (continuous_subtype_val.comp blueSphere_continuous)).norm) continuous_const
  choose f hf hfit using LinkReferenceTubes.open_bound idx goodFrames O ho hR
  obtain ⟨a,ha,haa⟩ := LinkReferenceTubes.finite_radius f hf
  let q := min δ (min d (min b (min e a)))
  have hqpos : 0<q := lt_min hδ (lt_min hd (lt_min hb (lt_min he ha)))
  let ρ := q/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hqρ : ρ≤q := by dsimp [ρ]; linarith
  have h2 : 2*ρ=q := by dsimp [ρ]; ring
  have hqd : q≤d := (min_le_right _ _).trans (min_le_left _ _)
  have hqb : q≤b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqe : q≤e := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hqa : q≤a := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρd := hqρ.trans hqd
  have hρb := hqρ.trans hqb
  have hρe := hqρ.trans hqe
  have hρa := hqρ.trans hqa
  obtain ⟨hindividual,hpair⟩ := hs ρ hρ hρe
  let Q : FramedTubes R3 (Fin 3) :=
    {tube := fun i => LinkReferenceTubes.eval idx goodFrames i ρ
     continuous_tube := fun i => MiterTube.tube_continuous _ _
     injective_tube := fun i => (hindividual i).1
     component_of_eq := fun {i j t u} h => hpair i j t u h
     interior_open := fun i => (hindividual i).2}
  have hq : ∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t := fun _ _ => rfl
  have hQ : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r :=
    fun i t => hfit i ρ hρ (hρa.trans (haa i)) t
  obtain ⟨n,hn⟩ := coefficients_at R ρ Q hρ hq hQ
  obtain ⟨hu,hl,hr⟩ := havoid ρ hρ hρd
  let D : Data := ⟨R,ρ,Q,hρ,hρd.trans hd',hq,hQ,hbnd ρ hρ hρb,hu,hl,hr,n,hn⟩
  have h2pos : 0<2*ρ := by positivity
  obtain ⟨hiBig,hpairBig⟩ := hs (2*ρ) h2pos (by rw [h2]; exact hqe)
  let Qbig : FramedTubes R3 (Fin 3) :=
    {tube := fun i => LinkReferenceTubes.eval idx goodFrames i (2*ρ)
     continuous_tube := fun i => MiterTube.tube_continuous _ _
     injective_tube := fun i => (hiBig i).1
     component_of_eq := fun {i j t u} h => hpairBig i j t u h
     interior_open := fun i => (hiBig i).2}
  have hbig : ∀ i t,‖(blueSphere (Qbig.tube i t)).val.1‖<R.r :=
    fun i t => hfit i (2*ρ) h2pos ((show 2*ρ≤a by rw [h2]; exact hqa).trans (haa i)) t
  exact ⟨⟨D,Qbig,fun _ _ => rfl,hbig⟩,rfl,hqρ.trans (min_le_left _ _)⟩


structure Admissible where
  A : Enlarged
  small : A.D.ρ≤1/4
  radialCap : ∀ p : Rect,‖(blueSphere (band A.D.ρ p)).val.1‖<A.D.R.r
  avoidUpper : ∀ j : Edge Upper.n,j≠BlueParallelBand.edge → ∀ p z t,
      band A.D.ρ p≠spatial (frames 0) A.D.ρ z (sample j t)
  avoidBig : ∀ j : Edge Upper.n,j≠BlueParallelBand.edge → ∀ p z t,
      band A.D.ρ p≠spatial (frames 0) (2*A.D.ρ) z (sample j t)
  avoidRed : ∀ p t,band A.D.ρ p≠MiterTube.tube (frames 2) A.D.ρ t

theorem admissible_exists : Nonempty Admissible := by
  obtain ⟨R,hR,hOld,hNew⟩ := cap_choice
  obtain ⟨e,he,he',h⟩ := all_bounds
  obtain ⟨b,hb,hbnd⟩ := radial_cap_bound R hNew
  let δ := min e b
  obtain ⟨A,hA,hsmall⟩ := enlarged_at R hR hOld δ (lt_min he hb)
  have heA : A.D.ρ≤e := hsmall.trans (min_le_left _ _)
  have hbA : A.D.ρ≤b := hsmall.trans (min_le_right _ _)
  obtain ⟨hu,hv,hr⟩ := h A.D.ρ A.D.positive heA
  refine ⟨⟨A,heA.trans he',?_,hu,hv,hr⟩⟩
  intro p
  rw [hA]
  exact hbnd A.D.ρ A.D.positive hbA p

abbrev Admissible.D (E : Admissible) := E.A.D

variable (E : Admissible)

def physicalBand (p : Rect) : Sphere3 := blueSphere (band E.D.ρ p)

theorem band_upper (v : Time) :
    physicalBand E (zeroTime,v)=(upper E.D).tube () (asDisk (-1),longitude E.D v) := by
  unfold physicalBand
  rw [BlueRadialBand.upper_side]
  exact BlueActualDetour.band_upper E.D v

theorem upper_edge (r : ℝ) (hr : 0<r) (hr' : r≤1)
    (p : Rect) (z : Disk) (t : Time)
    (h : band E.D.ρ p=spatial (frames 0) r z (sample BlueParallelBand.edge t)) :
    qAt E.D.ρ p.1≤r := by
  change band E.D.ρ p=spatial BlueParallelBand.frames r z (sample BlueParallelBand.edge t) at h
  rw [BlueParallelBand.section_coords] at h
  have hz : -1≤z.val.re := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans (diskNorm z))).1
  have hY : 200-r≤200+r*z.val.re := by
    nlinarith [mul_nonneg hr.le (show 0≤z.val.re+1 by linarith)]
  have he := congrArg (fun x : R3 => (chartA x).2.1) h
  change (chartA (band E.D.ρ p)).2.1=
    (chartA (20+20*t.val,200+r*z.val.re,-1+2*t.val+r*z.val.im)).2.1 at he
  rw [flat_value,flat_y,BlueParallelBand.chart_y _ (by dsimp only; linarith)] at he
  change 200-qAt E.D.ρ p.1=200+r*z.val.re at he
  linarith

theorem upper_exact (p : Rect) (t : Torus)
    (h : physicalBand E p=(upper E.D).tube () t) :
    p.1=zeroTime ∧ t=(asDisk (-1),longitude E.D p.2) := by
  let t' := adjust (E.D.n (.inr 0)) t
  have he : band E.D.ρ p=MiterTube.tube (frames 0) E.D.ρ t' := by
    apply blueSphere_injective
    change physicalBand E p=blueSphere (MiterTube.tube (frames 0) E.D.ρ t')
    rw [h]
    change blueSphere (E.D.Q.tube 0 t')=_
    rw [E.D.reference]
  obtain ⟨j,u,_,hu⟩ := halfOpen ((domainHomeo Upper.n).symm t'.2)
  have hh : band E.D.ρ p=spatial (frames 0) E.D.ρ t'.1 (sample j u) := by
    rw [he]
    unfold MiterTube.tube
    rw [hu]
  have hj : j=BlueParallelBand.edge := by
    by_cases hj : j=BlueParallelBand.edge
    · exact hj
    · exact (E.avoidUpper j hj p t'.1 u hh).elim
  subst j
  have hq := upper_edge E E.D.ρ E.D.positive E.D.small p t'.1 u hh
  have h0 := q_bounds E.D.ρ p.1
  rw [BlueParallelBand.rad_eq _ ⟨E.D.positive.le,E.D.small⟩] at h0
  have hp : p.1=zeroTime := q_injective E.D.ρ (by
    rw [q_zero,BlueParallelBand.rad_eq _ ⟨E.D.positive.le,E.D.small⟩]
    linarith)
  refine ⟨hp,(upper E.D).injective_tube () ?_⟩
  rw [← h,← band_upper]
  exact congrArg (physicalBand E) (Prod.ext hp rfl)

theorem big_intersection (p : Rect) (t : Torus)
    (h : physicalBand E p=(bigUpper E.A).tube () t) :
    qAt E.D.ρ p.1≤2*E.D.ρ := by
  let t' := adjust (E.D.n (.inr 0)) t
  have he : band E.D.ρ p=MiterTube.tube (frames 0) (2*E.D.ρ) t' := by
    apply blueSphere_injective
    change physicalBand E p=blueSphere (MiterTube.tube (frames 0) (2*E.D.ρ) t')
    rw [h]
    change blueSphere (E.A.big.tube 0 t')=_
    rw [E.A.reference_big]
  obtain ⟨j,u,_,hu⟩ := halfOpen ((domainHomeo Upper.n).symm t'.2)
  have hh : band E.D.ρ p=spatial (frames 0) (2*E.D.ρ) t'.1 (sample j u) := by
    rw [he]
    unfold MiterTube.tube
    rw [hu]
  have hj : j=BlueParallelBand.edge := by
    by_cases hj : j=BlueParallelBand.edge
    · exact hj
    · exact (E.avoidBig j hj p t'.1 u hh).elim
  subst j
  exact upper_edge E _ (by linarith [E.D.positive]) (by linarith [E.small]) p t'.1 u hh

theorem band_avoids_blue (p : Rect) (t : Torus) :
    physicalBand E p≠(actual E.D).tube (.inl ()) t := by
  intro h
  have hh : (actual E.D).tube (.inl ()) t=(productTube E.D.R).tube ()
      (adjust (E.D.n (.inl ())) t) := rfl
  have he := blue_closed_first_ge E.D.R (adjust (E.D.n (.inl ())) t)
  rw [← hh,← h] at he
  exact (not_le_of_gt (E.radialCap p)) he

theorem band_avoids_red (p : Rect) (t : Torus) :
    physicalBand E p≠(actual E.D).tube (.inr 2) t := by
  intro h
  have he := blueSphere_injective h
  change band E.D.ρ p=E.D.Q.tube 2 (adjust (E.D.n (.inr 2)) t) at he
  rw [E.D.reference] at he
  exact E.avoidRed p _ he

theorem lower_core_exact (p : Rect) (q : Domain Lower.n)
    (h : band E.D.ρ p=polygonMap Lower q) :
    p.1=oneTime ∧ q=sample lowerEdge (BlueSourceBand.lowerTime p.2) := by
  have hm : band E.D.ρ p∈other panelA 2 :=
    ⟨⟨BlueReferenceSystem.idx 1,q⟩,BlueReferenceSystem.idx_not_blue 1,h.symm⟩
  have hs := source_sides E.D.ρ p hm
  have hp : p.1=oneTime := by
    rcases hs with hp|⟨_,hr⟩
    · exact hp
    · rw [BlueParallelBand.rad_eq _ ⟨E.D.positive.le,E.D.small⟩] at hr
      exact (E.D.positive.ne' hr).elim
  have hp' : p=(oneTime,p.2) := Prod.ext hp rfl
  have hh : BlueParallelBand.band E.D.ρ p=polygonMap Lower q := calc
    _ = BlueParallelBand.band E.D.ρ (oneTime,p.2) := congrArg (BlueParallelBand.band E.D.ρ) hp'
    _ = band E.D.ρ (oneTime,p.2) := (BlueRadialBand.lower_side E.D.ρ p.2).symm
    _ = band E.D.ρ p := congrArg (band E.D.ρ) hp'.symm
    _ = _ := h
  exact BlueBandAvoidance.lower_core_exact E.D.ρ ⟨E.D.positive,E.D.small⟩ p q hh

def detourBand : DetourDisk.Band (upper E.D) (longitude E.D) (-1) where
  map := physicalBand E
  continuous_map := blueSphere_continuous.comp
    (BlueActualDetour.slice_continuous _ band_joint E.D.ρ)
  injective_map := fun _ _ h => BlueRadialBand.band_injective _ E.D.positive
    (blueSphere_injective h)
  tube_exact := upper_exact E
  upper := band_upper E

def detour : DetourDisk.Surface (longitude E.D) → Filled (upper E.D) :=
  DetourDisk.actualSurface (upper E.D) (longitude E.D) (-1) (detourBand E)

theorem detour_closedEmbedding : Topology.IsClosedEmbedding (detour E) := by
  exact ClosedSeam.detour_closedEmbedding (upper E.D) (longitude E.D) (-1) (detourBand E)

#print axioms upper_bound
#print axioms upper_small_bound
#print axioms all_bounds
#print axioms cap_choice
#print axioms radial_cap_bound
#print axioms enlarged_at
#print axioms admissible_exists
#print axioms upper_exact
#print axioms big_intersection
#print axioms band_avoids_blue
#print axioms band_avoids_red
#print axioms lower_core_exact
#print axioms detour_closedEmbedding
end KnotGeometry.BlueRadialAdmissible
