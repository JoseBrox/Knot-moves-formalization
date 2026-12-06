import KnotGeometry.BlueParallelBand

/-! Small-radius separation for the physical upper-parallel band of A.
The entire closed upper tube can meet the band only on its attaching
edge. The red and blue closed tubes are avoided, and the band meets
the lower core exactly along the lower attaching interval. The lower
tube is intentionally not excluded along the attaching interval; the
disk for the subsequent slide is attached to that component there. -/
noncomputable section
namespace KnotGeometry.BlueBandAvoidance
open Set PolygonCycle PolygonRealization GraphDisks
open Figure2Realizations PanelDisks SourcePassages StraightenedRegions
open FramedTubes FramingCoordinates BlueRoundCoordinates SphericalRedTube
open StereographicExterior
open MiterTube (spatial spatial_joint spatial_zero half_sample_injective small_parameter)
open BlueParallelBand (band band_zero flatBand topTime normal edge section_coords chart_y
  rad rad_eq upper_tube actual_intersection lower_side)
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev Rect := BlueSourceBand.BandParameter
abbrev P := BlueParallelBand.P
abbrev Lower := BlueReferenceSystem.P 1
abbrev Red := BlueReferenceSystem.P 2

def lowerEdge : Edge Lower.n := ⟨69,by decide +kernel⟩

/-- Two continuous compact families may have different parameter types. -/
theorem separation {A B Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Y] [T2Space Y]
    (F : ℝ × A → Y) (G : ℝ × B → Y) (hF : Continuous F) (hG : Continuous G)
    (h0 : ∀ p q,F (0,p)≠G (0,q)) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p q,F (ρ,p)≠G (ρ,q) := by
  let S : Set (ℝ × (A × B)) := {p | F (p.1,p.2.1)=G (p.1,p.2.2)}
  have hS : IsClosed S := isClosed_eq
    (hF.comp (continuous_fst.prodMk continuous_snd.fst))
    (hG.comp (continuous_fst.prodMk continuous_snd.snd))
  have hz (p : A × B) : (0,p)∉S := h0 p.1 p.2
  obtain ⟨e,he,h⟩ := small_parameter S hS hz
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr p q hh
  have ha : |ρ|<e := by rw [abs_of_pos hp]; linarith
  exact h ρ ha (p,q) hh

theorem upperTime_inside (v : Time) :
    0<(BlueSourceBand.upperTime v).val ∧ (BlueSourceBand.upperTime v).val<1 := by
  have h := BlueSourceBand.height_bounds v
  change 0<paramA0 (BlueSourceBand.height v) ∧ paramA0 (BlueSourceBand.height v)<1
  unfold paramA0
  constructor <;> linarith [h.1,h.2]

theorem lowerTime_inside (v : Time) :
    0<(BlueSourceBand.lowerTime v).val ∧ (BlueSourceBand.lowerTime v).val<1 := by
  have h := BlueSourceBand.height_bounds v
  change 0<paramA1 (BlueSourceBand.height v) ∧ paramA1 (BlueSourceBand.height v)<1
  unfold paramA1
  constructor <;> linarith [h.1,h.2]

theorem sample_interior_unique {n : ℕ} {i j : Edge n} {t v : Time}
    (hv : 0<v.val ∧ v.val<1) (h : sample j t=sample i v) : j=i ∧ t=v := by
  rcases lt_or_eq_of_le t.property.2 with ht|ht
  · exact half_sample_injective ht hv.2 h
  · have he : t=oneTime := Subtype.ext ht
    subst t
    rw [sample_end] at h
    have hh := half_sample_injective (by norm_num [zeroTime]) hv.2 h
    have hzero := congrArg Subtype.val hh.2
    change (0:ℝ)=v.val at hzero
    exact (ne_of_gt hv.1 hzero.symm).elim

theorem band_zero_sides (p : Rect) (i : Fin 3)
    (q : Domain (BlueReferenceSystem.P i).n)
    (h : band 0 p=linkMap panelA ⟨BlueReferenceSystem.idx i,q⟩) :
    p.1=zeroTime ∨ p.1=oneTime := by
  have hm : BlueSourceBand.band 0 p∈other panelA 2 := by
    refine ⟨⟨BlueReferenceSystem.idx i,q⟩,BlueReferenceSystem.idx_not_blue i,?_⟩
    rw [band_zero] at h
    exact h.symm
  rcases (BlueSourceBand.band_intersection 0 (by norm_num) p).mp hm with h1|h0
  · exact Or.inr (Subtype.ext h1)
  · exact Or.inl (Subtype.ext h0.1)

theorem zero_upper (p : Rect) (q : Domain P.n)
    (h : band 0 p=polygonMap P q) :
    p.1=zeroTime ∧ q=sample edge (BlueSourceBand.upperTime p.2) := by
  have he : band 0 p=linkMap panelA ⟨BlueReferenceSystem.idx 0,q⟩ := h
  rcases band_zero_sides p 0 q he with hp|hp
  · have ep : p=(zeroTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 0,q⟩=
        linkMap panelA (sampleLink panelA edgeA0 (BlueSourceBand.upperTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_upper]
    have hq := linkMap_injective panelA panelA_realized.good hh
    change (⟨BlueReferenceSystem.idx 0,q⟩ : Parameter panelA)=
      ⟨BlueReferenceSystem.idx 0,sample edge (BlueSourceBand.upperTime p.2)⟩ at hq
    exact ⟨hp,eq_of_heq (Sigma.mk.inj_iff.mp hq).2⟩
  · have ep : p=(oneTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 0,q⟩=
        linkMap panelA (sampleLink panelA edgeA1 (BlueSourceBand.lowerTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_lower]
    have hq := congrArg (fun x : Parameter panelA => x.1.val)
      (linkMap_injective panelA panelA_realized.good hh)
    change (0:ℕ)=1 at hq
    omega

theorem zero_lower (p : Rect) (q : Domain Lower.n)
    (h : band 0 p=polygonMap Lower q) :
    p.1=oneTime ∧ q=sample lowerEdge (BlueSourceBand.lowerTime p.2) := by
  have he : band 0 p=linkMap panelA ⟨BlueReferenceSystem.idx 1,q⟩ := h
  rcases band_zero_sides p 1 q he with hp|hp
  · have ep : p=(zeroTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 1,q⟩=
        linkMap panelA (sampleLink panelA edgeA0 (BlueSourceBand.upperTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_upper]
    have hq := congrArg (fun x : Parameter panelA => x.1.val)
      (linkMap_injective panelA panelA_realized.good hh)
    change (1:ℕ)=0 at hq
    omega
  · have ep : p=(oneTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 1,q⟩=
        linkMap panelA (sampleLink panelA edgeA1 (BlueSourceBand.lowerTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_lower]
    have hq := linkMap_injective panelA panelA_realized.good hh
    change (⟨BlueReferenceSystem.idx 1,q⟩ : Parameter panelA)=
      ⟨BlueReferenceSystem.idx 1,sample lowerEdge (BlueSourceBand.lowerTime p.2)⟩ at hq
    exact ⟨hp,eq_of_heq (Sigma.mk.inj_iff.mp hq).2⟩

theorem zero_red (p : Rect) (q : Domain Red.n) :
    band 0 p≠polygonMap Red q := by
  intro h
  have he : band 0 p=linkMap panelA ⟨BlueReferenceSystem.idx 2,q⟩ := h
  rcases band_zero_sides p 2 q he with hp|hp
  · have ep : p=(zeroTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 2,q⟩=
        linkMap panelA (sampleLink panelA edgeA0 (BlueSourceBand.upperTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_upper]
    have hq := congrArg (fun x : Parameter panelA => x.1.val)
      (linkMap_injective panelA panelA_realized.good hh)
    change (3:ℕ)=0 at hq
    omega
  · have ep : p=(oneTime,p.2) := Prod.ext hp rfl
    have hh : linkMap panelA ⟨BlueReferenceSystem.idx 2,q⟩=
        linkMap panelA (sampleLink panelA edgeA1 (BlueSourceBand.lowerTime p.2)) := by
      rw [← he,band_zero,ep,BlueSourceBand.band_lower]
    have hq := congrArg (fun x : Parameter panelA => x.1.val)
      (linkMap_injective panelA panelA_realized.good hh)
    change (3:ℕ)=1 at hq
    omega

def sampleEval {Q : Polygon} (D : MiterTube.Frames Q) (j : Edge Q.n)
    (x : ℝ × (Disk × Time)) : R3 :=
  spatial D x.1 x.2.1 (sample j x.2.2)

theorem sampleEval_continuous {Q : Polygon} (D : MiterTube.Frames Q) (j : Edge Q.n) :
    Continuous (sampleEval D j) := by
  have hs : Continuous (fun t : Time => sample j t) :=
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  exact (spatial_joint D).comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk (hs.comp continuous_snd.snd)))

theorem upper_nonmarked_bound (j : Edge P.n) (hj : j≠edge) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p z t,
      band ρ p≠spatial BlueParallelBand.frames ρ z (sample j t) := by
  have hz (p : Rect) (q : Disk × Time) :
      band 0 p≠sampleEval BlueParallelBand.frames j (0,q) := by
    intro h
    change band 0 p=spatial BlueParallelBand.frames 0 q.1 (sample j q.2) at h
    rw [spatial_zero] at h
    have hh := (zero_upper p _ h).2
    exact hj (sample_interior_unique (upperTime_inside p.2) hh).1
  obtain ⟨e,he,h⟩ := separation (fun x : ℝ × Rect => band x.1 x.2)
    (sampleEval BlueParallelBand.frames j) BlueParallelBand.band_continuous_joint
    (sampleEval_continuous _ _) hz
  exact ⟨e,he,fun ρ hρ hr p z t => h ρ hρ hr p (z,t)⟩

theorem lower_nonmarked_bound (j : Edge Lower.n) (hj : j≠lowerEdge) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p z t,
      band ρ p≠spatial (BlueReferenceSystem.frames 1) ρ z (sample j t) := by
  have hz (p : Rect) (q : Disk × Time) :
      band 0 p≠sampleEval (BlueReferenceSystem.frames 1) j (0,q) := by
    intro h
    change band 0 p=spatial (BlueReferenceSystem.frames 1) 0 q.1 (sample j q.2) at h
    rw [spatial_zero] at h
    have hh := (zero_lower p _ h).2
    exact hj (sample_interior_unique (lowerTime_inside p.2) hh).1
  obtain ⟨e,he,h⟩ := separation (fun x : ℝ × Rect => band x.1 x.2)
    (sampleEval (BlueReferenceSystem.frames 1) j) BlueParallelBand.band_continuous_joint
    (sampleEval_continuous _ _) hz
  exact ⟨e,he,fun ρ hρ hr p z t => h ρ hρ hr p (z,t)⟩

theorem red_bound :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p t,
      band ρ p≠MiterTube.tube (BlueReferenceSystem.frames 2) ρ t := by
  apply separation (fun x : ℝ × Rect => band x.1 x.2)
    (fun x : ℝ × Torus => MiterTube.tube (BlueReferenceSystem.frames 2) x.1 x.2)
    BlueParallelBand.band_continuous_joint (MiterTube.tube_joint _)
  intro p t h
  change band 0 p=spatial (BlueReferenceSystem.frames 2) 0 t.1
    ((domainHomeo Red.n).symm t.2) at h
  rw [spatial_zero] at h
  exact zero_red p _ h

theorem all_edge_bounds :
    ∃ ε : ℝ,0<ε ∧ ε≤1 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε →
      (∀ j : Edge P.n,j≠edge → ∀ p z t,
        band ρ p≠spatial BlueParallelBand.frames ρ z (sample j t)) ∧
      (∀ j : Edge Lower.n,j≠lowerEdge → ∀ p z t,
        band ρ p≠spatial (BlueReferenceSystem.frames 1) ρ z (sample j t)) ∧
      (∀ p t,band ρ p≠MiterTube.tube (BlueReferenceSystem.frames 2) ρ t) := by
  classical
  have hu (j : Edge P.n) : ∃ ε : ℝ,0<ε ∧
    ∀ ρ : ℝ,0<ρ → ρ≤ε → j≠edge → ∀ p z t,
      band ρ p≠spatial BlueParallelBand.frames ρ z (sample j t) := by
    by_cases hj : j=edge
    · exact ⟨1,by norm_num,fun _ _ _ h => (h hj).elim⟩
    · obtain ⟨e,he,h⟩ := upper_nonmarked_bound j hj
      exact ⟨e,he,fun ρ hρ hr _ => h ρ hρ hr⟩
  have hl (j : Edge Lower.n) : ∃ ε : ℝ,0<ε ∧
    ∀ ρ : ℝ,0<ρ → ρ≤ε → j≠lowerEdge → ∀ p z t,
      band ρ p≠spatial (BlueReferenceSystem.frames 1) ρ z (sample j t) := by
    by_cases hj : j=lowerEdge
    · exact ⟨1,by norm_num,fun _ _ _ h => (h hj).elim⟩
    · obtain ⟨e,he,h⟩ := lower_nonmarked_bound j hj
      exact ⟨e,he,fun ρ hρ hr _ => h ρ hρ hr⟩
  choose e he heu using hu
  choose f hf hfl using hl
  obtain ⟨a,ha,haa⟩ := LinkReferenceTubes.finite_radius e he
  obtain ⟨b,hb,hbb⟩ := LinkReferenceTubes.finite_radius f hf
  obtain ⟨c,hc,hcc⟩ := red_bound
  let d := min 1 (min a (min b c))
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

theorem upper_edge_only (ρ : ℝ) (hρ : 0<ρ ∧ ρ≤1)
    (p : Rect) (z : Disk) (t : Time)
    (h : band ρ p=spatial BlueParallelBand.frames ρ z (sample edge t)) :
    p.1=zeroTime := by
  rw [section_coords] at h
  have hz : -1≤z.val.re := (abs_le.mp ((Complex.abs_re_le_norm z.val).trans (diskNorm z))).1
  have hY : 200-ρ≤200+ρ*z.val.re := by nlinarith [mul_nonneg hρ.1.le (show 0≤z.val.re+1 by linarith)]
  have he := congrArg (fun x : R3 => (chartA x).2.1) h
  change (chartA (chartA.symm (flatBand ρ p))).2.1=
    (chartA (20+20*t.val,200+ρ*z.val.re,-1+2*t.val+ρ*z.val.im)).2.1 at he
  rw [Homeomorph.apply_symm_apply,chart_y _ (by dsimp only; linarith [hρ.2])] at he
  change mix (200-rad ρ) (2200/23) p.1.val=200+ρ*z.val.re at he
  rw [rad_eq ρ ⟨hρ.1.le,hρ.2⟩] at he
  by_contra hn
  have hp : 0<p.1.val := lt_of_le_of_ne p.1.property.1
    (fun h => hn (Subtype.ext h.symm))
  unfold mix at he
  nlinarith [mul_pos hp (show 0<200-ρ-2200/23 by linarith [hρ.2])]

theorem upper_closed_exact (ρ : ℝ) (hρ : 0<ρ ∧ ρ≤1)
    (havoid : ∀ j : Edge P.n,j≠edge → ∀ p z t,
      band ρ p≠spatial BlueParallelBand.frames ρ z (sample j t))
    (hi : Function.Injective (MiterTube.tube BlueParallelBand.frames ρ))
    (p : Rect) (x : Torus)
    (h : band ρ p=MiterTube.tube BlueParallelBand.frames ρ x) :
    p.1=zeroTime ∧ x=(normal,domainHomeo P.n (sample edge (topTime ρ p.2))) := by
  obtain ⟨j,t,_,ht⟩ := halfOpen ((domainHomeo P.n).symm x.2)
  have he : band ρ p=spatial BlueParallelBand.frames ρ x.1 (sample j t) := by
    rw [h]
    unfold MiterTube.tube
    rw [ht]
  have hj : j=edge := by
    by_contra hn
    exact havoid j hn p x.1 t he
  subst j
  have hp := upper_edge_only ρ hρ p x.1 t he
  refine ⟨hp,hi ?_⟩
  rw [← h,← upper_tube ρ ⟨hρ.1.le,hρ.2⟩]
  exact congrArg (band ρ) (Prod.ext hp rfl)

theorem lower_core_exact (ρ : ℝ) (hρ : 0<ρ ∧ ρ≤1) (p : Rect)
    (q : Domain Lower.n) (h : band ρ p=polygonMap Lower q) :
    p.1=oneTime ∧ q=sample lowerEdge (BlueSourceBand.lowerTime p.2) := by
  have hm : band ρ p∈other panelA 2 :=
    ⟨⟨BlueReferenceSystem.idx 1,q⟩,BlueReferenceSystem.idx_not_blue 1,h.symm⟩
  have hp : p.1=oneTime := Subtype.ext ((actual_intersection ρ hρ p).mp hm)
  refine ⟨hp,?_⟩
  have he : p=(oneTime,p.2) := Prod.ext hp rfl
  have hh := h
  rw [he,lower_side,BlueSourceBand.band_lower] at hh
  have hq : (⟨BlueReferenceSystem.idx 1,sample lowerEdge (BlueSourceBand.lowerTime p.2)⟩ :
      Parameter panelA)=⟨BlueReferenceSystem.idx 1,q⟩ :=
    linkMap_injective panelA panelA_realized.good hh
  exact (eq_of_heq (Sigma.mk.inj_iff.mp hq).2).symm

theorem zero_band_avoids_blue (p : Rect) : (blueSphere (band 0 p)).val.2≠0 := by
  intro h
  have hm : blueSphere (band 0 p)∈blueSphere '' blueSource := by
    rw [blue_sphere_core_image]
    exact h
  obtain ⟨q,hq,he⟩ := hm
  have hh := blueSphere_injective he
  rw [hh,band_zero] at hq
  exact BlueSourceBand.band_avoids_blue 0 (by norm_num) p hq

set_option maxHeartbeats 12000000 in
theorem cap_with_band :
    ∃ R : Radii,
      (∀ i w,‖(blueSphere (LinkReferenceTubes.core BlueReferenceSystem.idx i w)).val.1‖<R.r) ∧
      (∀ p : Rect,‖(blueSphere (band 0 p)).val.1‖<R.r) := by
  let K := blueRetained ∪ range (fun p : Rect => blueSphere (band 0 p))
  have hb₀ : Continuous (fun p : Rect => ((0:ℝ),p)) :=
    continuous_const.prodMk continuous_id
  have hb₁ : Continuous (fun p : Rect => band 0 p) :=
    BlueParallelBand.band_continuous_joint.comp hb₀
  have hb : Continuous (fun p : Rect => blueSphere (band 0 p)) :=
    blueSphere_continuous.comp hb₁
  have hk : IsCompact K := blue_retained_compact.union (isCompact_range hb)
  have hn : ∀ p ∈ K,p.val.2≠0 := by
    intro p hp
    rcases hp with hp|⟨q,rfl⟩
    · exact blue_retained_avoids p hp
    · exact zero_band_avoids_blue q
  obtain ⟨r,hr,hr',hh⟩ := compact_in_cap K hk hn
  let s := (r+1)/2
  have hs : 0<s := by dsimp [s]; linarith
  have hs' : s<1 := by dsimp [s]; linarith
  refine ⟨radii s hs hs',?_,?_⟩
  · intro i w
    have he := hh _ (Or.inl (BlueReferenceSystem.core_retained i w))
    change ‖(blueSphere (LinkReferenceTubes.core BlueReferenceSystem.idx i w)).val.1‖<s
    dsimp [s]
    linarith
  · intro p
    have he := hh _ (Or.inr ⟨p,rfl⟩)
    change ‖(blueSphere (band 0 p)).val.1‖<s
    dsimp [s]
    linarith

theorem band_cap_bound (R : Radii) (hR : ∀ p : Rect,‖(blueSphere (band 0 p)).val.1‖<R.r) :
    ∃ ε : ℝ,0<ε ∧ ∀ ρ : ℝ,0<ρ → ρ≤ε → ∀ p : Rect,
      ‖(blueSphere (band ρ p)).val.1‖<R.r := by
  let F : ℝ × Rect → ℝ := fun x => ‖(blueSphere (band x.1 x.2)).val.1‖
  have hf : Continuous F := ((continuous_fst.comp (continuous_subtype_val.comp
    (blueSphere_continuous.comp BlueParallelBand.band_continuous_joint))).norm)
  let B : Set (ℝ × Rect) := {x | R.r≤F x}
  have hB : IsClosed B := isClosed_le continuous_const hf
  obtain ⟨e,he,h⟩ := small_parameter B hB (fun p => not_le_of_gt (hR p))
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr p
  have ha : |ρ|<e := by rw [abs_of_pos hp]; linarith
  exact lt_of_not_ge (h ρ ha p)

#print axioms separation
#print axioms sample_interior_unique
#print axioms zero_upper
#print axioms zero_lower
#print axioms zero_red
#print axioms upper_nonmarked_bound
#print axioms lower_nonmarked_bound
#print axioms red_bound
#print axioms all_edge_bounds
#print axioms upper_edge_only
#print axioms upper_closed_exact
#print axioms lower_core_exact
#print axioms cap_with_band
#print axioms band_cap_bound
end KnotGeometry.BlueBandAvoidance
