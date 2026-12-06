import KnotGeometry.RedRoundCoordinates
import KnotGeometry.SphericalRedTube

/-!
The actual blue unknot in panel A. Apply the previously proved
ambient straightening and the square-to-round homeomorphism with
the exact blue rectangle dimensions. The two retained source
passages are tracked separately, and compactness supplies a genuine
disjoint product-framed blue tube in S³.
-/
noncomputable section
namespace KnotGeometry.BlueRoundCoordinates
open Set PolygonRealization PolygonCycle GraphDisks PanelDisks Figure2Realizations
open CollarStraightening StraightenedRegions
open RedRoundCoordinates (roundHomeo roundComplex norm_round squareRadius roundCore roundDisk)
open StereographicExterior SphericalRedTube FramedTubes FramingCoordinates
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Normalize the actual [20,40] × [80,210] rectangle and the
    half-width 1/10 collar. -/
def blueAffineChart : R3 ≃ₜ Space where
  toFun p := (((p.1-30)/10 : ℝ) + (((p.2.1-145)/65 : ℝ) : ℂ)*Complex.I,
    10*p.2.2)
  invFun p := (30+10*p.1.re,145+65*p.1.im,p.2/10)
  left_inv := by
    rintro ⟨x,y,s⟩
    apply Prod.ext
    · simp [Complex.add_re,Complex.mul_re]; ring
    · apply Prod.ext
      · simp [Complex.add_im,Complex.mul_im]; ring
      · simp
  right_inv := by
    rintro ⟨z,s⟩
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
    · simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def blueRounded : R3 ≃ₜ Space :=
  blueAffineChart.trans (roundHomeo.prodCongr (Homeomorph.refl ℝ))

theorem blueRounded_height (p : R3) : (blueRounded p).2 = 10*p.2.2 := rfl

theorem blueRounded_radius (p : R3) :
    ‖(blueRounded p).1‖ = max |(p.1-30)/10| |(p.2.1-145)/65| := by
  change ‖roundComplex (blueAffineChart p).1‖ = _
  rw [norm_round]
  simp [squareRadius,blueAffineChart,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem blueRounded_inside (p : R3) : ‖(blueRounded p).1‖ ≤ 1 ↔ gridA.insideR p := by
  rw [blueRounded_radius]
  simp only [max_le_iff,abs_le]
  norm_num [Rectangle.insideR,gridA]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem blueRounded_inner (p : R3) : ‖(blueRounded p).1‖ < 1 ↔ gridA.innerR p := by
  rw [blueRounded_radius]
  simp only [max_lt_iff,abs_lt]
  norm_num [Rectangle.innerR,gridA]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem blueRounded_boundary (p : R3) :
    ‖(blueRounded p).1‖ = 1 ↔ gridA.insideR p ∧
      (p.1=(gridA.xmin : ℝ) ∨ p.1=(gridA.xmax : ℝ) ∨
        p.2.1=(gridA.ymin : ℝ) ∨ p.2.1=(gridA.ymax : ℝ)) := by
  have he : ‖(blueRounded p).1‖ = 1 ↔ gridA.insideR p ∧ ¬ gridA.innerR p := by
    rw [← blueRounded_inside,← blueRounded_inner]
    exact ⟨fun h => ⟨h.le,by rw [h]; exact lt_irrefl _⟩,
      fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩
  rw [he]
  constructor
  · rintro ⟨hi,hn⟩
    refine ⟨hi,?_⟩
    by_contra hb
    push_neg at hb
    exact hn ⟨lt_of_le_of_ne hi.1 hb.1.symm,lt_of_le_of_ne hi.2.1 hb.2.1,
      lt_of_le_of_ne hi.2.2.1 hb.2.2.1.symm,lt_of_le_of_ne hi.2.2.2 hb.2.2.2⟩
  · rintro ⟨hi,hb⟩
    refine ⟨hi,?_⟩
    intro hn
    rcases hb with h | h | h | h
    · exact (ne_of_lt hn.1) h.symm
    · exact (ne_of_lt hn.2.1) h
    · exact (ne_of_lt hn.2.2.1) h.symm
    · exact (ne_of_lt hn.2.2.2) h

/-- Apply the exact source straightening before rounding. -/
def blueChart : R3 ≃ₜ Space := chartA.trans blueRounded

theorem blueChart_height (p : R3) : (blueChart p).2 = 10*gridA.diffR p := by
  change (blueRounded (straightA (flatten gridA p))).2 = _
  rw [blueRounded_height,A_height]
  rfl

theorem blueChart_inside (p : R3) : ‖(blueChart p).1‖ ≤ 1 ↔ gridA.insideR p := by
  change ‖(blueRounded (straightA (flatten gridA p))).1‖ ≤ 1 ↔ _
  rw [blueRounded_inside,A_inside]
  rfl

theorem blueChart_zero (p : R3) (h : gridA.diffR p=0) :
    chartA p = (p.1,p.2.1,0) := by
  change straightA (p.1,p.2.1,gridA.diffR p) = _
  rw [h,A_zero]

theorem blue_actual_disk (p : R3) : blueChart p ∈ roundDisk ↔ onDisk gridA p := by
  change (‖(blueChart p).1‖ ≤ 1 ∧ (blueChart p).2=0) ↔ _
  rw [blueChart_inside,blueChart_height]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,by rw [h₂]; ring⟩

theorem blue_actual_core (p : R3) : blueChart p ∈ roundCore ↔ perimeter gridA p := by
  constructor
  · rintro ⟨hr,hs⟩
    rw [blueChart_height] at hs
    have hz : gridA.diffR p=0 := by linarith
    change ‖(blueRounded (chartA p)).1‖=1 at hr
    rw [blueChart_zero p hz,blueRounded_boundary] at hr
    exact ⟨⟨hr.1,hz⟩,hr.2⟩
  · rintro ⟨⟨hi,hz⟩,hb⟩
    constructor
    · change ‖(blueRounded (chartA p)).1‖=1
      rw [blueChart_zero p hz,blueRounded_boundary]
      exact ⟨hi,hb⟩
    · rw [blueChart_height,hz,mul_zero]

def blueSource : Set R3 := {p | ∃ q : Parameter panelA, q.1.val=2 ∧ linkMap panelA q=p}

theorem blue_source_image : blueChart '' blueSource = roundCore := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (blue_actual_core q).mpr ((panelA_disk_boundary q).mpr hq)
  · intro hp
    refine ⟨blueChart.symm p,?_,blueChart.apply_symm_apply p⟩
    apply (panelA_disk_boundary _).mp
    apply (blue_actual_core _).mp
    rwa [blueChart.apply_symm_apply]

/-- Points of the original source are transported, including all
    complementary arcs; exactly the blue component maps to the core. -/
theorem blue_surviving_disjoint (p : Space) (hp : p ∈ blueChart '' other panelA 2) :
    p ∉ roundCore := by
  rintro h
  obtain ⟨x,⟨q,hq,rfl⟩,rfl⟩ := hp
  have hr := (blue_actual_core _).mp h
  obtain ⟨q',hq',he⟩ := (panelA_disk_boundary _).mp hr
  have he' := linkMap_injective panelA panelA_realized.good he
  subst q'
  exact hq hq'


def blueDiskPoint : Fin 2 → ℂ :=
  ![(blueRounded (30,200,0)).1,(blueRounded (30,2200/23,0)).1]

theorem blue_diskPoint_norm (i : Fin 2) :
    ‖blueDiskPoint i‖ = (![11/13,227/299] : Fin 2 → ℝ) i := by
  fin_cases i
  · change ‖(blueRounded (30,200,0)).1‖ = 11/13
    rw [blueRounded_radius]
    norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 11/13)]
  · change ‖(blueRounded (30,2200/23,0)).1‖ = 227/299
    rw [blueRounded_radius]
    norm_num [abs_of_nonpos (by norm_num : (-227/299:ℝ) ≤ 0)]

theorem blue_diskPoint_inner (i : Fin 2) : ‖blueDiskPoint i‖ < 1 := by
  rw [blue_diskPoint_norm]
  fin_cases i <;> norm_num

theorem blue_diskPoint_injective : Function.Injective blueDiskPoint := by
  intro i j h
  have hn : ‖blueDiskPoint i‖ = ‖blueDiskPoint j‖ := congrArg (fun z : ℂ => ‖z‖) h
  rw [blue_diskPoint_norm i,blue_diskPoint_norm j] at hn
  fin_cases i <;> fin_cases j <;> norm_num at hn ⊢

def blueRoundPassages : Set Space :=
  {p | ∃ i : Fin 2, -(1:ℝ) ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1=blueDiskPoint i}

theorem blue_round_marked_image : blueRounded '' markedA = blueRoundPassages := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    rcases hq with h | h
    · obtain ⟨s,hs,ht,rfl⟩ := h
      refine ⟨0,?_,?_,rfl⟩ <;> rw [blueRounded_height] <;> linarith
    · obtain ⟨s,hs,ht,rfl⟩ := h
      refine ⟨1,?_,?_,rfl⟩ <;> rw [blueRounded_height] <;> linarith
  · rintro ⟨i,hs,ht,he⟩
    let s := p.2/10
    have hl : -(1/10 : ℝ) ≤ s := by unfold s; linarith
    have hu : s ≤ 1/10 := by unfold s; linarith
    fin_cases i
    · refine ⟨(30,200,s),Or.inl ⟨s,hl,hu,rfl⟩,?_⟩
      exact Prod.ext he.symm (by rw [blueRounded_height]; dsimp [s]; ring)
    · refine ⟨(30,2200/23,s),Or.inr ⟨s,hl,hu,rfl⟩,?_⟩
      exact Prod.ext he.symm (by rw [blueRounded_height]; dsimp [s]; ring)

theorem blue_round_relative :
    blueChart '' other panelA 2 =
      blueRoundPassages ∪ blueRounded '' remainder transportedA gridA := by
  calc
    blueChart '' other panelA 2 = blueRounded '' transportedA := by
      rw [transportedA,Set.image_image]
      rfl
    _ = blueRounded '' (markedA ∪ remainder transportedA gridA) :=
      congrArg (fun s : Set R3 => blueRounded '' s) A_relative.1
    _ = _ := by rw [Set.image_union,blue_round_marked_image]

def blueSphere (p : R3) : Sphere3 := sphereEmbed (blueChart p)

theorem blueSphere_continuous : Continuous blueSphere :=
  sphereEmbed_continuous.comp blueChart.continuous

theorem blueSphere_injective : Function.Injective blueSphere :=
  sphereEmbed_injective.comp blueChart.injective

theorem blue_sphere_core_iff (p : R3) :
    (blueSphere p).val.2=0 ↔ perimeter gridA p :=
  (coordinate_core (blueChart p)).trans (blue_actual_core p)

theorem blue_sphere_core_image :
    blueSphere '' blueSource = {p : Sphere3 | p.val.2=0} := by
  calc
    blueSphere '' blueSource = sphereEmbed '' (blueChart '' blueSource) := by
      rw [Set.image_image]
      rfl
    _ = _ := by rw [blue_source_image]; exact coordinate_core_image

def blueRetained := blueSphere '' other panelA 2

def retainedComponent (i : Component panelA) (q : Domain (panelA.get i).n) : Sphere3 :=
  blueSphere (linkMap panelA ⟨i,q⟩)

theorem retainedComponent_compact (i : Component panelA) :
    IsCompact (range (retainedComponent i)) := by
  have hc : Continuous (retainedComponent i) :=
    blueSphere_continuous.comp (continuous_polygonMap (panelA.get i))
  have he : range (retainedComponent i) =
      range (retainedComponent i ∘ (domainHomeo (panelA.get i).n).symm) := by
    rw [Set.range_comp,(domainHomeo (panelA.get i).n).symm.surjective.range_eq,Set.image_univ]
  rw [he]
  exact isCompact_range (hc.comp (domainHomeo (panelA.get i).n).symm.continuous)

def upperIndex : Component panelA := ⟨0,by decide⟩
def lowerIndex : Component panelA := ⟨1,by decide⟩
def redIndex : Component panelA := ⟨3,by decide⟩

theorem blue_retained_range :
    blueRetained = (range (retainedComponent upperIndex) ∪
      range (retainedComponent lowerIndex)) ∪ range (retainedComponent redIndex) := by
  ext p
  constructor
  · rintro ⟨q,⟨⟨i,t⟩,hi,rfl⟩,rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl ⟨t,rfl⟩)
    · exact Or.inl (Or.inr ⟨t,rfl⟩)
    · exact (hi rfl).elim
    · exact Or.inr ⟨t,rfl⟩
  · rintro ((⟨q,rfl⟩ | ⟨q,rfl⟩) | ⟨q,rfl⟩)
    · refine ⟨_,⟨⟨upperIndex,q⟩,?_,rfl⟩,rfl⟩
      change (0:ℕ) ≠ 2
      decide
    · refine ⟨_,⟨⟨lowerIndex,q⟩,?_,rfl⟩,rfl⟩
      change (1:ℕ) ≠ 2
      decide
    · refine ⟨_,⟨⟨redIndex,q⟩,?_,rfl⟩,rfl⟩
      change (3:ℕ) ≠ 2
      decide

theorem blue_retained_compact : IsCompact blueRetained := by
  rw [blue_retained_range]
  exact ((retainedComponent_compact _).union (retainedComponent_compact _)).union (retainedComponent_compact _)

theorem blue_retained_avoids (p : Sphere3) (hp : p ∈ blueRetained) :
    p.val.2 ≠ 0 := by
  obtain ⟨q,⟨x,hx,rfl⟩,rfl⟩ := hp
  intro h
  obtain ⟨y,hy,he⟩ := (panelA_disk_boundary _).mp ((blue_sphere_core_iff _).mp h)
  have he' := linkMap_injective panelA panelA_realized.good he
  subst y
  exact hx hy

theorem blue_cap_exists :
    ∃ R : Radii, ∀ p ∈ blueRetained, ‖p.val.1‖≤R.r := by
  obtain ⟨r,hr,hr',hh⟩ := compact_in_cap blueRetained blue_retained_compact blue_retained_avoids
  exact ⟨radii r hr hr',hh⟩

theorem blueTube_core (R : Radii) (w : Circle) :
    ((productTube R).tube () (zeroDisk,w)).val=(w.val,0) := by
  change (normalRadius R.s (0:ℂ) • w.val,R.s • (0:ℂ))=_
  simp [normalRadius]

theorem actual_blue_tube_core (R : Radii) :
    blueSphere '' blueSource = range (fun w : Circle => (productTube R).tube () (zeroDisk,w)) := by
  rw [blue_sphere_core_image]
  ext p
  constructor
  · intro hp
    change p.val.2=0 at hp
    have he := p.property
    unfold sumSq at he
    rw [hp,norm_zero] at he
    have hn : ‖p.val.1‖=1 := by nlinarith [norm_nonneg p.val.1]
    refine ⟨circleOf _ hn,?_⟩
    apply Subtype.ext
    rw [blueTube_core]
    exact Prod.ext rfl hp.symm
  · rintro ⟨w,rfl⟩
    change ((productTube R).tube () (zeroDisk,w)).val.2=0
    rw [blueTube_core]

/-- The tube has the verified product longitude that bounds an
exterior disk; its complement contains all three complete retained
components. This does not yet assert a band-sum or cancellation. -/
theorem actual_blue_product_tube :
    ∃ R : Radii,
      blueSphere '' blueSource = range (fun w : Circle => (productTube R).tube () (zeroDisk,w)) ∧
      (∀ p ∈ blueRetained, p ∉ (productTube R).removed) := by
  obtain ⟨R,hR⟩ := blue_cap_exists
  exact ⟨R,actual_blue_tube_core R,fun p hp => (exterior_criterion R p).mpr (hR p hp)⟩

#print axioms blueAffineChart
#print axioms blueRounded_inside
#print axioms blueRounded_boundary
#print axioms blueChart
#print axioms blue_actual_disk
#print axioms blue_actual_core
#print axioms blue_source_image
#print axioms blue_surviving_disjoint
#print axioms blue_diskPoint_norm
#print axioms blue_diskPoint_inner
#print axioms blue_diskPoint_injective
#print axioms blue_round_marked_image
#print axioms blue_round_relative
#print axioms blue_sphere_core_image
#print axioms blue_retained_range
#print axioms retainedComponent_compact
#print axioms blue_retained_compact
#print axioms blue_retained_avoids
#print axioms blue_cap_exists
#print axioms actual_blue_tube_core
#print axioms actual_blue_product_tube
end KnotGeometry.BlueRoundCoordinates
