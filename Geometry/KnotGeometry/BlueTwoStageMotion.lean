import KnotGeometry.TwoStageDetour
import KnotGeometry.DetourProtectedRays
import KnotGeometry.BlueRadialExteriorChart
import KnotGeometry.BlueRadialCollarChart
import KnotGeometry.BlueStagedTransport

/-! The two actual supported ambient motions in the upper-first filling
of A. The first takes the actual marked lower interval to the two
exterior legs and a radius-3/4 meridian arc; the second takes that
meridian arc to its complementary arc without moving the legs or
the lower complementary core. The blue and red closed parametrized
tubes stay fixed throughout. This gives an actual transported
band-sum core in the upper-first quotient. It does NOT identify the
full post-slide framing or the subsequent cancellation with B. -/
noncomputable section
namespace KnotGeometry.BlueTwoStageMotion
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open SlabMoves (Space)
open BlueActualDetour BlueRadialAdmissible BluePreferredSystem
open BlueRoundCoordinates BlueReferenceSystem BlueEnlargedUpper
open BlueFilledCollar FilledCollarCoordinates CoreTubeFilling
open TwoStageDetour CompactDetourMotion DetourProtectedRays
open StraightenedRegions
open scoped Topology
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

variable (E : Admissible)

abbrev X := Filled (upper E.D)
local instance : T2Space (X E) := ClosedSeam.filling_hausdorff (upper E.D)

def first : TwoStageDetour.Chart (X E) :=
  TwoStageDetour.Chart.ofOpen (BlueRadialExteriorChart.domain_open E)
    (BlueRadialExteriorChart.embed E) (BlueRadialExteriorChart.embed_openEmbedding E)
    (fun p hp => BlueRadialExteriorChart.rect_in_domain E ⟨p,hp⟩)

def second : TwoStageDetour.Chart (X E) :=
  TwoStageDetour.Chart.ofOpen BlueRadialCollarChart.domain_open
    (BlueRadialCollarChart.embed E.A) (BlueRadialCollarChart.embed_openEmbedding E.A)
    (fun p hp => BlueRadialCollarChart.rect_domain p hp)

theorem first_surface (p : ↥CompactDetourMotion.rect) :
    surface (first E) p=BlueRadialExteriorChart.embed E
      (BlueRadialExteriorChart.liftRect E ⟨p.val,p.property⟩) := rfl

theorem second_surface (p : ↥CompactDetourMotion.rect) :
    surface (second E) p=BlueRadialCollarChart.embed E.A
      ⟨p.val,BlueRadialCollarChart.rect_domain p.val p.property⟩ := rfl

theorem first_right (v : Time) :
    surface (first E) (CompactDetourMotion.rightPoint v)=
      retainedClass E.D (.inr 1) (by decide) (zeroDisk,BlueDetourArc.lowerLongitude v) := by
  rw [first_surface]
  exact BlueRadialExteriorChart.right_value E v

theorem exterior_source (p : BlueRadialExteriorChart.Model E)
    (i : Components) (hi : i≠(.inr 0 : Components)) (u : Torus)
    (h : BlueRadialExteriorChart.embed E p=retainedClass E.D i hi u) :
    blueSphere (BlueRadialExteriorChart.chart E p.val)=(actual E.D).tube i u := by
  have he := DetourDisk.left_exact (upper E.D).surgeryAttach pieceInclusion
    (DetourDisk.attach_injective (upper E.D)) DetourDisk.piece_injective h
  have hh := congrArg (fun x : Exterior (upper E.D) => x.val) he
  change blueSphere (BlueBandChart.physical E.D.ρ
    (BlueRadialExteriorChart.oldCoordinates E p.val))=(actual E.D).tube i u at hh
  rwa [BlueRadialExteriorChart.old_physical] at hh

theorem first_blue_fixed (t : Time) (u : Torus) :
    motion (first E) t (retainedClass E.D (.inl ()) (by decide) u)=
      retainedClass E.D (.inl ()) (by decide) u := by
  apply motion_outside
  change retainedClass E.D (.inl ()) (by decide) u∉range (BlueRadialExteriorChart.embed E)
  rintro ⟨p,h⟩
  have he := exterior_source E p (.inl ()) (by decide) u h
  have hp := (BlueRadialExteriorChart.lift E p).property.2.2
  apply hp
  right; left
  refine ⟨u,?_⟩
  change (actual E.D).tube (.inl ()) u=blueSphere
    (BlueBandChart.physical E.D.ρ (BlueRadialExteriorChart.oldCoordinates E p.val))
  rw [BlueRadialExteriorChart.old_physical]
  exact he.symm

theorem first_red_fixed (t : Time) (u : Torus) :
    motion (first E) t (retainedClass E.D (.inr 2) (by decide) u)=
      retainedClass E.D (.inr 2) (by decide) u := by
  apply motion_outside
  change retainedClass E.D (.inr 2) (by decide) u∉range (BlueRadialExteriorChart.embed E)
  rintro ⟨p,h⟩
  have he := exterior_source E p (.inr 2) (by decide) u h
  have hp := (BlueRadialExteriorChart.lift E p).property.2.2
  apply hp
  right; right
  refine ⟨u,?_⟩
  change (actual E.D).tube (.inr 2) u=blueSphere
    (BlueBandChart.physical E.D.ρ (BlueRadialExteriorChart.oldCoordinates E p.val))
  rw [BlueRadialExteriorChart.old_physical]
  exact he.symm

theorem second_retained_fixed (t : Time) (i : Components) (hi : i≠(.inr 0 : Components))
    (u : Torus) : motion (second E) t (retainedClass E.D i hi u)=retainedClass E.D i hi u := by
  apply motion_outside
  change retainedClass E.D i hi u∉range (BlueRadialCollarChart.embed E.A)
  rintro ⟨p,h⟩
  exact actualCollar_avoids E.A i hi u _ h

def lowerCore : Set (X E) :=
  range (fun w : Circle => retainedClass E.D (.inr 1) (by decide) (zeroDisk,w))

def remainder : Set (X E) := lowerCore E \ rightSide (first E)

theorem lower_decomposition : lowerCore E=rightSide (first E)∪remainder E := by
  ext x
  constructor
  · intro hx
    by_cases h : x∈rightSide (first E)
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  · rintro (⟨v,rfl⟩|h)
    · exact ⟨BlueDetourArc.lowerLongitude v,(first_right E v).symm⟩
    · exact h.1

theorem first_remainder_fixed (t : Time) (x : X E) (hx : x∈remainder E) :
    motion (first E) t x=x := by
  by_cases h : x∈range (first E).embed
  · obtain ⟨p,hp⟩ := h
    change BlueRadialExteriorChart.embed E p=x at hp
    obtain ⟨w,hw⟩ := hx.1
    change retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)=x at hw
    have he := exterior_source E p (.inr 1) (by decide) (zeroDisk,w) (hp.trans hw.symm)
    rw [lower_core_value] at he
    have hcore := blueSphere_injective he
    have hother : BlueRadialExteriorChart.chart E p.val∈other Figure2Realizations.panelA 2 := by
      refine ⟨⟨BlueReferenceSystem.idx 1,(domainHomeo (BlueReferenceSystem.P 1).n).symm w⟩,
        BlueReferenceSystem.idx_not_blue 1,?_⟩
      exact hcore.symm
    obtain ⟨h1,hz⟩ := BlueRadialExteriorChart.source_line E p hother
    have hy : p.val.1.2≤0 ∨ 1≤p.val.1.2 := by
      by_contra hn
      push_neg at hn
      let v : Time := ⟨p.val.1.2,hn.1.le,hn.2.le⟩
      apply hx.2
      refine ⟨v,?_⟩
      change surface (first E) (CompactDetourMotion.rightPoint v)=x
      rw [first_surface]
      have hp' : BlueRadialExteriorChart.liftRect E
          (BlueRadialExteriorChart.rightPoint v)=p := by
        apply Subtype.ext
        exact Prod.ext (Prod.ext h1.symm rfl) hz.symm
      change BlueRadialExteriorChart.embed E (BlueRadialExteriorChart.liftRect E
        (BlueRadialExteriorChart.rightPoint v))=x
      rw [hp',hp]
    have hprot : onProtectedRays p.val := Or.inl ⟨h1,hy⟩
    rw [← hp]
    exact DetourProtectedRays.actual_protected
      (first E).embed (first E).embed_open (first E).e (first E).positive (first E).fit t p hprot
  · exact motion_outside (first E) t x h

theorem second_remainder_fixed (t : Time) (x : X E) (hx : x∈remainder E) :
    motion (second E) t x=x := by
  obtain ⟨w,rfl⟩ := hx.1
  exact second_retained_fixed E t (.inr 1) (by decide) (zeroDisk,w)

/-- A point of the exterior band outside the enlarged source tube
cannot enter the actual filled collar. -/
theorem exterior_collar_disjoint (p : ↥BlueRadialExteriorChart.rect)
    (h : 2*E.D.ρ<BlueRadialExteriorChart.modelQ E p.val.1.1) (u : Torus) :
    (actualCollar E.A).tube () u≠BlueRadialExteriorChart.embed E
      (BlueRadialExteriorChart.liftRect E p) := by
  let v := BlueRadialExteriorChart.parameter E p
  let x := BlueRadialAdmissible.physicalBand E v
  have hx (t : Torus) : (bigUpper E.A).tube () t≠x := by
    intro ht
    have hh := BlueRadialAdmissible.big_intersection E v t ht.symm
    rw [BlueRadialExteriorChart.parameter_q] at hh
    exact (not_le_of_gt h) hh
  let b : Exterior (bigUpper E.A) := ⟨x,by
    intro hm
    obtain ⟨i,t,_,ht⟩ := (mem_removed _ _).mp hm
    cases i
    exact hx t ht⟩
  have he : exteriorAt (bigUpper E.A) (1/2) (by norm_num) (by norm_num) (source_eq E.A) b=
    DetourDisk.bandExterior (upper E.D) (longitude E.D) (-1)
      (BlueRadialAdmissible.detourBand E) v := by
    apply Subtype.ext
    rw [exteriorAt_val]
    rfl
  rw [BlueRadialExteriorChart.embed_band]
  have hh := collarAt_avoids (bigUpper E.A) (1/2) (by norm_num) (by norm_num)
    (source_eq E.A) b hx u
  rw [he] at hh
  exact hh

/-- The first left side and second right side are literally the same
parametrized arc in the actual quotient, at radius 3/4. -/
theorem common_value (v : Time) :
    surface (first E) (TwoStageDetour.leftPoint v)=
      surface (second E) (CompactDetourMotion.rightPoint v) := by
  rw [first_surface,second_surface]
  let p : ↥BlueRadialExteriorChart.rect := ⟨((0,v.val),0),
    ⟨by norm_num,by norm_num,v.property.1,v.property.2,rfl⟩⟩
  change BlueRadialExteriorChart.embed E (BlueRadialExteriorChart.liftRect E p)=
    BlueRadialCollarChart.embed E.A (BlueRadialCollarChart.rightPoint v)
  have hq : BlueRadialExteriorChart.modelQ E p.val.1.1=3*E.D.ρ/2 := by
    change BlueRadialExteriorChart.modelQ E 0=_
    simp [BlueRadialExteriorChart.modelQ,BlueRadialExteriorChart.startQ]
  have hle : BlueRadialExteriorChart.modelQ E p.val.1.1≤2*E.D.ρ := by
    rw [hq]
    linarith [E.D.positive]
  obtain ⟨ha,ha',hh⟩ := BlueRadialExteriorChart.annular_band E p hle
  rw [hh]
  unfold BlueRadialCollarChart.embed
  apply congrArg ((actualCollar E.A).tube ())
  have hs : BlueRadialExteriorChart.modelQ E p.val.1.1/(2*E.D.ρ)=
      BlueRadialCollarChart.scale := by
    rw [hq]
    unfold BlueRadialCollarChart.scale
    field_simp [E.D.positive.ne'] <;> ring
  have hv : (BlueRadialExteriorChart.parameter E p).2=v := Subtype.ext rfl
  have hr := radial_coordinates _ ha ha' (longitude E.D (BlueRadialExteriorChart.parameter E p).2)
  have hr' := BlueRadialCollarChart.right_value E.A v
  apply Prod.ext
  · apply Subtype.ext
    rw [hr.1,hr'.1,hs,hv]
  · exact hr.2.trans hr'.2.symm

theorem common_side : leftSide (first E)=rightSide (second E) := by
  unfold leftSide rightSide
  exact congrArg Set.range (funext (common_value E))

/-- In collar square coordinates, a radial continuation of either
marked corner lies on one of the two protected outward diagonals. -/
theorem collar_ray (p : BlueRadialCollarChart.Model) (a : ℝ)
    (ha : BlueRadialCollarChart.scale≤a) (ha' : a≤1)
    (v : Time) (hv : v=zeroTime ∨ v=oneTime)
    (h : (BlueRadialCollarChart.coordinates E.D.ρ p).val.1.val=
      a • (longitude E.D v).val) : onProtectedRays p.val := by
  have hpos : 0<a := BlueRadialCollarChart.scale_pos.trans_le ha
  have hd : BlueRadialCollarChart.toRect p=
      SquareRadialScale.shrink a hpos.le ha' (oneTime,v) := by
    apply (BlueMeridianChart.chart E.D.ρ).injective
    apply Subtype.ext
    change (BlueMeridianChart.chart E.D.ρ (BlueRadialCollarChart.toRect p)).val=_
    change (BlueMeridianChart.chart E.D.ρ (BlueRadialCollarChart.toRect p)).val=a • (longitude E.D v).val at h
    rw [h]
    symm
    change (RadialDiskChart.diskChart (BlueMeridianChart.perimeter E.D.ρ)
      (SquareRadialScale.shrink a hpos.le ha' (oneTime,v))).val=_
    rw [SquareRadialScale.right_radial _ a hpos ha' v,BlueMeridianChart.perimeter_right]
    rfl
  have hx := congrArg (fun r : DetourDisk.Rectangle => r.1.val) hd
  have hy := congrArg (fun r : DetourDisk.Rectangle => r.2.val) hd
  change BlueRadialCollarChart.coord p.val.1.1=1/2+a*((1:ℝ)-1/2) at hx
  change BlueRadialCollarChart.coord p.val.1.2=1/2+a*(v.val-1/2) at hy
  unfold BlueRadialCollarChart.coord BlueRadialCollarChart.scale at hx hy
  unfold BlueRadialCollarChart.scale at ha
  right
  refine ⟨by linarith,?_⟩
  rcases hv with rfl|rfl
  · change 1/2+(3/4:ℝ)*(p.val.1.2-1/2)=1/2+a*(0-1/2) at hy
    exact Or.inl (by linarith)
  · change 1/2+(3/4:ℝ)*(p.val.1.2-1/2)=1/2+a*(1-1/2) at hy
    exact Or.inr (by linarith)

theorem leg_fixed (t : Time) (p : ↥BlueRadialExteriorChart.rect)
    (hv : (BlueRadialExteriorChart.parameter E p).2=zeroTime ∨
      (BlueRadialExteriorChart.parameter E p).2=oneTime) :
    motion (second E) t (BlueRadialExteriorChart.embed E (BlueRadialExteriorChart.liftRect E p))=
      BlueRadialExteriorChart.embed E (BlueRadialExteriorChart.liftRect E p) := by
  let x := BlueRadialExteriorChart.embed E (BlueRadialExteriorChart.liftRect E p)
  by_cases h : x∈range (second E).embed
  · obtain ⟨c,hc⟩ := h
    change BlueRadialCollarChart.embed E.A c=x at hc
    have hle : BlueRadialExteriorChart.modelQ E p.val.1.1≤2*E.D.ρ := by
      by_contra hn
      exact exterior_collar_disjoint E p (lt_of_not_ge hn) _ hc
    obtain ⟨ha,ha',hh⟩ := BlueRadialExteriorChart.annular_band E p hle
    have he := (actualCollar E.A).injective_tube () (hc.trans hh)
    have hrad := radial_coordinates _ ha ha'
      (longitude E.D (BlueRadialExteriorChart.parameter E p).2)
    have he' := congrArg (fun u : Torus => u.1.val) he
    have hcoord : (BlueRadialCollarChart.coordinates E.D.ρ c).val.1.val=
        (BlueRadialExteriorChart.modelQ E p.val.1.1/(2*E.D.ρ)) •
          (longitude E.D (BlueRadialExteriorChart.parameter E p).2).val :=
      he'.trans hrad.1
    have ha0 : BlueRadialCollarChart.scale≤BlueRadialExteriorChart.modelQ E p.val.1.1/(2*E.D.ρ) := by
      apply (le_div_iff₀ (by linarith [E.D.positive] : 0<2*E.D.ρ)).mpr
      have hb := (BlueRadialExteriorChart.modelQ_bounds E p.val.1.1
        ⟨p.property.1,p.property.2.1⟩).1
      unfold BlueRadialExteriorChart.startQ at hb
      unfold BlueRadialCollarChart.scale
      linarith
    have hp := collar_ray E c _ ha0 ha' _ hv hcoord
    change motion (second E) t x=x
    rw [← hc]
    exact DetourProtectedRays.actual_protected
      (second E).embed (second E).embed_open (second E).e (second E).positive (second E).fit t c hp
  · exact motion_outside (second E) t x h

theorem second_legs_fixed (t : Time) (x : X E) (hx : x∈legs (first E)) :
    motion (second E) t x=x := by
  rcases hx with ⟨v,rfl⟩|⟨v,rfl⟩
  · change motion (second E) t (surface (first E) (bottomPoint v))=surface (first E) (bottomPoint v)
    rw [first_surface]
    apply leg_fixed
    left
    apply Subtype.ext
    rfl
  · change motion (second E) t (surface (first E) (topPoint v))=surface (first E) (topPoint v)
    rw [first_surface]
    apply leg_fixed
    right
    apply Subtype.ext
    rfl

def slide (t : Time) : X E ≃ₜ X E := combined (first E) (second E) t

theorem slide_joint : Continuous (fun p : Time × X E => slide E p.1 p.2) :=
  combined_joint (first E) (second E)

theorem slide_start (x : X E) : slide E zeroTime x=x :=
  combined_start (first E) (second E) x

theorem slide_blue_fixed (t : Time) (u : Torus) :
    slide E t (retainedClass E.D (.inl ()) (by decide) u)=retainedClass E.D (.inl ()) (by decide) u := by
  unfold slide
  rw [combined_value,first_blue_fixed,second_retained_fixed]

theorem slide_red_fixed (t : Time) (u : Torus) :
    slide E t (retainedClass E.D (.inr 2) (by decide) u)=retainedClass E.D (.inr 2) (by decide) u := by
  unfold slide
  rw [combined_value,first_red_fixed,second_retained_fixed]

theorem slide_core :
    slide E oneTime '' lowerCore E=(alternate (second E)∪legs (first E))∪remainder E := by
  rw [lower_decomposition E]
  exact combined_relative (first E) (second E) (remainder E) (common_side E)
    (second_legs_fixed E oneTime) (first_remainder_fixed E oneTime) (second_remainder_fixed E oneTime)

def output : FramedTubes (X E) BlueStagedTransport.Keep :=
  BlueStagedTransport.transported E.D (slide E oneTime)

def sourceFillingTransport : Filled (actual E.D) ≃ₜ Filled (output E) :=
  BlueStagedTransport.transportedFilling E.D (slide E oneTime)

theorem output_lower :
    range (fun w : Circle => (output E).tube ⟨.inr 1,by decide⟩ (zeroDisk,w))=
      (alternate (second E)∪legs (first E))∪remainder E := by
  change range (fun w : Circle => slide E oneTime
      (retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)))=_
  -- Use the actual image formula rather than any diagrammatic splice.
  have he : range (fun w : Circle => slide E oneTime
      (retainedClass E.D (.inr 1) (by decide) (zeroDisk,w)))=
      slide E oneTime '' lowerCore E := by
    unfold lowerCore
    rw [← Set.range_comp]
    rfl
  exact he.trans (slide_core E)

theorem output_blue (u : Torus) :
    (output E).tube ⟨.inl (),by decide⟩ u=retainedClass E.D (.inl ()) (by decide) u :=
  slide_blue_fixed E oneTime u

theorem output_red (u : Torus) :
    (output E).tube ⟨.inr 2,by decide⟩ u=retainedClass E.D (.inr 2) (by decide) u :=
  slide_red_fixed E oneTime u

#print axioms first_right
#print axioms exterior_source
#print axioms first_blue_fixed
#print axioms first_red_fixed
#print axioms second_retained_fixed
#print axioms first_remainder_fixed
#print axioms second_remainder_fixed
#print axioms exterior_collar_disjoint
#print axioms common_value
#print axioms common_side
#print axioms collar_ray
#print axioms leg_fixed
#print axioms second_legs_fixed
#print axioms slide_joint
#print axioms slide_core
#print axioms sourceFillingTransport
#print axioms output_lower
#print axioms output_blue
#print axioms output_red
end KnotGeometry.BlueTwoStageMotion
