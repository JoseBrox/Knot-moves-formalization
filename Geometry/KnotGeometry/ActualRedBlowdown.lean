import KnotGeometry.ActualRedReplacement
import KnotGeometry.ActualReciprocalDegree
import KnotGeometry.SourceBlackCoefficient

/-! The intrinsic numerical coefficient in the actual panel-C red
replacement, with the original normalized black tube and the
transported target tube. All geometric maps are the actual quotient
maps, and the reciprocal degree is supplied by the independent disk
circulation calculation. This is the central relative blow-down in
the realized m=0 source; matching the entire output diagram, the
other moves and the smooth all-integer theorem remains separate. -/
noncomputable section
namespace KnotGeometry.ActualRedBlowdown
open Set FramedTubes FramingCoordinates IntrinsicLongitude IntrinsicFraming
open GlobalFraming BoundaryDegree SourceBlackCoefficient SphericalRedTube
open ActualSourceFraming ActualRedPair ActualRedReplacement SourceCheckerMatch

theorem red_preferred (R : Radii) : HasCoefficient (productTube R) 0 := by
  let F : Exterior (productTube R) → Circle := fun p => (productExterior R p).2
  refine ⟨F,continuous_snd.comp (productExterior R).continuous,?_⟩
  refine ⟨⟨fun _ => 0,continuous_const,?_⟩⟩
  rintro ⟨u,v⟩
  change (productExterior R ((productTube R).originalAttach ((),(u,v)))).2 =
    u^(1:ℤ)*v^(0:ℤ)*unitExp 0
  rw [product_boundary_coordinates]
  simp [unitExp]

theorem red_coefficient (R : Radii) : HasCoefficient (plusTube R) 1 := by
  simpa only [plusTube,zero_add] using coefficient_reframe (productTube R) 0 1 (red_preferred R)

variable (N : Match) (D : Data N.R)

theorem pair_black (l : ℤ) (x : Torus) :
    (pair D l).tube (Sum.inr ()) x=(sourceBlack D l).tube () x := rfl
theorem pair_red (l : ℤ) (x : Torus) :
    (pair D l).tube (Sum.inl ()) x=(plusTube N.R).tube () x := rfl

theorem target_coefficient_unique (l f : ℤ)
    (h : HasCoefficient (targetTube N D l) (-1))
    (hf : HasCoefficient (targetTube N D l) f) : f=(-1) := by
  have hc := isCompact_range meridionalBidisk.continuous
  rw [meridionalBidisk.surjective.range_eq] at hc
  letI : CompactSpace BidiskBoundary := ⟨hc⟩
  exact coefficient_unique (targetTube N D l)
    ((restoredHomeo (targetTube N D l)).trans radialHomeo) f (-1) hf h

set_option maxHeartbeats 2000000 in
structure Blowdown (N : Match) where
  D : Data N.R
  l : ℤ
  red_plus : HasCoefficient (plusTube N.R) 1
  black_zero : HasCoefficient (sourceBlack D l) 0
  target_minus : HasCoefficient (targetTube N D l) (-1)
  target_zero : HasCoefficient (preferred (targetTube N D l) (-1)) 0
  black_map : ∀ x, (pair D l).tube (Sum.inr ()) x=(sourceBlack D l).tube () x
  red_map : ∀ x, (pair D l).tube (Sum.inl ()) x=(plusTube N.R).tube () x
  target_core : range (fun w : Circle => (preferred (targetTube N D l) (-1)).tube () (zeroDisk,w)) =
    leftEmbedding '' (inserted N∪remainder N)
  filling : Filled (pair D l) ≃ₜ Filled (reframe (preferred (targetTube N D l) (-1)) (fun _ => -1))

theorem actual_blowdown (N : Match) : Nonempty (Blowdown N) := by
  obtain ⟨D⟩ := data_exists N.R N.inside
  obtain ⟨a,ha,h⟩ := ActualReciprocalDegree.source_core_phase
  obtain ⟨l,hb,G,hG,c⟩ := actual_character_transport N D a ha h
  have ht : HasCoefficient (targetTube N D l) (-1) := ⟨G,hG,c⟩
  have hz : HasCoefficient (sourceBlack D l) 0 := source_coefficient_zero D l hb
  refine ⟨⟨D,l,red_coefficient N.R,hz,ht,preferred_zero _ _ ht,
    pair_black N D l,pair_red N D l,?_,?_⟩⟩
  · have he : (fun w : Circle => (preferred (targetTube N D l) (-1)).tube () (zeroDisk,w)) =
      (fun w : Circle => (targetTube N D l).tube () (zeroDisk,w)) :=
      funext (preferred_core (targetTube N D l) (-1))
    rw [he]
    exact target_core_range N D l
  · exact (sourceToTarget N D l).trans (coefficientSurgery (targetTube N D l) (-1))

theorem realized_red_blowdown : ∃ N : Match, Nonempty (Blowdown N) := by
  obtain ⟨N⟩ := match_exists
  exact ⟨N,actual_blowdown N⟩

#print axioms red_preferred
#print axioms red_coefficient
#print axioms pair_black
#print axioms pair_red
#print axioms target_coefficient_unique
#print axioms actual_blowdown
#print axioms realized_red_blowdown
end KnotGeometry.ActualRedBlowdown
