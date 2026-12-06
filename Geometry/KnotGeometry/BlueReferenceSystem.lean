import KnotGeometry.LinkReferenceTubes
import KnotGeometry.BlueRoundCoordinates
import KnotGeometry.BlueZeroFilling
import KnotGeometry.PolygonSphereCharacter

/-! Simultaneous actual A reference tubes in the complement of the full
closed blue product tube. The retained components are exactly 0,1,3.
The separate integer midpoint witnesses are for their intrinsic
meridian tests; no framing is read off from a picture. -/
noncomputable section
namespace KnotGeometry.BlueReferenceSystem
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueRoundCoordinates SphericalRedTube StereographicExterior
open FramedTubes FramingCoordinates
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def idx (i : Fin 3) : Component panelA := ![upperIndex,lowerIndex,redIndex] i

theorem idx_injective : Function.Injective idx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
    have hh := congrArg Fin.val h
    norm_num [idx,upperIndex,lowerIndex,redIndex] at hh)

theorem idx_not_blue (i : Fin 3) : (idx i).val≠2 := by
  fin_cases i <;> decide +kernel

abbrev P (i : Fin 3) := panelA.get (idx i)

theorem goodFrames (i : Fin 3) : RectilinearFrames.check (P i)=true :=
  Figure2ReferenceTubes.framesA (idx i)

def frames (i : Fin 3) : MiterTube.Frames (P i) :=
  RectilinearFrames.frames _ (goodFrames i)

def testEdge (i : Fin 3) : Edge (P i).n :=
  match i with
  | 0 => ⟨0,by decide +kernel⟩
  | 1 => ⟨1,by decide +kernel⟩
  | 2 => ⟨1,by decide +kernel⟩

theorem horizontal_integer (i : Fin 3) :
    (RectilinearFrames.raw (P i) (testEdge i)).dy=0 ∧
    ((P i).at (next (testEdge i))).z=((P i).at (testEdge i)).z ∧
    (RectilinearFrames.raw (P i) (testEdge i)).a+
      (RectilinearFrames.raw (P i) (testEdge i)).b=0 := by
  fin_cases i <;> decide +kernel

theorem horizontal_real (i : Fin 3) :
    ((frames i).edge (testEdge i)).dy=0 ∧
    ((frames i).edge (testEdge i)).z1=((frames i).edge (testEdge i)).z0 ∧
    ((frames i).edge (testEdge i)).a+((frames i).edge (testEdge i)).b=0 := by
  obtain ⟨ha,hb,hc⟩ := horizontal_integer i
  constructor
  · change ((RectilinearFrames.raw (P i) (testEdge i)).dy:ℝ)=0
    exact_mod_cast ha
  constructor
  · change (((P i).at (next (testEdge i))).z:ℝ)=((P i).at (testEdge i)).z
    exact_mod_cast hb
  · change ((RectilinearFrames.raw (P i) (testEdge i)).a:ℝ)+
      (RectilinearFrames.raw (P i) (testEdge i)).b=0
    exact_mod_cast hc

theorem core_retained (i : Fin 3) (w : Circle) :
    blueSphere (LinkReferenceTubes.core idx i w)∈blueRetained := by
  refine ⟨_,⟨⟨idx i,(domainHomeo (P i).n).symm w⟩,idx_not_blue i,rfl⟩,rfl⟩

theorem strict_cap :
    ∃ R : Radii, ∀ i w, ‖(blueSphere (LinkReferenceTubes.core idx i w)).val.1‖<R.r := by
  obtain ⟨R,hR⟩ := blue_cap_exists
  let r := (R.r+1)/2
  have hr : 0<r := by dsimp [r]; linarith [R.r_pos]
  have hr' : r<1 := by dsimp [r]; linarith [R.r_lt]
  refine ⟨radii r hr hr',?_⟩
  intro i w
  have h := hR _ (core_retained i w)
  change ‖(blueSphere (LinkReferenceTubes.core idx i w)).val.1‖<r
  dsimp [r]
  linarith [R.r_lt]

theorem reference_inside :
    ∃ (R : Radii) (ρ : ℝ) (Q : FramedTubes R3 (Fin 3)), 0<ρ ∧
      (∀ i t,Q.tube i t=MiterTube.tube (frames i) ρ t) ∧
      (∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r) := by
  obtain ⟨R,hR⟩ := strict_cap
  let O : Set R3 := {p | ‖(blueSphere p).val.1‖<R.r}
  have ho : IsOpen O := isOpen_lt ((continuous_fst.comp
    (continuous_subtype_val.comp blueSphere_continuous)).norm) continuous_const
  obtain ⟨ρ,Q,hρ,hq,_,hO⟩ := LinkReferenceTubes.reference_system idx idx_injective
    panelA_realized.good goodFrames O ho hR
  exact ⟨R,ρ,Q,hρ,hq,hO⟩

theorem blue_closed_first_ge (R : Radii) (x : Torus) :
    R.r≤‖((productTube R).tube () x).val.1‖ := by
  change R.r≤‖(tubeMap R x).val.1‖
  have h := (tubeMap R x).property
  unfold sumSq at h
  rw [tube_second_norm] at h
  have hx : ‖x.1.val‖≤1 := diskNorm x.1
  have hs : R.s*‖x.1.val‖≤R.s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx R.s_pos.le
  by_contra! hn
  have ha := mul_pos (sub_pos.mpr hn)
    (add_pos_of_pos_of_nonneg R.r_pos (norm_nonneg (tubeMap R x).val.1))
  have hb := mul_nonneg (sub_nonneg.mpr hs)
    (add_nonneg R.s_pos.le (mul_nonneg R.s_pos.le (norm_nonneg x.1.val)))
  nlinarith [R.sum_sq]

variable (R : Radii) (Q : FramedTubes R3 (Fin 3))
variable (hQ : ∀ i t,‖(blueSphere (Q.tube i t)).val.1‖<R.r)

def system : FramedTubes Sphere3 (Unit ⊕ Fin 3) where
  tube := Sum.elim (fun _ => (productTube R).tube ()) (fun i => blueSphere ∘ Q.tube i)
  continuous_tube := by
    intro i
    cases i with
    | inl i => exact (productTube R).continuous_tube ()
    | inr i => exact blueSphere_continuous.comp (Q.continuous_tube i)
  injective_tube := by
    intro i
    cases i with
    | inl i => exact (productTube R).injective_tube ()
    | inr i => exact blueSphere_injective.comp (Q.injective_tube i)
  component_of_eq := by
    intro i j x y he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
      | inr j =>
        exfalso
        change (productTube R).tube () x=blueSphere (Q.tube j y) at he
        have h := blue_closed_first_ge R x
        rw [he] at h
        exact (not_le_of_gt (hQ j y)) h
    | inr i =>
      cases j with
      | inl j =>
        exfalso
        change blueSphere (Q.tube i x)=(productTube R).tube () y at he
        have h := blue_closed_first_ge R y
        rw [← he] at h
        exact (not_le_of_gt (hQ i x)) h
      | inr j =>
        exact congrArg Sum.inr (Q.component_of_eq (blueSphere_injective he))
  interior_open := by
    intro i
    cases i with
    | inl i => exact (productTube R).interior_open ()
    | inr i =>
      change IsOpen ((blueSphere ∘ Q.tube i) '' tubeInterior)
      rw [Set.image_comp]
      exact PolygonSphereCharacter.embed_openMap blueChart _ (Q.interior_open i)

theorem system_blue (t : Torus) :
    (system R Q hQ).tube (.inl ()) t=(productTube R).tube () t := rfl

theorem system_retained (i : Fin 3) (t : Torus) :
    (system R Q hQ).tube (.inr i) t=blueSphere (Q.tube i t) := rfl

theorem actual_reference :
    ∃ (R : Radii) (ρ : ℝ) (L : FramedTubes Sphere3 (Unit ⊕ Fin 3)), 0<ρ ∧
      (∀ t,L.tube (.inl ()) t=(productTube R).tube () t) ∧
      (∀ i t,L.tube (.inr i) t=blueSphere (MiterTube.tube (frames i) ρ t)) := by
  obtain ⟨R,ρ,Q,hρ,hq,hQ⟩ := reference_inside
  refine ⟨R,ρ,system R Q hQ,hρ,system_blue R Q hQ,?_⟩
  intro i t
  rw [system_retained,hq]

#print axioms idx_injective
#print axioms idx_not_blue
#print axioms horizontal_integer
#print axioms horizontal_real
#print axioms core_retained
#print axioms strict_cap
#print axioms reference_inside
#print axioms blue_closed_first_ge
#print axioms system
#print axioms system_blue
#print axioms system_retained
#print axioms actual_reference
end KnotGeometry.BlueReferenceSystem
