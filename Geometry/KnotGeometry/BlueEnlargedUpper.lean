import KnotGeometry.BlueActualDetour
import KnotGeometry.CoreTubeFilling
import KnotGeometry.LocalTubeCancellation

/-! Choose the actual preferred A detour system so that its upper
tube has a larger, still embedded and disjoint, concentric extension.
The same globally supported normalization is used on both radii,
so the smaller tube is literally the scaled core of the larger one. -/
noncomputable section
namespace KnotGeometry.BlueEnlargedUpper
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open IntrinsicFraming BlueReferenceSystem BluePreferredSystem
open BlueRoundCoordinates SphericalRedTube Figure2Realizations
open BlueActualDetour
open MiterTube (tube)
open CoreTubeFilling
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

structure Enlarged where
  D : Data
  big : FramedTubes R3 (Fin 3)
  reference_big : ∀ i t,big.tube i t=MiterTube.tube (frames i) (2*D.ρ) t
  cap_big : ∀ i t,‖(blueSphere (big.tube i t)).val.1‖<D.R.r

theorem enlarged_exists : Nonempty Enlarged := by
  classical
  obtain ⟨R,hR,hBand⟩ := BlueBandAvoidance.cap_with_band
  obtain ⟨d,hd,hd',havoid⟩ := BlueBandAvoidance.all_edge_bounds
  obtain ⟨b,hb,hbnd⟩ := BlueBandAvoidance.band_cap_bound R hBand
  obtain ⟨e,he,hs⟩ := LinkReferenceTubes.system_radius idx idx_injective
    panelA_realized.good goodFrames
  let O : Set R3 := {p | ‖(blueSphere p).val.1‖<R.r}
  have ho : IsOpen O := isOpen_lt ((continuous_fst.comp
    (continuous_subtype_val.comp blueSphere_continuous)).norm) continuous_const
  choose f hf hfit using LinkReferenceTubes.open_bound idx goodFrames O ho hR
  obtain ⟨a,ha,haa⟩ := LinkReferenceTubes.finite_radius f hf
  let q := min d (min b (min e a))
  have hqpos : 0<q := lt_min hd (lt_min hb (lt_min he ha))
  let ρ := q/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hqρ : ρ≤q := by dsimp [ρ]; linarith
  have h2 : 2*ρ=q := by dsimp [ρ]; ring
  have hqd : q≤d := min_le_left _ _
  have hqb : q≤b := (min_le_right _ _).trans (min_le_left _ _)
  have hqe : q≤e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqa : q≤a := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
  exact ⟨⟨D,Qbig,fun _ _ => rfl,hbig⟩⟩

def halfMap : Torus → Torus := coreMap (1/2) (by norm_num) (by norm_num)

theorem half_coordinates (t : Torus) :
    (halfMap t).1.val=(1/2:ℝ) • t.1.val ∧ (halfMap t).2=t.2 := ⟨rfl,rfl⟩

theorem adjust_half (n : ℤ) (t : Torus) :
    adjust n (halfMap t)=halfMap (adjust n t) := by
  apply Prod.ext
  · apply Subtype.ext
    unfold adjust
    change ((t.2^n:Circle):ℂ)*
      ((GlobalFraming.unitExp (RelativePreferredFraming.correction n 1 2 t.2):ℂ)*
        ((1/2:ℝ) • t.1.val))=
      (1/2:ℝ) • (((t.2^n:Circle):ℂ)*
        ((GlobalFraming.unitExp (RelativePreferredFraming.correction n 1 2 t.2):ℂ)*t.1.val))
    rw [Complex.real_smul,Complex.real_smul]
    ring
  · rfl

theorem tube_half {P : Polygon} (F : MiterTube.Frames P) (ρ : ℝ) (t : Torus) :
    MiterTube.tube F (2*ρ) (halfMap t)=MiterTube.tube F ρ t := by
  unfold MiterTube.tube MiterTube.spatial
  change _ = _
  rw [(half_coordinates t).1,(half_coordinates t).2,Complex.smul_re,Complex.smul_im]
  simp only [smul_eq_mul]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

variable (E : Enlarged)

def bigSystem : FramedTubes Sphere3 Components :=
  normalized (system E.D.R E.big E.cap_big) E.D.n

def bigUpper : FramedTubes Sphere3 Unit := single (bigSystem E) (.inr 0)

theorem small_big (i : Fin 3) (t : Torus) :
    (actual E.D).tube (.inr i) t=(bigSystem E).tube (.inr i) (halfMap t) := by
  change blueSphere (E.D.Q.tube i (adjust (E.D.n (.inr i)) t))=
    blueSphere (E.big.tube i (adjust (E.D.n (.inr i)) (halfMap t)))
  rw [adjust_half,E.D.reference,E.reference_big,tube_half]

theorem blue_same (t : Torus) :
    (actual E.D).tube (.inl ()) t=(bigSystem E).tube (.inl ()) t := rfl

theorem big_avoids_blue (t u : Torus) :
    (bigUpper E).tube () t≠(actual E.D).tube (.inl ()) u := by
  intro h
  rw [blue_same] at h
  have he : (Sum.inr 0 : Components)=Sum.inl () :=
    (bigSystem E).component_of_eq h
  cases he

theorem big_avoids_other (i : Fin 3) (hi : i≠0) (t u : Torus) :
    (bigUpper E).tube () t≠(actual E.D).tube (.inr i) u := by
  intro h
  rw [small_big] at h
  have he : (Sum.inr 0 : Components)=Sum.inr i :=
    (bigSystem E).component_of_eq h
  exact hi (Sum.inr.inj he).symm

theorem big_inside (i : Unit) (t : Torus) :
    (coreTube (1/2) (by norm_num) (by norm_num)).tube i t∈tubeInterior := by
  cases i
  change ‖(scaledDisk (1/2) (by norm_num) (by norm_num) t.1).val‖<1
  rw [scaledDisk_norm]
  linarith [diskNorm t.1]

/-- The actual preferred upper tube is exactly the smaller concentric
core tube, with the same peripheral parametrization, of the larger
actual tube. -/
theorem nested_eq :
    LocalTubeCancellation.nestedTube (bigUpper E)
      (coreTube (1/2) (by norm_num) (by norm_num)) big_inside=upper E.D := by
  apply tubes_eq_of_map
  funext i t
  cases i
  exact (small_big E 0 t).symm

#print axioms enlarged_exists
#print axioms adjust_half
#print axioms tube_half
#print axioms small_big
#print axioms blue_same
#print axioms big_avoids_blue
#print axioms big_avoids_other
#print axioms nested_eq
end KnotGeometry.BlueEnlargedUpper
