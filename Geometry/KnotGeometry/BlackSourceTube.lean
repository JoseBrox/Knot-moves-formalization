import KnotGeometry.RectilinearFrames
import KnotGeometry.RedExteriorIdentification
import KnotGeometry.TubeBoundaryCharacter

/-!
The actual surviving black core admits a parametrized embedded reference
tube disjoint from the spherical red tube. Compactness supplies a
uniform radius bound on the entire product tube, not merely its core.
Its red-angle boundary character is then obtained from the independently
computed source winding. Preferred-longitude normalization is a separate
problem requiring the reciprocal black meridional character.
-/
noncomputable section
namespace KnotGeometry.BlackSourceTube
open Set PolygonCycle PolygonRealization MiterTube RectilinearFrames
open RedExteriorIdentification StereographicExterior SphericalRedTube
open GraphMeridian (blackIndex BlackDomain blackLoop)
open Figure2Realizations FramingCoordinates FramedTubes GlobalFraming

theorem sourceSphere_openMap : IsOpenMap sourceSphere := by
  have ho : IsOpen {p : Sphere3 | p.val ≠ ((0,1) : ℂ × ℂ)} :=
    (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl
  have hs : IsOpenMap (Subtype.val : Punctured → Sphere3) := ho.isOpenMap_subtype_val
  exact hs.comp (stereo.isOpenMap.comp RedRoundCoordinates.redChart.isOpenMap)

def sourceTube (ρ : ℝ) (x : Torus) : Sphere3 :=
  sourceSphere (MiterTube.tube blackFrames ρ x)

theorem sourceTube_joint : Continuous (fun x : ℝ × Torus => sourceTube x.1 x.2) :=
  sourceSphere_continuous.comp (MiterTube.tube_joint blackFrames)

theorem sourceTube_continuous (ρ : ℝ) : Continuous (sourceTube ρ) :=
  sourceSphere_continuous.comp (MiterTube.tube_continuous blackFrames ρ)

theorem sourceTube_zero (x : Torus) :
    sourceTube 0 x=blackSphere ((domainHomeo (panelC.get blackIndex).n).symm x.2) := by
  unfold sourceTube MiterTube.tube
  rw [spatial_zero]
  rfl

theorem sourceTube_core (ρ : ℝ) (w : Circle) :
    sourceTube ρ (zeroDisk,w)=blackSphere ((domainHomeo (panelC.get blackIndex).n).symm w) := by
  unfold sourceTube
  rw [MiterTube.tube_core]
  rfl

/-- All points of an actual small black tube lie strictly inside the
red exterior cap. This leaves its attaching boundary disjoint from red. -/
theorem disjoint_tube_exists :
    ∃ (R : Radii) (ρ : ℝ), 0<ρ ∧ ρ<1 ∧
      (∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) ∧
      Function.Injective (sourceTube ρ) ∧ IsOpen (sourceTube ρ '' tubeInterior) := by
  obtain ⟨R0,h0⟩ := source_cap_exists
  let r := (1+R0.r)/2
  have hr : 0<r := by unfold r; linarith [R0.r_pos]
  have hr' : r<1 := by unfold r; linarith [R0.r_lt]
  let R := radii r hr hr'
  have hmargin : R0.r<R.r := by change R0.r<r; unfold r; linarith [R0.r_lt]
  let B : Set (ℝ × Torus) := {x | R.r≤‖(sourceTube x.1 x.2).val.1‖}
  have hB : IsClosed B := isClosed_le continuous_const
    ((continuous_fst.comp (continuous_subtype_val.comp sourceTube_joint)).norm)
  have hz : ∀ x : Torus,(0,x)∉B := by
    intro x h
    change R.r≤‖(sourceTube 0 x).val.1‖ at h
    rw [sourceTube_zero] at h
    exact (not_le_of_gt ((h0 _).trans_lt hmargin)) h
  obtain ⟨ε,hε,he⟩ := small_parameter B hB hz
  obtain ⟨ρ0,hρ0,hρ0',ht⟩ := black_reference_tube
  let ρ := min ρ0 (ε/2)
  have hp : 0<ρ := lt_min hρ0 (by positivity)
  have hb : ρ≤ρ0 := min_le_left _ _
  have hs : ρ<ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨R,ρ,hp,hb.trans_lt hρ0',?_,?_,?_⟩
  · intro x
    have hh := he ρ (by rw [abs_of_pos hp]; exact hs) x
    exact lt_of_not_ge hh
  · exact sourceSphere_injective.comp (ht ρ hp hb).1
  · change IsOpen ((sourceSphere ∘ MiterTube.tube blackFrames ρ) '' tubeInterior)
    rw [Set.image_comp]
    exact sourceSphere_openMap _ (ht ρ hp hb).2

def exteriorTube (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) (x : Torus) : Torus :=
  plusExterior R ⟨sourceTube ρ x,(plus_exterior_criterion R (sourceTube ρ x)).mpr (h x).le⟩

theorem exteriorTube_continuous (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) :
    Continuous (exteriorTube R ρ h) :=
  (plusExterior R).continuous.comp ((sourceTube_continuous ρ).subtype_mk _)

theorem exteriorTube_injective (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r)
    (hi : Function.Injective (sourceTube ρ)) :
    Function.Injective (exteriorTube R ρ h) := by
  intro x y he
  exact hi (congrArg (fun p : Exterior (plusTube R) => p.val) ((plusExterior R).injective he))

theorem exteriorTube_interior_open (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r)
    (ho : IsOpen (sourceTube ρ '' tubeInterior)) :
    IsOpen (exteriorTube R ρ h '' tubeInterior) := by
  let f : Torus → Exterior (plusTube R) := fun x =>
    ⟨sourceTube ρ x,(plus_exterior_criterion R (sourceTube ρ x)).mpr (h x).le⟩
  have he : f '' tubeInterior = Subtype.val ⁻¹' (sourceTube ρ '' tubeInterior) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,Subtype.ext he⟩
  change IsOpen (((plusExterior R) ∘ f) '' tubeInterior)
  rw [Set.image_comp,he]
  exact (plusExterior R).isOpenMap _ (ho.preimage continuous_subtype_val)

theorem core_bound (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) (p : BlackDomain) :
    ‖(blackSphere p).val.1‖≤R.r := by
  have hh := h (zeroDisk,domainHomeo _ p)
  rw [sourceTube_core,Homeomorph.symm_apply_apply] at hh
  exact hh.le

theorem exteriorTube_core (R : Radii) (ρ : ℝ)
    (h : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) (t : ℝ) :
    exteriorTube R ρ h (zeroDisk,Circle.exp (2*Real.pi*t)) =
      blackInTorus R (core_bound R ρ h) (blackLoop t) := by
  apply congrArg (plusExterior R)
  apply Subtype.ext
  exact sourceTube_core ρ _

/-- The red angle has meridional exponent zero and longitudinal
exponent -1 on the actual embedded black reference tube. -/
theorem actual_black_red_character :
    ∃ R : Radii, ∃ T : Torus → Torus, ∃ h : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖≤R.r,
      Continuous T ∧ Function.Injective T ∧ IsOpen (T '' tubeInterior) ∧
      (∀ t : ℝ, T (zeroDisk,Circle.exp (2*Real.pi*t))=blackInTorus R h (blackLoop t)) ∧
      Nonempty (BoundaryCharacter (fun b => (T (fillingInclusion b)).2) 0 (-1)) := by
  obtain ⟨R,ρ,_,_,h,hi,ho⟩ := disjoint_tube_exists
  let T := exteriorTube R ρ h
  have hc : Continuous T := exteriorTube_continuous R ρ h
  have hcore := exteriorTube_core R ρ h
  exact ⟨R,T,core_bound R ρ h,hc,exteriorTube_injective R ρ h hi,
    exteriorTube_interior_open R ρ h ho,hcore,
    TubeBoundaryCharacter.red_on_source_tube R (core_bound R ρ h) T hc hcore⟩

#print axioms sourceSphere_openMap
#print axioms sourceTube_joint
#print axioms disjoint_tube_exists
#print axioms exteriorTube_injective
#print axioms exteriorTube_interior_open
#print axioms exteriorTube_core
#print axioms actual_black_red_character
end KnotGeometry.BlackSourceTube
