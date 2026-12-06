import KnotGeometry.BlueReferenceSystem
import KnotGeometry.PolygonPreferredFraming
import KnotGeometry.RelativePreferredFraming
import KnotGeometry.BlueSourceBand

/-! Intrinsic framing normalization of the whole realized A source.
The upper attaching longitude arc is unchanged by the integer correction.
This does not yet construct the relative detour disk in the filled
upper tube or identify the resulting slide with panel B. -/
noncomputable section
namespace KnotGeometry.BluePreferredSystem
open Set PolygonCycle PolygonRealization Figure2Realizations
open FramedTubes FramingCoordinates IntrinsicFraming
open BlueReferenceSystem BlueRoundCoordinates SphericalRedTube
open RelativePreferredFraming SolidTorusExtension
open MiterTube
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

variable {X I : Type*} [TopologicalSpace X]

def single (L : FramedTubes X I) (i : I) : FramedTubes X Unit where
  tube := fun _ => L.tube i
  continuous_tube := fun _ => L.continuous_tube i
  injective_tube := fun _ => L.injective_tube i
  component_of_eq := fun _ => Subsingleton.elim _ _
  interior_open := fun _ => L.interior_open i

def adjust (n : ℤ) : Torus ≃ₜ Torus :=
  (RelativePreferredFraming.phase (correction n 1 2)
    (correction_continuous n 1 2 (by norm_num) (by norm_num) (by norm_num))).trans (rotation n)

theorem adjust_interior (n : ℤ) : adjust n '' tubeInterior=tubeInterior := by
  change (rotation n ∘ RelativePreferredFraming.phase (correction n 1 2) _) '' tubeInterior=_
  rw [Set.image_comp,phase_interior,rotation_interior]

def normalized (L : FramedTubes X I) (n : I → ℤ) : FramedTubes X I where
  tube := fun i => L.tube i ∘ adjust (n i)
  continuous_tube := fun i => (L.continuous_tube i).comp (adjust (n i)).continuous
  injective_tube := fun i => (L.injective_tube i).comp (adjust (n i)).injective
  component_of_eq := fun h => L.component_of_eq h
  interior_open := by
    intro i
    change IsOpen ((L.tube i ∘ adjust (n i)) '' tubeInterior)
    rw [Set.image_comp,adjust_interior]
    exact L.interior_open i

theorem normalized_single (L : FramedTubes X I) (n : I → ℤ) (i : I) :
    single (normalized L n) i=
      localizedTube (n i) 1 2 (by norm_num) (by norm_num) (by norm_num) (single L i) := by
  apply tubes_eq_of_map
  rfl

theorem normalized_coefficient (L : FramedTubes X I) (n : I → ℤ)
    (i : I) (k : ℤ) (hk : HasCoefficient (single L i) k) :
    HasCoefficient (single (normalized L n) i) (k+n i) := by
  rw [normalized_single]
  exact localized_coefficient _ _ _ _ _ _ _ k hk

theorem normalized_core (L : FramedTubes X I) (n : I → ℤ) (i : I) (w : Circle) :
    (normalized L n).tube i (zeroDisk,w)=L.tube i (zeroDisk,w) := by
  change (single (normalized L n) i).tube () (zeroDisk,w)=_
  rw [normalized_single,localized_core]
  rfl

theorem normalized_fixed (L : FramedTubes X I) (n : I → ℤ) (i : I)
    (s : ℝ) (hs : s∈Ico (0:ℝ) 4) (ho : s≤1 ∨ 2≤s) (z : Disk) :
    (normalized L n).tube i (z,meridianParam (s:AddCircle (4:ℝ)))=
      L.tube i (z,meridianParam (s:AddCircle (4:ℝ))) := by
  change (single (normalized L n) i).tube () _=_
  rw [normalized_single]
  exact localized_fibre_fixed _ _ _ _ _ _ _ s hs ho z

theorem normalized_image (L : FramedTubes X I) (n : I → ℤ) (i : I) :
    range ((normalized L n).tube i)=range (L.tube i) := by
  change range (L.tube i ∘ adjust (n i))=_
  rw [Set.range_comp, (adjust (n i)).surjective.range_eq, Set.image_univ]

abbrev Components := Unit ⊕ Fin 3

def coefficients : Components → ℤ
  | .inl _ => 0
  | .inr i => if i=2 then 1 else 0

def upperEdge : Edge (BlueReferenceSystem.P 0).n := ⟨44,by decide +kernel⟩

def upperLongitude (v : Time) : Circle :=
  domainHomeo (BlueReferenceSystem.P 0).n (sample upperEdge (BlueSourceBand.upperTime v))

def upperArc (v : Time) : ℝ :=
  4*(1-timeCoord upperEdge (BlueSourceBand.upperTime v)/period (BlueReferenceSystem.P 0).n)

theorem upperArc_bounds (v : Time) : upperArc v∈Ico (0:ℝ) 4 ∧ upperArc v≤1 := by
  have ht := (BlueSourceBand.upperTime v).property
  have hperiod : (BlueReferenceSystem.P 0).n+1=46 := by decide +kernel
  have hp : period (BlueReferenceSystem.P 0).n=46 := by
    unfold period
    exact_mod_cast hperiod
  unfold upperArc timeCoord
  rw [hp]
  change (0≤4*(1-(44+(BlueSourceBand.upperTime v).val)/46) ∧
    4*(1-(44+(BlueSourceBand.upperTime v).val)/46)<4) ∧
      4*(1-(44+(BlueSourceBand.upperTime v).val)/46)≤1
  exact ⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,by linarith [ht.1]⟩

theorem upperLongitude_value (v : Time) :
    upperLongitude v=meridianParam (upperArc v:AddCircle (4:ℝ)) := by
  let n := (BlueReferenceSystem.P 0).n
  change AddCircle.homeomorphCircle (period_pos n).ne'
    (↑(timeCoord upperEdge (BlueSourceBand.upperTime v)):AddCircle (period n))=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    LocalizedSurgeryTwist.meridianParam_unit]
  change Circle.exp (2*Real.pi/period n*timeCoord upperEdge (BlueSourceBand.upperTime v))=
    (Circle.exp (Real.pi/2*upperArc v))⁻¹
  rw [← Circle.exp_neg]
  have he : -(Real.pi/2*upperArc v)=
    2*Real.pi/period n*timeCoord upperEdge (BlueSourceBand.upperTime v)-2*Real.pi := by
    unfold upperArc n
    ring
  rw [he,sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,Circle.exp_two_pi,inv_one,mul_one]

theorem upper_fixed (L : FramedTubes Sphere3 Components) (n : Components → ℤ)
    (v : Time) (z : Disk) :
    (normalized L n).tube (.inr 0) (z,upperLongitude v)=
      L.tube (.inr 0) (z,upperLongitude v) := by
  rw [upperLongitude_value]
  exact normalized_fixed L n _ _ (upperArc_bounds v).1
    (Or.inl (upperArc_bounds v).2) z

theorem actual_coefficients :
    ∃ (R : Radii) (ρ : ℝ) (L L' : FramedTubes Sphere3 Components), 0<ρ ∧
      (∀ t,L.tube (.inl ()) t=(productTube R).tube () t) ∧
      (∀ i t,L.tube (.inr i) t=blueSphere (tube (frames i) ρ t)) ∧
      (∀ i,HasCoefficient (single L' i) (coefficients i)) ∧
      (∀ i,range (L'.tube i)=range (L.tube i)) ∧
      (∀ i w,L'.tube i (zeroDisk,w)=L.tube i (zeroDisk,w)) ∧
      (∀ v z,L'.tube (.inr 0) (z,upperLongitude v)=L.tube (.inr 0) (z,upperLongitude v)) := by
  obtain ⟨R,ρ,Q,hρ,hq,hQ⟩ := reference_inside
  let L := system R Q hQ
  have hcoeff (i : Components) : ∃ k : ℤ, HasCoefficient (single L i) k := by
    cases i with
    | inl i =>
      cases i
      refine ⟨0,?_⟩
      have he : single L (.inl ())=productTube R := by
        apply tubes_eq_of_map
        rfl
      rw [he]
      exact BlueZeroFilling.zero_preferred R
    | inr i =>
      have he : Q.tube i=tube (frames i) ρ := funext (hq i)
      have hi : Function.Injective (tube (frames i) ρ) := by
        rw [← he]
        exact Q.injective_tube i
      have ho : IsOpen (tube (frames i) ρ '' tubeInterior) := by
        rw [← he]
        exact Q.interior_open i
      have hf : HorizontalMeridian.Flat (frames i) (testEdge i) := by
        obtain ⟨a,b,c⟩ := horizontal_real i
        exact ⟨a,b,c⟩
      have hp := LinkReferenceTubes.polygon_injective idx panelA_realized.good i
      obtain ⟨k,hk⟩ := PolygonPreferredFraming.reference_coefficient blueChart (frames i)
        ρ hi ho (testEdge i) hf hp hρ
      refine ⟨k,?_⟩
      have ht : single L (.inr i)=PolygonPreferredFraming.referenceTube blueChart
          (frames i) ρ hi ho := by
        apply tubes_eq_of_map
        funext u t
        change blueSphere (Q.tube i t)=blueSphere (tube (frames i) ρ t)
        rw [he]
      rwa [ht]
  choose k hk using hcoeff
  let n : Components → ℤ := fun i => coefficients i-k i
  refine ⟨R,ρ,L,normalized L n,hρ,system_blue R Q hQ,?_,?_,
    normalized_image L n,normalized_core L n,upper_fixed L n⟩
  · intro i t
    rw [system_retained,hq]
  · intro i
    have h := normalized_coefficient L n i (k i) (hk i)
    have he : k i+n i=coefficients i := by dsimp [n]; omega
    rwa [he] at h

#print axioms single
#print axioms normalized
#print axioms normalized_coefficient
#print axioms normalized_core
#print axioms normalized_fixed
#print axioms normalized_image
#print axioms upperArc_bounds
#print axioms upperLongitude_value
#print axioms upper_fixed
#print axioms actual_coefficients
end KnotGeometry.BluePreferredSystem
