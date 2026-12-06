import KnotGeometry.CompactBlackCharacter
import KnotGeometry.BlackMeridianBoundary
import KnotGeometry.FramingOrientation
import KnotGeometry.SourceCheckerMatch

/-! The two characters on the actual source exterior and its embedded
surviving tube. Only the reciprocal red-core phase formula is supplied
as a hypothesis; normalization, restriction to the cut exterior, the
red seam, and consistent orientation reversal are proved here. -/
noncomputable section
namespace KnotGeometry.ActualSourceFraming
open Set PolygonCycle PolygonRealization MiterTube RectilinearFrames
open RedExteriorIdentification BlackSourceTube StereographicExterior SphericalRedTube
open CompactBlackCharacter FramingCoordinates FramedTubes GlobalFraming BoundaryDegree
open GraphMeridian (BlackDomain blackIndex blackLoop)
open FramingOrientation

def redPoint (w : Circle) : SComp :=
  ⟨⟨(w.val,0),by simp [sumSq,circleNorm]⟩,by
    rintro ⟨p,hp⟩
    exact blackSphere_avoids p (congrArg (fun z : Sphere3 => z.val.2) hp)⟩

/-- Strict cap containment of the actual black core suffices for a
whole embedded reference tube, for the *given* radius of the red
checker match. -/
theorem tube_for_cap (R : Radii)
    (h0 : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧
      (∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r) ∧
      Function.Injective (MiterTube.tube blackFrames ρ) ∧
      IsOpen (sourceTube ρ '' tubeInterior) := by
  let B : Set (ℝ × Torus) := {x | R.r≤‖(sourceTube x.1 x.2).val.1‖}
  have hB : IsClosed B := isClosed_le continuous_const
    ((continuous_fst.comp (continuous_subtype_val.comp sourceTube_joint)).norm)
  have hz : ∀ x : Torus,(0,x)∉B := by
    intro x h
    change R.r≤‖(sourceTube 0 x).val.1‖ at h
    rw [sourceTube_zero] at h
    exact (not_le_of_gt (h0 _)) h
  obtain ⟨ε,hε,he⟩ := small_parameter B hB hz
  obtain ⟨ρ0,hρ0,hρ0',ht⟩ := black_reference_tube
  let ρ := min ρ0 (ε/2)
  have hp : 0<ρ := lt_min hρ0 (by positivity)
  have hb : ρ≤ρ0 := min_le_left _ _
  have hs : ρ<ε := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ,hp,hb.trans_lt hρ0',?_,(ht ρ hp hb).1,?_⟩
  · intro x
    have hh := he ρ (by rw [abs_of_pos hp]; exact hs) x
    exact lt_of_not_ge hh
  · change IsOpen ((sourceSphere ∘ MiterTube.tube blackFrames ρ) '' tubeInterior)
    rw [Set.image_comp]
    exact sourceSphere_openMap _ (ht ρ hp hb).2

structure Data (R : Radii) where
  ρ : ℝ
  pos : 0<ρ
  lt_one : ρ<1
  bound : ∀ x : Torus, ‖(sourceTube ρ x).val.1‖<R.r
  inj : Function.Injective (MiterTube.tube blackFrames ρ)
  open_interior : IsOpen (sourceTube ρ '' tubeInterior)

theorem data_exists (R : Radii) (h0 : ∀ p : BlackDomain, ‖(blackSphere p).val.1‖<R.r) :
    Nonempty (Data R) := by
  obtain ⟨ρ,hp,hl,hb,hi,ho⟩ := tube_for_cap R h0
  exact ⟨⟨ρ,hp,hl,hb,hi,ho⟩⟩

variable {R : Radii} (D : Data R)

def T : Torus → Torus := exteriorTube R D.ρ D.bound
theorem T_continuous : Continuous (T D) := exteriorTube_continuous R D.ρ D.bound
theorem T_injective : Function.Injective (T D) :=
  exteriorTube_injective R D.ρ D.bound (sourceSphere_injective.comp D.inj)
theorem T_open : IsOpen (T D '' tubeInterior) :=
  exteriorTube_interior_open R D.ρ D.bound D.open_interior

def U : Set Torus := T D '' tubeInterior

theorem T_first_lt (x : Torus) : ‖(T D x).1.val‖<1 := by
  change ‖R.r⁻¹ • (sourceTube D.ρ x).val.1‖<1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr R.r_pos.le),← div_eq_inv_mul]
  exact (div_lt_one R.r_pos).2 (D.bound x)

theorem red_avoids (b : Boundary) : meridional b∉U D := by
  rintro ⟨x,_,hx⟩
  have h := T_first_lt D x
  rw [hx] at h
  change ‖b.2.val‖<1 at h
  rw [circleNorm] at h
  exact (lt_irrefl _) h

def rawBoundary (b : Boundary) : Cut (U D) :=
  ⟨T D (fillingInclusion b),by
    rintro ⟨x,hx,he⟩
    have h := T_injective D he
    rw [h] at hx
    change ‖b.1.val‖<1 at hx
    rw [circleNorm] at hx
    exact (lt_irrefl _) hx⟩

theorem rawBoundary_continuous : Continuous (rawBoundary D) :=
  ((T_continuous D).comp fillingInclusion_continuous).subtype_mk _

/-- Inclusion of the actual cut exterior into the compactified black
complement. The removed set contains every point of the black core. -/
def cutComp (x : Cut (U D)) : SComp :=
  ⟨((plusExterior R).symm x.val).val,by
    rintro ⟨p,hp⟩
    have h : sourceTube D.ρ (zeroDisk,domainHomeo _ p)=((plusExterior R).symm x.val).val := by
      rw [sourceTube_core,Homeomorph.symm_apply_apply,hp]
    have he : T D (zeroDisk,domainHomeo _ p)=x.val := by
      unfold T exteriorTube
      calc
        _ = plusExterior R ((plusExterior R).symm x.val) :=
          congrArg (plusExterior R) (Subtype.ext h)
        _ = _ := (plusExterior R).apply_symm_apply x.val
    exact x.property ⟨(zeroDisk,domainHomeo _ p),by
      change ‖(0:ℂ)‖<1
      norm_num,he⟩⟩

theorem cutComp_continuous : Continuous (cutComp D) :=
  (continuous_subtype_val.comp ((plusExterior R).symm.continuous.comp continuous_subtype_val)).subtype_mk _

def rawCharacter : Cut (U D) → Circle := extended ∘ cutComp D
theorem rawCharacter_continuous : Continuous (rawCharacter D) :=
  extended_continuous.comp (cutComp_continuous D)

theorem raw_black (b : Boundary) :
    rawCharacter D (rawBoundary D b)=BlackMeridianBoundary.boundaryCharacter D.ρ D.inj b := by
  have he : cutComp D (rawBoundary D b)=sourceComp (BlackMeridianBoundary.blackBoundary D.ρ D.inj b) := by
    apply Subtype.ext
    change ((plusExterior R).symm (exteriorTube R D.ρ D.bound (fillingInclusion b))).val=_
    unfold exteriorTube
    rw [Homeomorph.symm_apply_apply]
    rfl
  change extended (cutComp D (rawBoundary D b))=_
  rw [he,extended_source]
  rfl

theorem raw_red_angle : Nonempty (BoundaryCharacter (redAngle ∘ rawBoundary D) 0 (-1)) :=
  TubeBoundaryCharacter.red_on_source_tube R (core_bound R D.ρ D.bound) (T D)
    (T_continuous D) (exteriorTube_core R D.ρ D.bound)

/-- Entire red product tube lies outside the strict black cap.
This provides the meridional-zero extension, not just a loop comparison. -/
theorem red_first_ge (x : Torus) : R.r≤‖(tubeMap R x).val.1‖ := by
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

def redComp (x : Torus) : SComp :=
  ⟨tubeMap R x,by
    rintro ⟨p,hp⟩
    have h := D.bound (zeroDisk,domainHomeo _ p)
    rw [sourceTube_core,Homeomorph.symm_apply_apply,hp] at h
    exact (not_lt_of_ge (red_first_ge x)) h⟩

theorem redComp_continuous : Continuous (redComp D) :=
  (tube_continuous R).subtype_mk _

theorem redComp_core (w : Circle) : redComp D (zeroDisk,w)=redPoint w := by
  apply Subtype.ext
  apply Subtype.ext
  change (normalRadius R.s (0:ℂ) • w.val,R.s • (0:ℂ))=(w.val,0)
  simp [normalRadius]

theorem redComp_boundary (b : Boundary) :
    cutComp D (oldRedCut (U D) (red_avoids D) b)=redComp D (fillingInclusion b) := by
  apply Subtype.ext
  let p : Exterior (plusTube R) :=
    ⟨tubeMap R (fillingInclusion b),by
      apply (plus_exterior_criterion R _).mpr
      change ‖normalRadius R.s b.1.val • b.2.val‖≤R.r
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤normalRadius R.s b.1.val from (normalRadius_pos R.s_pos R.s_lt (asDisk b.1)).le),
        circleNorm,mul_one,boundary_radius]⟩
  have hp : plusExterior R p=meridional b := by
    apply cap_boundary R _ b.1 b.2
    exact tube_boundary R b.1 b.2
  change ((plusExterior R).symm (meridional b)).val=p.val
  rw [← hp,Homeomorph.symm_apply_apply]

theorem raw_red (a : Circle → ℝ) (ha : Continuous a)
    (h : ∀ w,extended (redPoint w)=w*unitExp (a w)) :
    Nonempty (BoundaryCharacter (rawCharacter D ∘ oldRedCut (U D) (red_avoids D)) 0 1) := by
  let F : Torus → Circle := extended ∘ redComp D
  have hF : Continuous F := extended_continuous.comp (redComp_continuous D)
  obtain ⟨c,hc,he⟩ := TubeBoundaryCharacter.tube_core_correction F hF
  refine ⟨{ correction := fun b => a b.2+c (fillingInclusion b)
            continuous_correction := (ha.comp continuous_snd).add (hc.comp fillingInclusion_continuous)
            formula := ?_ }⟩
  intro b
  change extended (cutComp D (oldRedCut (U D) (red_avoids D) b)) =
    b.1^(0:ℤ)*b.2^(1:ℤ)*unitExp (a b.2+c (fillingInclusion b))
  rw [redComp_boundary]
  change F (fillingInclusion b)=_
  rw [he]
  change extended (redComp D (zeroDisk,b.2))*unitExp (c (fillingInclusion b))=_
  rw [redComp_core,h,zpow_zero,zpow_one,one_mul,unitExp_add,mul_assoc]

def normalizedCharacter : Cut (U D) → Circle := fun x => (rawCharacter D x)⁻¹
theorem normalizedCharacter_continuous : Continuous (normalizedCharacter D) :=
  (rawCharacter_continuous D).inv

def normalizedBoundary (l : ℤ) : Boundary → Cut (U D) :=
  rawBoundary D ∘ angularReframe (-l) ∘ reverseAngular

theorem normalizedBoundary_continuous (l : ℤ) : Continuous (normalizedBoundary D l) :=
  (rawBoundary_continuous D).comp ((angularReframe_continuous (-l)).comp reverseAngular_continuous)

theorem normalized_black :
    ∃ l : ℤ, Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0) := by
  obtain ⟨l,⟨c⟩⟩ := BlackMeridianBoundary.black_boundary_degrees D.ρ D.pos D.inj
  have he : rawCharacter D ∘ rawBoundary D=BlackMeridianBoundary.boundaryCharacter D.ρ D.inj :=
    funext (raw_black D)
  rw [← he] at c
  obtain ⟨d⟩ := normalize_longitude c
  refine ⟨l,?_⟩
  exact normalized_reverse d

theorem normalized_red_angle (l : ℤ) :
    Nonempty (BoundaryCharacter (redAngle ∘ normalizedBoundary D l) 0 (-1)) := by
  obtain ⟨c⟩ := raw_red_angle D
  have c' := reframeCharacter c (-l)
  have d : BoundaryCharacter ((redAngle ∘ rawBoundary D) ∘ angularReframe (-l)) 0 (-1) := by
    simpa using c'
  exact other_character_reverse d

theorem normalized_red (a : Circle → ℝ) (ha : Continuous a)
    (h : ∀ w,extended (redPoint w)=w*unitExp (a w)) :
    Nonempty (BoundaryCharacter (normalizedCharacter D ∘ oldRedCut (U D) (red_avoids D)) 0 (-1)) := by
  obtain ⟨c⟩ := raw_red D a ha h
  exact ⟨by simpa only [neg_zero] using invertCharacter c⟩

/-- On the actual disjoint cut exterior, all three character inputs
to global framing transport follow from the sole reciprocal core
phase formula. No geometric framing input is assumed. -/
theorem normalized_inputs (a : Circle → ℝ) (ha : Continuous a)
    (h : ∀ w,extended (redPoint w)=w*unitExp (a w)) :
    ∃ l : ℤ,
      Nonempty (BoundaryCharacter (normalizedCharacter D ∘ oldRedCut (U D) (red_avoids D)) 0 (-1)) ∧
      Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0) ∧
      Nonempty (BoundaryCharacter (redAngle ∘ normalizedBoundary D l) 0 (-1)) := by
  obtain ⟨l,hb⟩ := normalized_black D
  exact ⟨l,normalized_red D a ha h,hb,normalized_red_angle D l⟩

#print axioms tube_for_cap
#print axioms data_exists
#print axioms cutComp
#print axioms raw_black
#print axioms raw_red_angle
#print axioms redComp_boundary
#print axioms raw_red
#print axioms normalized_inputs
end KnotGeometry.ActualSourceFraming
