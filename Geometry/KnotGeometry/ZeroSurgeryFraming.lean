import KnotGeometry.CoreExteriorFraming
import KnotGeometry.CutRestore
import KnotGeometry.StagedTubeSystem

/-! Intrinsic framing through zero surgery on a disjoint tube and
restoration of that tube. The character correction on the old upper
meridian is explicit, rather than a presumed framing-slide formula. -/
noncomputable section
namespace KnotGeometry.ZeroSurgeryFraming
open Set FramedTubes FramingCoordinates IntrinsicFraming IntrinsicLongitude GlobalFraming
open StagedTubeSystem
open scoped Topology
set_option maxHeartbeats 2000000

/-- Boundary degrees of a character defined on the entire solid torus. -/
theorem solid_boundary (F : Torus → Circle) (hF : Continuous F) :
    ∃ k : ℤ, Nonempty (BoundaryCharacter (F ∘ fillingInclusion) 0 k) := by
  obtain ⟨k,a,ha,he⟩ := torus_character F hF
  refine ⟨k,⟨⟨a ∘ fillingInclusion,ha.comp fillingInclusion_continuous,?_⟩⟩⟩
  intro b
  simpa only [Function.comp_apply,zpow_zero,one_mul] using he (fillingInclusion b)

def swapChar {F : Boundary → Circle} {a b : ℤ} (c : BoundaryCharacter F a b) :
    BoundaryCharacter (F ∘ CoreTubeFilling.swap) b a where
  correction := c.correction ∘ CoreTubeFilling.swap
  continuous_correction := c.continuous_correction.comp (continuous_snd.prodMk continuous_fst)
  formula := by
    rintro ⟨u,v⟩
    change F (v,u)=u^b*v^a*unitExp (c.correction (v,u))
    rw [c.formula (v,u),mul_comm (v^a) (u^b)]

def powerChar {F : Boundary → Circle} {a b : ℤ} (c : BoundaryCharacter F a b) (n : ℤ) :
    BoundaryCharacter (fun x => (F x)^n) (a*n) (b*n) where
  correction := fun x => (n:ℝ)*c.correction x
  continuous_correction := continuous_const.mul c.continuous_correction
  formula := by
    intro x
    rw [c.formula,mul_zpow,mul_zpow,← zpow_mul,← zpow_mul,unitExp_zpow]

/-- Circle-valued homotopic maps on a compact boundary have identical
integer exponents: the real correction is supplied by the existing
compact homotopy lift. -/
theorem homotopy_boundary {F G : Boundary → Circle} {a b : ℤ}
    (c : BoundaryCharacter F a b) (H : TubeBoundaryCharacter.I × Boundary → Circle)
    (hH : Continuous H)
    (h0 : ∀ x,H (⟨0,by norm_num⟩,x)=F x) (h1 : ∀ x,H (⟨1,by norm_num⟩,x)=G x) :
    Nonempty (BoundaryCharacter G a b) := by
  obtain ⟨s,hs,he⟩ := TubeBoundaryCharacter.homotopy_correction H hH
  refine ⟨⟨fun x => c.correction x+s x,c.continuous_correction.add hs,?_⟩⟩
  intro x
  rw [← h1 x,he x,h0 x,c.formula,unitExp_add,mul_assoc]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (U M : FramedTubes X Unit) (hd : ∀ (i : Unit) (x y : Torus),U.tube () x≠M.tube i y)

def upperInLower (t : Torus) : Exterior M := ⟨U.tube () t,left_off U M hd t⟩
def lowerInUpper (t : Torus) : Exterior U := ⟨M.tube () t,right_off U M hd () t⟩

theorem upperInLower_continuous : Continuous (upperInLower U M hd) := (U.continuous_tube ()).subtype_mk _
theorem lowerInUpper_continuous : Continuous (lowerInUpper U M hd) := (M.continuous_tube ()).subtype_mk _

def fromUpper (x : CommonExterior U M) : Exterior U := ⟨x.val,fun h => x.property (Or.inl h)⟩
def fromLower (x : CommonExterior U M) : Exterior M := ⟨x.val,fun h => x.property (Or.inr h)⟩

def upperBoundary (b : Boundary) : CommonExterior U M :=
  ⟨U.tube () (fillingInclusion b),fun h => h.elim (U.boundary_avoids () b) (left_off U M hd _)⟩
def lowerBoundary (b : Boundary) : CommonExterior U M :=
  ⟨M.tube () (fillingInclusion b),fun h => h.elim (right_off U M hd () _) (M.boundary_avoids () b)⟩

theorem upperBoundary_continuous : Continuous (upperBoundary U M hd) :=
  ((U.continuous_tube ()).comp fillingInclusion_continuous).subtype_mk _
theorem lowerBoundary_continuous : Continuous (lowerBoundary U M hd) :=
  ((M.continuous_tube ()).comp fillingInclusion_continuous).subtype_mk _

/-- A lower character with vanishing upper longitudinal degree extends
through the first zero surgery, preserving its exact lower boundary. -/
theorem extend_through (F : Exterior M → Circle) (hF : Continuous F) (n : ℤ)
    (c : BoundaryCharacter (F ∘ peripheral M) 1 n)
    (d : BoundaryCharacter (F ∘ upperInLower U M hd ∘ fillingInclusion) 0 0) :
    ∃ G : Exterior (retained U M hd) → Circle,Continuous G ∧
      Nonempty (BoundaryCharacter (G ∘ peripheral (retained U M hd)) 1 n) := by
  obtain ⟨g,hg,he⟩ := extend_zero_meridian (swapChar d)
  have seam (b : Port Unit) : F (fromLower U M (leftAttach U M hd b))=g (pieceInclusion b).2 := by
    rcases b with ⟨⟨⟩,v,w⟩
    exact (he (v,w)).symm
  let J := gluedCharacter (leftAttach U M hd) pieceInclusion
    (F ∘ fromLower U M) (fun t : Piece Unit => g t.2) seam
  have hJ : Continuous J := gluedCharacter_continuous _ _ _ _ _
    (hF.comp (continuous_subtype_val.subtype_mk _)) (continuous_sigma (fun _ : Unit => hg))
  let G := J ∘ (firstStage U M hd).symm
  refine ⟨G,hJ.comp (firstStage U M hd).symm.continuous,?_⟩
  have eq (b : Boundary) : G (peripheral (retained U M hd) b)=F (peripheral M b) := by
    have hb : firstStage U M hd (Quot.mk _ (.inl (lowerBoundary U M hd b)))=peripheral (retained U M hd) b := by
      rw [firstStage_left]
      rfl
    change J ((firstStage U M hd).symm (peripheral (retained U M hd) b))=_
    rw [← hb,Homeomorph.symm_apply_apply]
    rfl
  have hEq : G ∘ peripheral (retained U M hd)=F ∘ peripheral M := funext eq
  rw [hEq]
  exact ⟨c⟩

/-- The upper meridian character itself extends over its zero surgery.
Its values on all original exterior points are unchanged. -/
theorem upper_extension (F : Exterior U → Circle) (hF : Continuous F)
    (c : BoundaryCharacter (F ∘ peripheral U) 1 0) :
    ∃ G : Filled U → Circle,Continuous G ∧ ∀ x : Exterior U,G (StagedTubeSystem.outside U x)=F x := by
  obtain ⟨g,hg,he⟩ := extend_zero_meridian (swapChar c)
  have seam (b : Port Unit) : F (U.surgeryAttach b)=g (pieceInclusion b).2 := by
    rcases b with ⟨⟨⟩,v,w⟩
    exact (he (v,w)).symm
  let G := gluedCharacter U.surgeryAttach pieceInclusion F (fun t : Piece Unit => g t.2) seam
  exact ⟨G,gluedCharacter_continuous _ _ _ _ _ hF (continuous_sigma (fun _ : Unit => hg)),fun x => rfl⟩

/-- Restore the first component after the lower tube has returned to
its exterior. A character on the filled ambient complement has old
upper longitudinal exponent zero, since the entire filler is present.
Subtract its old meridional exponent using the upper character. -/
theorem restore_framing (G : Exterior (retained U M hd) → Circle) (hG : Continuous G)
    (n : ℤ) (c : BoundaryCharacter (G ∘ peripheral (retained U M hd)) 1 n)
    (F : Exterior U → Circle) (hF : Continuous F)
    (u : BoundaryCharacter (F ∘ peripheral U) 1 0)
    (d : BoundaryCharacter (F ∘ lowerInUpper U M hd ∘ fillingInclusion) 0 0) :
    HasCoefficient M n := by
  let q : CommonExterior U M → Circle := G ∘ leftAfter U M hd
  have hq : Continuous q := hG.comp (((outside_continuous U).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  let g : Torus → Circle := fun t => G (rightAfter U M hd ⟨(),t⟩)
  have hg : Continuous g := by
    apply hG.comp
    exact ((continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk (σ := fun _ : Unit => Torus) (i := ())))).subtype_mk _)
  obtain ⟨k,⟨v⟩⟩ := solid_boundary g hg
  have upper_eq : q ∘ upperBoundary U M hd = (g ∘ fillingInclusion) ∘ CoreTubeFilling.swap := by
    funext b
    rcases b with ⟨x,y⟩
    change G (leftAfter U M hd (upperBoundary U M hd (x,y)))=G (rightAfter U M hd ⟨(),fillingInclusion (y,x)⟩)
    congr 1
    apply Subtype.ext
    exact Quot.sound (Seam.join ((),(y,x)))
  have vc : BoundaryCharacter (q ∘ upperBoundary U M hd) k 0 := by rw [upper_eq]; exact swapChar v
  have lower_eq : q ∘ lowerBoundary U M hd=G ∘ peripheral (retained U M hd) := rfl
  let P : CommonExterior U M → Circle := fun x => q x*(F (fromUpper U M x))^(-k)
  have hP : Continuous P := hq.mul ((hF.comp (continuous_subtype_val.subtype_mk _)).zpow (-k))
  have cu : BoundaryCharacter (P ∘ upperBoundary U M hd) 0 0 := by
    have h := mulCharacter vc (powerChar u (-k))
    simpa only [P,Function.comp_apply,fromUpper,upperBoundary,peripheral,originalAttach,
      one_mul,zero_mul,add_zero,add_neg_cancel] using h
  have cl : BoundaryCharacter (P ∘ lowerBoundary U M hd) 1 n := by
    have h := mulCharacter (show BoundaryCharacter (q ∘ lowerBoundary U M hd) 1 n by rw [lower_eq]; exact c) (powerChar d (-k))
    simpa only [P,Function.comp_apply,fromUpper,lowerBoundary,lowerInUpper,zero_mul,add_zero] using h
  obtain ⟨f,hf,he⟩ := extend_zero_meridian cu
  have seam (b : Port Unit) : P (CutRestore.original U M.removed (fun i t => by cases i; exact left_off U M hd t) b)=f (pieceInclusion b).2 := by
    rcases b with ⟨⟨⟩,b⟩
    exact (he b).symm
  let J := gluedCharacter (CutRestore.original U M.removed (fun i t => by cases i; exact left_off U M hd t)) pieceInclusion P (fun t : Piece Unit => f t.2) seam
  have hJ : Continuous J := gluedCharacter_continuous _ _ _ _ _ hP (continuous_sigma (fun _ : Unit => hf))
  let H := CutRestore.restoreCut U M.removed (fun i t => by cases i; exact left_off U M hd t) M.removed_open
  let Q := J ∘ H.symm
  refine ⟨Q,hJ.comp H.symm.continuous,?_⟩
  have eq (b : Boundary) : Q (peripheral M b)=P (lowerBoundary U M hd b) := by
    have hb : H (Quot.mk _ (.inl (lowerBoundary U M hd b)))=peripheral M b := rfl
    change J (H.symm (peripheral M b))=_
    rw [← hb,Homeomorph.symm_apply_apply]
    rfl
  rw [show Q ∘ peripheral M=P ∘ lowerBoundary U M hd from funext eq]
  exact ⟨cl⟩

#print axioms solid_boundary
#print axioms swapChar
#print axioms powerChar
#print axioms homotopy_boundary
#print axioms extend_through
#print axioms upper_extension
#print axioms restore_framing
end KnotGeometry.ZeroSurgeryFraming
