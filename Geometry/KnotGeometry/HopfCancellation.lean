import KnotGeometry.FramedUnknot
import Mathlib.Tactic

/-!
A concrete zero-framed Hopf-pair cancellation model on the boundary of
the bidisk. Two disjoint half-radius product tubes have actual exterior
in which both complex coordinates are nonzero. Exchange their angles,
keeping the radii fixed. This involution takes both surgery seams to
the original seams, so the actual framed-tube filling restores S³.

This is the standard local pair model, not a proof that the blue and
black attaching regions of Figure 2 can be put in these coordinates.
-/

noncomputable section

open Set
namespace KnotGeometry.HopfCancellation

open FramedTubes

def half : ℝ := 1/2

theorem norm_half (z : ℂ) : ‖(half : ℂ)*z‖ = half*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num [half])]

theorem norm_twice (z : ℂ) : ‖((2:ℝ):ℂ)*z‖ = 2*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]

def halfDisk (z : Disk) : Disk :=
  diskOf ((half : ℂ)*z.val) (by
    rw [norm_half]
    have h := diskNorm z
    unfold half
    linarith)

def tubeMap (i : Bool) (x : Torus) : BidiskBoundary :=
  if i then rightEmbedding (halfDisk x.1,x.2) else leftEmbedding (halfDisk x.1,x.2)

theorem left_coords (x : Torus) : (tubeMap false x).val =
    ((half : ℂ)*x.1.val,x.2.val) := rfl
theorem right_coords (x : Torus) : (tubeMap true x).val =
    (x.2.val,(half : ℂ)*x.1.val) := rfl

theorem continuous_halfDisk : Continuous halfDisk := by
  apply Continuous.subtype_mk
  exact continuous_const.mul continuous_subtype_val

theorem continuous_tubeMap (i : Bool) : Continuous (tubeMap i) := by
  cases i
  · exact continuous_leftEmbedding.comp ((continuous_halfDisk.comp continuous_fst).prodMk continuous_snd)
  · exact continuous_rightEmbedding.comp ((continuous_halfDisk.comp continuous_fst).prodMk continuous_snd)

theorem halfDisk_injective : Function.Injective halfDisk := by
  intro x y he
  apply Subtype.ext
  have hh : (half : ℂ)*x.val = (half : ℂ)*y.val := congrArg Subtype.val he
  exact mul_left_cancel₀ (by norm_num [half] : (half : ℂ) ≠ 0) hh

theorem tubeMap_injective (i : Bool) : Function.Injective (tubeMap i) := by
  intro a b h
  have he : (halfDisk a.1,a.2)=(halfDisk b.1,b.2) := by
    cases i
    · exact leftEmbedding_injective h
    · exact rightEmbedding_injective h
  have h₁ : halfDisk a.1 = halfDisk b.1 := congrArg Prod.fst he
  have h₂ := (Prod.mk.inj he).2
  exact Prod.ext (halfDisk_injective h₁) h₂

theorem component_disjoint {i j : Bool} {a b : Torus} (h : tubeMap i a = tubeMap j b) : i=j := by
  cases i <;> cases j <;> try rfl
  · have he := congrArg (fun p : BidiskBoundary => ‖p.val.1‖) h
    change ‖(tubeMap false a).val.1‖ = ‖(tubeMap true b).val.1‖ at he
    rw [left_coords,right_coords,norm_half,circleNorm] at he
    have hh := diskNorm a.1
    unfold half at he
    linarith
  · have he := congrArg (fun p : BidiskBoundary => ‖p.val.2‖) h
    change ‖(tubeMap true a).val.2‖ = ‖(tubeMap false b).val.2‖ at he
    rw [right_coords,left_coords,norm_half,circleNorm] at he
    have hh := diskNorm a.1
    unfold half at he
    linarith

theorem left_interior : tubeMap false '' tubeInterior =
    {p : BidiskBoundary | ‖p.val.1‖ < half} := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ‖(half : ℂ)*x.1.val‖ < half
    rw [norm_half]
    change ‖x.1.val‖ < 1 at hx
    unfold half
    linarith
  · intro hp
    change ‖p.val.1‖ < half at hp
    have hm := p.property
    change max ‖p.val.1‖ ‖p.val.2‖=1 at hm
    have h₂ : ‖p.val.2‖=1 := by
      rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm
        unfold half at hp
        linarith
    have hn : ‖((2:ℝ):ℂ)*p.val.1‖ < 1 := by
      rw [norm_twice]
      unfold half at hp
      linarith
    refine ⟨(diskOf _ hn.le,circleOf _ h₂),hn,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change (half : ℂ)*(((2:ℝ):ℂ)*p.val.1)=p.val.1
      norm_num [half] <;> ring
    · rfl

theorem right_interior : tubeMap true '' tubeInterior =
    {p : BidiskBoundary | ‖p.val.2‖ < half} := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ‖(half : ℂ)*x.1.val‖ < half
    rw [norm_half]
    change ‖x.1.val‖ < 1 at hx
    unfold half
    linarith
  · intro hp
    change ‖p.val.2‖ < half at hp
    have hm := p.property
    change max ‖p.val.1‖ ‖p.val.2‖=1 at hm
    have h₁ : ‖p.val.1‖=1 := by
      rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h | h
      · rw [max_eq_right h] at hm
        unfold half at hp
        linarith
      · rwa [max_eq_left h] at hm
    have hn : ‖((2:ℝ):ℂ)*p.val.2‖ < 1 := by
      rw [norm_twice]
      unfold half at hp
      linarith
    refine ⟨(diskOf _ hn.le,circleOf _ h₁),hn,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (half : ℂ)*(((2:ℝ):ℂ)*p.val.2)=p.val.2
      norm_num [half] <;> ring

/-- Two geometrically disjoint tubes with the product (zero) framings
    on the standard coordinate Hopf link. -/
def hopf : FramedTubes BidiskBoundary Bool where
  tube := tubeMap
  continuous_tube := continuous_tubeMap
  injective_tube := tubeMap_injective
  component_of_eq := component_disjoint
  interior_open := by
    intro i
    cases i
    · rw [left_interior]
      exact isOpen_lt ((continuous_fst.comp continuous_subtype_val).norm) continuous_const
    · rw [right_interior]
      exact isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const

theorem hopf_removed (p : BidiskBoundary) :
    p ∈ hopf.removed ↔ ‖p.val.1‖<half ∨ ‖p.val.2‖<half := by
  constructor
  · intro h
    obtain ⟨i,x,hx,he⟩ := (mem_removed hopf p).mp h
    have hh : p ∈ tubeMap i '' tubeInterior := ⟨x,hx,he⟩
    cases i
    · left; rwa [left_interior] at hh
    · right; rwa [right_interior] at hh
  · intro h
    rcases h with h | h
    · have hh : p ∈ tubeMap false '' tubeInterior := by rwa [left_interior]
      obtain ⟨x,hx,he⟩ := hh
      exact (mem_removed hopf p).mpr ⟨false,x,hx,he⟩
    · have hh : p ∈ tubeMap true '' tubeInterior := by rwa [right_interior]
      obtain ⟨x,hx,he⟩ := hh
      exact (mem_removed hopf p).mpr ⟨true,x,hx,he⟩

theorem exterior_bounds (p : Exterior hopf) : half ≤ ‖p.val.val.1‖ ∧ half ≤ ‖p.val.val.2‖ := by
  constructor
  · exact le_of_not_gt (fun h => p.property ((hopf_removed p.val).mpr (Or.inl h)))
  · exact le_of_not_gt (fun h => p.property ((hopf_removed p.val).mpr (Or.inr h)))

def swapAngles (p : ℂ × ℂ) : ℂ × ℂ :=
  (((‖p.1‖/‖p.2‖ : ℝ) : ℂ)*p.2,((‖p.2‖/‖p.1‖ : ℝ) : ℂ)*p.1)

theorem swap_norms (p : ℂ × ℂ) (h₁ : 0<‖p.1‖) (h₂ : 0<‖p.2‖) :
    ‖(swapAngles p).1‖=‖p.1‖ ∧ ‖(swapAngles p).2‖=‖p.2‖ := by
  constructor
  · change ‖((‖p.1‖/‖p.2‖ : ℝ) : ℂ)*p.2‖=‖p.1‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg h₁.le h₂.le)]
    exact div_mul_cancel₀ _ h₂.ne'
  · change ‖((‖p.2‖/‖p.1‖ : ℝ) : ℂ)*p.1‖=‖p.2‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg h₂.le h₁.le)]
    exact div_mul_cancel₀ _ h₁.ne'

theorem swap_involution (p : ℂ × ℂ) (h₁ : 0<‖p.1‖) (h₂ : 0<‖p.2‖) :
    swapAngles (swapAngles p)=p := by
  have h := swap_norms p h₁ h₂
  apply Prod.ext
  · change ((‖(swapAngles p).1‖/‖(swapAngles p).2‖ : ℝ) : ℂ)*
      (((‖p.2‖/‖p.1‖ : ℝ) : ℂ)*p.1)=p.1
    rw [h.1,h.2,← mul_assoc,← Complex.ofReal_mul]
    have he : ‖p.1‖/‖p.2‖*(‖p.2‖/‖p.1‖)=1 := by field_simp [h₁.ne',h₂.ne']
    rw [he]
    simp
  · change ((‖(swapAngles p).2‖/‖(swapAngles p).1‖ : ℝ) : ℂ)*
      (((‖p.1‖/‖p.2‖ : ℝ) : ℂ)*p.2)=p.2
    rw [h.1,h.2,← mul_assoc,← Complex.ofReal_mul]
    have he : ‖p.2‖/‖p.1‖*(‖p.1‖/‖p.2‖)=1 := by field_simp [h₁.ne',h₂.ne']
    rw [he]
    simp

theorem exterior_pos (p : Exterior hopf) : 0<‖p.val.val.1‖ ∧ 0<‖p.val.val.2‖ := by
  have h := exterior_bounds p
  have hh : 0<half := by norm_num [half]
  exact ⟨hh.trans_le h.1,hh.trans_le h.2⟩

def exteriorSwap (p : Exterior hopf) : Exterior hopf := by
  have hn := swap_norms p.val.val (exterior_pos p).1 (exterior_pos p).2
  refine ⟨⟨swapAngles p.val.val,?_⟩,?_⟩
  · change max ‖(swapAngles p.val.val).1‖ ‖(swapAngles p.val.val).2‖=1
    rw [hn.1,hn.2]
    exact p.val.property
  · rw [hopf_removed]
    change ¬(‖(swapAngles p.val.val).1‖<half ∨ ‖(swapAngles p.val.val).2‖<half)
    rw [hn.1,hn.2]
    exact fun h => p.property ((hopf_removed p.val).mpr h)

theorem continuous_exteriorSwap : Continuous exteriorSwap := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hp : Continuous (fun p : Exterior hopf => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h₁ := hp.fst.norm
  have h₂ := hp.snd.norm
  exact ((Complex.continuous_ofReal.comp (h₁.div h₂ (fun p => (exterior_pos p).2.ne'))).mul hp.snd).prodMk
    ((Complex.continuous_ofReal.comp (h₂.div h₁ (fun p => (exterior_pos p).1.ne'))).mul hp.fst)

theorem exteriorSwap_involutive (p : Exterior hopf) : exteriorSwap (exteriorSwap p)=p := by
  apply Subtype.ext
  apply Subtype.ext
  exact swap_involution p.val.val (exterior_pos p).1 (exterior_pos p).2

def hopfExteriorHomeo : Exterior hopf ≃ₜ Exterior hopf where
  toFun := exteriorSwap
  invFun := exteriorSwap
  left_inv := exteriorSwap_involutive
  right_inv := exteriorSwap_involutive
  continuous_toFun := continuous_exteriorSwap
  continuous_invFun := continuous_exteriorSwap

theorem swap_left_seam (v u : Circle) :
    swapAngles ((half : ℂ)*(u : ℂ),(v : ℂ)) = ((half : ℂ)*(v : ℂ),(u : ℂ)) := by
  unfold swapAngles
  simp only [norm_half,circleNorm,mul_one,div_one]
  apply Prod.ext
  · rfl
  · change ((1/half : ℝ) : ℂ)*((half : ℂ)*(u : ℂ))=(u : ℂ)
    norm_num [half] <;> ring

theorem swap_right_seam (v u : Circle) :
    swapAngles ((v : ℂ),(half : ℂ)*(u : ℂ)) = ((u : ℂ),(half : ℂ)*(v : ℂ)) := by
  unfold swapAngles
  simp only [norm_half,circleNorm,mul_one,div_one]
  apply Prod.ext
  · change ((1/half : ℝ) : ℂ)*((half : ℂ)*(u : ℂ))=(u : ℂ)
    norm_num [half] <;> ring
  · rfl

/-- On each actual boundary torus the angle swap takes the surgery
    attachment to the original attachment, including its whole map,
    not just its meridian slope. -/
theorem hopf_seams (b : Port Bool) :
    hopfExteriorHomeo (hopf.surgeryAttach b) = hopf.originalAttach b := by
  rcases b with ⟨i,v,u⟩
  apply Subtype.ext
  apply Subtype.ext
  cases i
  · exact swap_left_seam v u
  · exact swap_right_seam v u

/-- Actual zero-framed Hopf surgery is homeomorphic to original filling. -/
def hopf_cancel : Filled hopf ≃ₜ Restored hopf :=
  changeGluingBetween hopf.surgeryAttach hopf.originalAttach pieceInclusion
    hopfExteriorHomeo hopf_seams

def hopfSphere : Filled hopf ≃ₜ Sphere3 := by
  have h := isCompact_range meridionalBidisk.continuous
  rw [meridionalBidisk.surjective.range_eq] at h
  letI : CompactSpace BidiskBoundary := ⟨h⟩
  exact hopf_cancel.trans ((restoredHomeo hopf).trans radialHomeo)

/-- A tube system in the round sphere, obtained from the explicitly
    embedded standard pair, and its actual surgery space. -/
def roundHopf := hopf.push radialHomeo

def roundHopfSphere : Filled roundHopf ≃ₜ Sphere3 :=
  (filledPush hopf radialHomeo).symm.trans hopfSphere

/-! The same actual exterior map works in a remaining surgery context.
The context is transported, not silently deleted or assigned new slopes. -/

def hopfSurgeryCut (U : Set (Exterior hopf))
    (h : ∀ b, hopf.surgeryAttach b ∉ U) (b : Port Bool) : Cut U :=
  ⟨hopf.surgeryAttach b,h b⟩

def hopfOriginalCut (U : Set (Exterior hopf))
    (h : ∀ b, hopf.surgeryAttach b ∉ U) (b : Port Bool) :
    Cut (movedSet hopfExteriorHomeo U) :=
  ⟨hopf.originalAttach b,by
    change hopfExteriorHomeo.symm (hopf.originalAttach b) ∉ U
    rw [← hopf_seams b,hopfExteriorHomeo.symm_apply_apply]
    exact h b⟩

theorem swap_hopfCut (U : Set (Exterior hopf))
    (h : ∀ b, hopf.surgeryAttach b ∉ U) (b : Port Bool) :
    cutHomeo hopfExteriorHomeo U (hopfSurgeryCut U h b) = hopfOriginalCut U h b :=
  Subtype.ext (hopf_seams b)

def pairInclusions {B V : Type*} (j : B → V) : Port Bool ⊕ B → Piece Bool ⊕ V :=
  Sum.elim (fun b => .inl (pieceInclusion b)) (fun b => .inr (j b))

/-- The actual zero-framed Hopf-pair filling equivalence with further
    cut sets and attachments, all carried by the exterior involution. -/
def hopfWithOthers {B V : Type*} [TopologicalSpace V]
    (U : Set (Exterior hopf)) (h : ∀ b, hopf.surgeryAttach b ∉ U)
    (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (hopfSurgeryCut U h) e) (pairInclusions j) ≃ₜ
    Glued (Sum.elim (hopfOriginalCut U h) (fun b => cutHomeo hopfExteriorHomeo U (e b)))
      (pairInclusions j) := by
  apply changeGluingBetween _ _ _ (cutHomeo hopfExteriorHomeo U)
  intro b
  cases b with
  | inl b => exact swap_hopfCut U h b
  | inr b => rfl

#print axioms hopfWithOthers
#print axioms hopf
#print axioms hopf_removed
#print axioms hopfExteriorHomeo
#print axioms hopf_seams
#print axioms hopf_cancel
#print axioms hopfSphere
#print axioms roundHopfSphere

end KnotGeometry.HopfCancellation
