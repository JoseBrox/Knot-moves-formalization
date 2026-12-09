import KnotGeometry.IndependentBStrip
import KnotGeometry.BlueTwistInsertion
import KnotGeometry.SmoothThreeLane

/-! Independent smooth charts for the marked A survivor and B strips.
Both reuse the same quadratic chart. A local diffeomorphism identifies
these boxes and their collars. Global extension of this particular
local comparison is a separate obligation. -/
noncomputable section
namespace KnotGeometry.BlueSmoothBoxes
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueTwistBox BlueTwistSlotMarks GeometricBraid GeometricBraidBox
open SmoothThreeLane
open scoped ContDiff

/-- Affine reordering of the oblique coordinates of the two strips. -/
def coordA : R3 ≃ₜ R3 where
  toFun p := ((734+2*p.1+3*p.2.1)/5,p.2.1,p.2.2)
  invFun p := (BlueTwistBox.u p,p.2.1,p.2.2)
  left_inv := by
    rintro ⟨s,y,z⟩
    apply Prod.ext
    · unfold BlueTwistBox.u; dsimp; ring
    · rfl
  right_inv := by
    rintro ⟨x,y,z⟩
    apply Prod.ext
    · unfold BlueTwistBox.u; dsimp; ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold BlueTwistBox.u; fun_prop

def coordB : R3 ≃ₜ R3 where
  toFun p := (p.2.1,(159-2*p.1-p.2.1)/2,p.2.2)
  invFun p := (IndependentBStrip.u p,p.1,p.2.2)
  left_inv := by
    rintro ⟨s,x,z⟩
    apply Prod.ext
    · unfold IndependentBStrip.u; dsimp; ring
    · rfl
  right_inv := by
    rintro ⟨x,y,z⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · unfold IndependentBStrip.u; dsimp; ring
      · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold IndependentBStrip.u; fun_prop

def kA (s : ℝ) : ℝ := (7+s)/3
def hA (s : ℝ) : ℝ := (1-2*s)/15
def kB (s : ℝ) : ℝ := (1+2*s)/2
def hB (s : ℝ) : ℝ := (-1-2*s)/10

theorem kA_bounds (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : kA s∈Icc (1/2:ℝ) (8/3) := by
  unfold kA; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
theorem kB_bounds (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : kB s∈Icc (1/2:ℝ) (8/3) := by
  unfold kB; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

-- All affine maps and polynomials have elementary smoothness proofs.
private theorem kA_smooth : ContDiff ℝ ∞ kA := by unfold kA; fun_prop (disch := norm_num)
private theorem hA_smooth : ContDiff ℝ ∞ hA := by unfold hA; fun_prop (disch := norm_num)
private theorem kB_smooth : ContDiff ℝ ∞ kB := by unfold kB; fun_prop (disch := norm_num)
private theorem hB_smooth : ContDiff ℝ ∞ hB := by unfold hB; fun_prop (disch := norm_num)
private theorem coordA_smooth : ContDiff ℝ ∞ coordA := by
  change ContDiff ℝ ∞ (fun p : R3 => ((734+2*p.1+3*p.2.1)/5,p.2.1,p.2.2))
  fun_prop (disch := norm_num)
private theorem coordB_smooth : ContDiff ℝ ∞ coordB := by
  change ContDiff ℝ ∞ (fun p : R3 => (p.2.1,(159-2*p.1-p.2.1)/2,p.2.2))
  fun_prop (disch := norm_num)
private theorem coordA_inv_smooth : ContDiff ℝ ∞ coordA.symm := by
  change ContDiff ℝ ∞ (fun p : R3 => (BlueTwistBox.u p,p.2.1,p.2.2))
  unfold BlueTwistBox.u; fun_prop (disch := norm_num)
private theorem coordB_inv_smooth : ContDiff ℝ ∞ coordB.symm := by
  change ContDiff ℝ ∞ (fun p : R3 => (IndependentBStrip.u p,p.1,p.2.2))
  unfold IndependentBStrip.u; fun_prop (disch := norm_num)

def A : PartialHomeomorph R3 R3 := (SmoothThreeLane.chart kA hA kA_smooth hA_smooth).transHomeomorph coordA
def B : PartialHomeomorph R3 R3 := (SmoothThreeLane.chart kB hB kB_smooth hB_smooth).transHomeomorph coordB

theorem A_smooth : ContDiff ℝ ∞ A := coordA_smooth.comp (forward_smooth _ _ kA_smooth hA_smooth)
theorem B_smooth : ContDiff ℝ ∞ B := coordB_smooth.comp (forward_smooth _ _ kB_smooth hB_smooth)
theorem A_inv_smooth : ContDiffOn ℝ ∞ A.symm A.target :=
  (backward_smooth _ _ kA_smooth hA_smooth).comp coordA_inv_smooth.contDiffOn (fun _ hx => hx)
theorem B_inv_smooth : ContDiffOn ℝ ∞ B.symm B.target :=
  (backward_smooth _ _ kB_smooth hB_smooth).comp coordB_inv_smooth.contDiffOn (fun _ hx => hx)

theorem A_domain : box⊆A.source := box_domain kA kA_bounds
theorem B_domain : box⊆B.source := box_domain kB kB_bounds

theorem A_strip : A '' box⊆BlueTwistBox.strip := by
  rintro p ⟨q,hq,rfl⟩
  have he : BlueTwistBox.u (A q)=q.1 := by
    change (5*((734+2*q.1+3*y kA q.1 q.2.1)/5)-3*y kA q.1 q.2.1-734)/2=q.1
    ring
  refine ⟨he ▸ hq.1,?_⟩
  change y kA q.1 q.2.1∈Icc (39:ℝ) 57
  have hlo := (y_bounds kA _ _ (kA_bounds _ hq.1) hq.2.1).1
  have hhi := y_mono kA q.1 (kA_bounds _ hq.1) hq.2.1.2 le_rfl
  have hk : (7/3:ℝ)≤kA q.1 := by unfold kA; linarith [hq.1.1]
  refine ⟨by linarith,?_⟩
  have hbound : y kA q.1 (17/8)≤57 := by unfold y; linarith
  exact hhi.trans hbound

theorem B_strip : B '' box⊆IndependentBStrip.strip := by
  rintro p ⟨q,hq,rfl⟩
  have he : IndependentBStrip.u (B q)=q.1 := by
    change (159-y kB q.1 q.2.1-2*((159-2*q.1-y kB q.1 q.2.1)/2))/2=q.1
    ring
  exact ⟨he ▸ hq.1,y_bounds kB _ _ (kB_bounds _ hq.1) hq.2.1⟩

theorem A_lane (i : Slot) (t : Time) : A (t.val,lane (laneOf i),0)=BlueTwistBox.physical i t := by
  change coordA (forward kA hA (t.val,lane (laneOf i),0))=_
  rw [lane_forward,BlueTwistBox.physical_formula]
  fin_cases i <;> norm_num [laneOf,coordA,kA,hA,List.getD] <;> ring_nf <;> simp

theorem B_lane (i : Slot) (t : Time) : B (t.val,lane (laneOf i),0)=IndependentBStrip.physical i t := by
  change coordB (forward kB hB (t.val,lane (laneOf i),0))=_
  rw [lane_forward,IndependentBStrip.physical_formula]
  fin_cases i <;> norm_num [laneOf,coordB,kB,hB,List.getD] <;> ring_nf <;> simp

theorem straight_box : BlueTwistProduct.straight⊆box := by
  rintro _ ⟨⟨i,t⟩,rfl⟩
  have h := lane_bounds i
  exact ⟨t.property,⟨by linarith [h.1],by linarith [h.2]⟩,by norm_num⟩

/-- Reuse the complete strip certificate to identify the entire box
intersection; no additional pointwise geometry checks are required. -/
theorem exact_box (F : PartialHomeomorph R3 R3) (S T : Set R3) (p : Slot×Time → R3)
    (hstrip : F '' box⊆T) (hS : S∩T=range p)
    (hmark : ∀ i t,F (t.val,lane (laneOf i),0)=p (i,t)) :
    S ∩ F '' box=F '' BlueTwistProduct.straight := by
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    have hp : x∈range p := by rw [← hS]; exact ⟨hx,hstrip hb⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := hp
    exact ⟨_,⟨(laneOf i,t),rfl⟩,hmark i t⟩
  · rintro ⟨_,⟨⟨i,t⟩,rfl⟩,rfl⟩
    obtain ⟨j,rfl⟩ := lane_surjective i
    refine ⟨?_,⟨_,straight_box ⟨(laneOf j,t),rfl⟩,rfl⟩⟩
    have h : p (j,t)∈S∩T := by rw [hS]; exact ⟨(j,t),rfl⟩
    rw [hmark]
    exact h.1

theorem A_exact : allSource ∩ A '' box=A '' BlueTwistProduct.straight :=
  exact_box A allSource BlueTwistBox.strip (fun q => BlueTwistBox.physical q.1 q.2) A_strip BlueTwistBox.strip_exhaustion A_lane

theorem B_exact : IndependentBStrip.allB ∩ B '' box=B '' BlueTwistProduct.straight :=
  exact_box B IndependentBStrip.allB IndependentBStrip.strip (fun q => IndependentBStrip.physical q.1 q.2) B_strip IndependentBStrip.strip_exhaustion B_lane

/-- The same A chart is valid before cancellation: all four original
components have been checked, not just the two survivor cores. -/
theorem original_A_strip : range (linkMap panelA) ∩ BlueTwistBox.strip=
    range (fun q : Slot×Time => BlueTwistBox.physical q.1 q.2) := by
  ext p
  constructor
  · rintro ⟨⟨q,rfl⟩,hq⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink panelA q
    obtain ⟨i,rfl⟩ := BlueTwistBox.strip_slot e t hq
    obtain ⟨s,hs⟩ := BlueTwistBox.strip_parameter i t hq
    exact ⟨(i,s),hs.symm⟩
  · rintro ⟨⟨i,t⟩,rfl⟩
    exact ⟨⟨sampleLink panelA (slotA i) (BlueTwistBox.time i t),rfl⟩,BlueTwistBox.physical_strip i t⟩

theorem A_original_exact : range (linkMap panelA) ∩ A '' box=A '' BlueTwistProduct.straight :=
  exact_box A _ BlueTwistBox.strip (fun q => BlueTwistBox.physical q.1 q.2) A_strip original_A_strip A_lane

/-- Local comparison on open neighborhoods of the actual independent
boxes, not merely on the strands or their endpoints. -/
def compare : PartialHomeomorph R3 R3 := A.symm.trans B

theorem compare_smooth : ContDiffOn ℝ ∞ compare compare.source := by
  unfold compare
  rw [PartialHomeomorph.trans_source]
  exact B_smooth.contDiffOn.comp (A_inv_smooth.mono (inter_subset_left)) (fun _ hp => hp.2)

theorem compare_inv_smooth : ContDiffOn ℝ ∞ compare.symm compare.target := by
  change ContDiffOn ℝ ∞ (B.symm.trans A) (B.symm.trans A).source
  rw [PartialHomeomorph.trans_source]
  exact A_smooth.contDiffOn.comp (B_inv_smooth.mono (inter_subset_left)) (fun _ hp => hp.2)

theorem compare_domain : A '' box⊆compare.source := by
  rintro _ ⟨q,hq,rfl⟩
  unfold compare
  rw [PartialHomeomorph.trans_source]
  refine ⟨A.mapsTo (A_domain hq),?_⟩
  change A.symm (A q)∈B.source
  rw [A.left_inv (A_domain hq)]
  exact B_domain hq

theorem compare_value (q : R3) (hq : q∈box) : compare (A q)=B q := by
  change B (A.symm (A q))=B q
  rw [A.left_inv (A_domain hq)]

theorem compare_image {S : Set R3} (hS : S⊆box) : compare '' (A '' S)=B '' S := by
  rw [image_image]
  exact image_congr (fun q hq => compare_value q (hS hq))

/-- The same smooth local diffeomorphism maps the entire box and both
fixed end collars, for every integer braid, without a new certificate. -/
theorem compare_braid (m : ℤ) (i : Lane) (t : Time) :
    compare (A (boxStrand m i t.val))=B (boxStrand m i t.val) :=
  compare_value _ (braid_inside m i t)

/-- Smooth local embedding of each inserted braid strand on the closed
longitudinal interval. Smoothness includes a neighborhood of its ends. -/
theorem smooth_braid (m : ℤ) (i : Lane) :
    ContDiff ℝ ∞ (fun s : ℝ => A (boxStrand m i s)) ∧
    ContDiff ℝ ∞ (fun s : ℝ => B (boxStrand m i s)) :=
  ⟨A_smooth.comp (box_smooth m i),B_smooth.comp (box_smooth m i)⟩

/-- Each complete family of three inserted strands is an embedding on
its compact parameter domain, by the already verified braid injectivity. -/
theorem braid_injective (F : PartialHomeomorph R3 R3) (hF : box⊆F.source) (m : ℤ) :
    Function.Injective (fun p : Lane×Time => F (boxStrand m p.1 p.2.val)) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ he
  have he' : boxStrand m i t.val=boxStrand m j s.val := F.injOn (hF (braid_inside m i t)) (hF (braid_inside m j s)) he
  have h : (i,t.val)=(j,s.val) := @box_injective m (i,t.val) (j,s.val) he'
  exact Prod.ext (congrArg (Prod.fst : Lane×ℝ → Lane) h) (Subtype.ext (congrArg (Prod.snd : Lane×ℝ → ℝ) h))

/-- The full fixed end collars agree with the original marked arcs,
not just with the endpoints, uniformly in the integer parameter. -/
theorem collar_values (m : ℤ) (i : Slot) (t : Time)
    (ht : t.val≤1/4 ∨ 3/4≤t.val) :
    A (boxStrand m (laneOf i) t.val)=BlueTwistBox.physical i t ∧
    B (boxStrand m (laneOf i) t.val)=IndependentBStrip.physical i t := by
  have h : boxStrand m (laneOf i) t.val=(t.val,lane (laneOf i),0) := by
    rcases ht with ht|ht
    · exact box_left _ _ _ ht
    · exact box_right _ _ _ ht
  rw [h,A_lane,B_lane]
  exact ⟨rfl,rfl⟩

#print axioms A_original_exact
#print axioms braid_injective
#print axioms collar_values
#print axioms A_exact
#print axioms B_exact
#print axioms A_inv_smooth
#print axioms B_inv_smooth
#print axioms compare_smooth
#print axioms compare_inv_smooth
#print axioms compare_domain
#print axioms compare_image
#print axioms compare_braid
#print axioms smooth_braid
end KnotGeometry.BlueSmoothBoxes
