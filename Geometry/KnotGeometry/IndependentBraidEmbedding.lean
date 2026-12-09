import KnotGeometry.BlueGlobalSmoothBoxes

/-! Independent all-integer embedded replacement of a compact link in
an exact three-lane box. This construction uses the original link as
parameter space, with the full complementary arcs unchanged. It proves
closed embedding, not yet existence or comparison of framed tubes. -/
noncomputable section
namespace KnotGeometry.IndependentBraidEmbedding
open Set PolygonRealization PolygonCycle SmoothThreeLane GeometricBraid GeometricBraidBox
open BlueTwistProduct (straight)
open BlueTwistInsertion (braided)
open scoped Topology

def openBox : Set R3 := Ioo (0:ℝ) 1 ×ˢ (Ioo (-1/40:ℝ) (17/8) ×ˢ Ioo (-1:ℝ) 1)
theorem openBox_open : IsOpen openBox := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
theorem box_closed : IsClosed box := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
theorem openBox_subset : openBox⊆box := fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,⟨⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩⟩

def param (q : Lane×Time) : R3 := (q.2.val,lane q.1,0)
theorem param_continuous : Continuous param := (continuous_subtype_val.comp continuous_snd).prodMk (((continuous_of_discreteTopology : Continuous lane).comp continuous_fst).prodMk continuous_const)
theorem param_injective : Function.Injective param := by
  rintro ⟨i,t⟩ ⟨j,s⟩ h
  exact Prod.ext (lane_injective (congrArg (fun p : R3 => p.2.1) h)) (Subtype.ext (congrArg (fun p : R3 => p.1) h))

def laneChart : RelativeChartMotion.Chart (X := R3) (K := Lane×Time) :=
  ⟨param,param_continuous,param_injective,∅,by simp⟩
def laneHomeo : Lane×Time ≃ₜ ↥straight := RelativeChartMotion.chartHomeo laneChart

def braidMap (m : ℤ) (p : ↥straight) : R3 :=
  boxStrand m (laneHomeo.symm p).1 (laneHomeo.symm p).2.val

theorem braidMap_continuous (m : ℤ) : Continuous (braidMap m) := by
  have h : Continuous (fun q : Lane×Time => boxStrand m q.1 q.2.val) :=
    continuous_prod_of_discrete_left.mpr (fun i => (box_smooth m i).continuous.comp continuous_subtype_val)
  exact h.comp laneHomeo.symm.continuous

theorem braidMap_injective (m : ℤ) : Function.Injective (braidMap m) := by
  intro p q h
  apply laneHomeo.symm.injective
  have he := @box_injective m ((laneHomeo.symm p).1,(laneHomeo.symm p).2.val) ((laneHomeo.symm q).1,(laneHomeo.symm q).2.val) h
  exact Prod.ext (congrArg (Prod.fst : Lane×ℝ → Lane) he) (Subtype.ext (congrArg (Prod.snd : Lane×ℝ → ℝ) he))

theorem braidMap_value (m : ℤ) (q : Lane×Time) : braidMap m (laneHomeo q)=boxStrand m q.1 q.2.val := by
  unfold braidMap; rw [laneHomeo.symm_apply_apply]
theorem braidMap_inside (m : ℤ) (p : ↥straight) : braidMap m p∈box := braid_inside _ _ _
theorem braidMap_range (m : ℤ) : range (braidMap m)=braided m := by
  ext p; constructor
  · rintro ⟨q,rfl⟩; exact ⟨laneHomeo.symm q,rfl⟩
  · rintro ⟨q,rfl⟩; exact ⟨laneHomeo q,braidMap_value m q⟩

theorem braidMap_fixed (m : ℤ) (p : ↥straight) (hp : p.val∉openBox) : braidMap m p=p.val := by
  obtain ⟨q,rfl⟩ := laneHomeo.surjective p
  have he : (laneHomeo q).val=param q := rfl
  rw [braidMap_value,he]
  rw [he] at hp
  have hb := lane_bounds q.1
  have h : ¬(0<q.2.val ∧ q.2.val<1) := by
    intro h
    apply hp
    change q.2.val ∈ Ioo (0:ℝ) 1 ∧ lane q.1 ∈ Ioo (-1/40:ℝ) (17/8) ∧ (0:ℝ) ∈ Ioo (-1) 1
    exact ⟨h,⟨⟨by linarith [hb.1],by linarith [hb.2]⟩,by norm_num⟩⟩
  push_neg at h
  by_cases h₀ : q.2.val≤0
  · exact box_left _ _ _ (by linarith)
  · exact box_right _ _ _ (by linarith [h (lt_of_not_ge h₀)])

variable (S : Set R3) (hS : S∩box=straight)

def replace (m : ℤ) (p : ↥S) : R3 := by
  classical
  exact if h : p.val∈box then braidMap m ⟨p.val,hS ▸ ⟨p.property,h⟩⟩ else p.val

theorem replace_on (m : ℤ) (p : ↥S) (hp : p.val∈box) :
    replace S hS m p=braidMap m ⟨p.val,hS ▸ ⟨p.property,hp⟩⟩ := dif_pos hp

theorem replace_off (m : ℤ) (p : ↥S) (hp : p.val∉box) : replace S hS m p=p.val := dif_neg hp

theorem replace_fixed (m : ℤ) (p : ↥S) (hp : p.val∉openBox) : replace S hS m p=p.val := by
  by_cases h : p.val∈box
  · rw [replace_on S hS m p h]; exact braidMap_fixed m _ hp
  · exact replace_off S hS m p h

theorem replace_continuous (m : ℤ) : Continuous (replace S hS m) := by
  let P : Set ↥S := Subtype.val ⁻¹' box
  let Q : Set ↥S := Subtype.val ⁻¹' openBoxᶜ
  have hcov : P∪Q=univ := by
    ext p; simp only [P,Q,mem_union,mem_preimage,mem_compl_iff,mem_univ,iff_true]
    by_cases h : p.val∈openBox
    · exact Or.inl (openBox_subset h)
    · exact Or.inr h
  apply RelativeChartMotion.continuous_closed_cover (box_closed.preimage continuous_subtype_val) (openBox_open.isClosed_compl.preimage continuous_subtype_val) hcov
  · rw [continuousOn_iff_continuous_restrict]
    let g (p : ↥P) : ↥straight := ⟨p.val.val,hS ▸ ⟨p.val.property,p.property⟩⟩
    have he : P.restrict (replace S hS m)=braidMap m ∘ g := funext (fun p => replace_on S hS m p.val p.property)
    rw [he]; exact (braidMap_continuous m).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  · exact continuous_subtype_val.continuousOn.congr (fun p hp => replace_fixed S hS m p hp)

theorem replace_injective (m : ℤ) : Function.Injective (replace S hS m) := by
  intro p q h
  by_cases hp : p.val∈box <;> by_cases hq : q.val∈box
  · rw [replace_on S hS m p hp,replace_on S hS m q hq] at h
    exact Subtype.ext (congrArg (fun x : ↥straight => x.val) (braidMap_injective m h))
  · rw [replace_on S hS m p hp,replace_off S hS m q hq] at h
    exact False.elim (hq (h ▸ braidMap_inside m _))
  · rw [replace_off S hS m p hp,replace_on S hS m q hq] at h
    exact False.elim (hp (h.symm ▸ braidMap_inside m _))
  · rw [replace_off S hS m p hp,replace_off S hS m q hq] at h
    exact Subtype.ext h

theorem replace_range (m : ℤ) : range (replace S hS m)=(S\box)∪braided m := by
  ext p; constructor
  · rintro ⟨q,rfl⟩
    by_cases h : q.val∈box
    · rw [replace_on S hS m q h,← braidMap_range]; exact Or.inr ⟨_,rfl⟩
    · rw [replace_off S hS m q h]; exact Or.inl ⟨q.property,h⟩
  · rintro (⟨hp,hq⟩|hp)
    · exact ⟨⟨p,hp⟩,replace_off S hS m _ hq⟩
    · rw [← braidMap_range] at hp
      obtain ⟨q,rfl⟩ := hp
      have he : q.val∈S∩box := hS.symm ▸ q.property
      exact ⟨⟨q.val,he.1⟩,replace_on S hS m _ he.2⟩

/-- The modified whole link is a closed embedding of the original
compact parameter space, uniformly in m, including the box seams. -/
theorem replace_embedding (hc : IsCompact S) (m : ℤ) : Topology.IsClosedEmbedding (replace S hS m) := by
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  exact (replace_continuous S hS m).isClosedEmbedding (replace_injective S hS m)

#print axioms braidMap_continuous
#print axioms braidMap_injective
#print axioms braidMap_fixed
#print axioms replace_fixed
#print axioms replace_range
#print axioms replace_embedding
end KnotGeometry.IndependentBraidEmbedding
