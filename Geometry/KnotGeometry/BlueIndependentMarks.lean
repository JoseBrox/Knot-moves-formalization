import KnotGeometry.PolygonArcTransport
import KnotGeometry.BlueSmoothBoxes

/-! Reconcile the independent B subintervals with the corresponding
transported A subintervals. The correction preserves the entire B link
and fixes all edges other than the three selected predecessor edges.
Agreement on the full product box is a separate obligation. -/
noncomputable section
namespace KnotGeometry.BlueIndependentMarks
open Set PolygonCycle PolygonRealization SlabMoves
open BlueTwistSlotMarks BlueTwistBox BlueSourceExhaustion BlueSeparatedCore
open GeometricBraid GeometricBraidBox PolygonArcTransport StraightArcTransport
open Figure2Realizations
set_option maxHeartbeats 1500000

abbrev l : ℝ := 1/25
abbrev h : ℝ := 3/5

def chartX (x₀ y₀ z₀ dx dz : ℝ) (hd : dx≠0) : R3 ≃ₜ SlabMoves.Space where
  toFun p := ((p.2.1-y₀,p.2.2-z₀-dz*((p.1-x₀)/dx)),scaled l h ((p.1-x₀)/dx))
  invFun q := (x₀+dx*(l+(h-l)*q.2),y₀+q.1.1,z₀+dz*(l+(h-l)*q.2)+q.1.2)
  left_inv := by
    rintro ⟨x,y,z⟩
    dsimp [scaled]
    apply Prod.ext
    · field_simp [hd]; ring
    · apply Prod.ext
      · ring
      · field_simp [hd]; ring
  right_inv := by
    rintro ⟨⟨u,v⟩,t⟩
    dsimp [scaled]
    apply Prod.ext
    · apply Prod.ext
      · ring
      · field_simp [hd]; ring
    · field_simp [hd]; ring
  continuous_toFun := by unfold scaled; fun_prop
  continuous_invFun := by fun_prop

def swapXY : R3 ≃ₜ R3 where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv := by rintro ⟨x,y,z⟩; rfl
  right_inv := by rintro ⟨x,y,z⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def chartB (i : Slot) : R3 ≃ₜ SlabMoves.Space :=
  match i with
  | 0 => chartX 50 50 (-1) 20 2 (by norm_num)
  | 1 => swapXY.trans (chartX 60 40 1 (-10) 0 (by norm_num))
  | 2 => swapXY.trans (chartX 50 50 1 10 0 (by norm_num))

theorem chartB_value (i : Slot) (t : Time) : chartB i (segment (start panelB (slotB i)) (finish panelB (slotB i)) t)=axis (scaled l h t.val) := by
  rw [← sample_value,IndependentBStrip.slot_formula]
  fin_cases i <;> norm_num [chartB,chartX,swapXY,scaled,List.getD,axis]

def a (i : Slot) : ℝ := ![(7/15:ℝ),2/25,7/25] i
def b (i : Slot) : ℝ := ![(8/15:ℝ),3/25,8/25] i
def c (i : Slot) : ℝ := ![(7/20:ℝ),1/20,7/20] i
def d (i : Slot) : ℝ := ![(9/20:ℝ),3/20,9/20] i

theorem orders (i : Slot) : l<a i ∧ a i<b i ∧ b i<h ∧ l<c i ∧ c i<d i ∧ d i<h := by
  fin_cases i <;> norm_num [a,b,c,d,Matrix.cons_val_zero,Matrix.cons_val_succ]

def oriented (i : Slot) (s : Time) : Time := if i=1 then s else ⟨1-s.val,by constructor <;> linarith [s.property.1,s.property.2]⟩

theorem timeA (i : Slot) (s : Time) : (BlueTwistBox.time i s).val=a i+(b i-a i)*(oriented i s).val := by
  fin_cases i <;> norm_num [BlueTwistBox.time,oriented,a,b,List.getD,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem timeB (i : Slot) (s : Time) : (IndependentBStrip.time i s).val=c i+(d i-c i)*(oriented i s).val := by
  fin_cases i <;> norm_num [IndependentBStrip.time,oriented,c,d,List.getD,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem slot_injective : Function.Injective slotB := by decide +kernel

theorem one_slot (i : Slot) : ∃ T : R3 ≃ₜ R3,
    (∀ e : E panelB,T '' edgeSet panelB e=edgeSet panelB e) ∧
    (∀ e : E panelB,e≠slotB i → ∀ t : Time,T (linkMap panelB (sampleLink panelB e t))=linkMap panelB (sampleLink panelB e t)) ∧
    (∀ s : Time,T (linkMap panelB (sampleLink panelB (slotB i) (BlueTwistBox.time i s)))=IndependentBStrip.physical i s) := by
  obtain ⟨ha,hab,hb,hc,hcd,hd⟩ := orders i
  obtain ⟨T,he,hfix,ht⟩ := exists_transport panelB (slotB i) l h (by norm_num) (by norm_num) (by norm_num)
    (chartB i) (chartB_value i) (a i) (b i) (c i) (d i) ha hab hb hc hcd hd panelB_realized.good
  refine ⟨T,he,?_,?_⟩
  · intro e hn t; rw [sample_value]; exact hfix e hn t
  · intro s
    rw [IndependentBStrip.physical,sample_value,sample_value]
    exact ht (oriented i s) _ _ (timeA i s) (timeB i s)

theorem component_image (T : R3 ≃ₜ R3) (hT : ∀ e : E panelB,T '' edgeSet panelB e=edgeSet panelB e) (j : Component panelB) : T '' component panelB j=component panelB j := by
  have he : component panelB j=⋃ e : {e : E panelB // e.1=j},edgeSet panelB e.val := by
    ext p
    rw [component_iff]
    constructor
    · rintro ⟨e,he,t,rfl⟩
      exact mem_iUnion.mpr ⟨⟨e,he⟩,⟨t,(sample_value _ _ _).symm⟩⟩
    · intro hp
      obtain ⟨e,⟨t,rfl⟩⟩ := mem_iUnion.mp hp
      exact ⟨e.val,e.property,t,sample_value _ _ _⟩
  rw [he,image_iUnion]
  simp only [hT]

/-- The three local corrections are composed in a fixed order. They
preserve both entire component sets and each complete nonmarked edge. -/
theorem all_slots : ∃ T : R3 ≃ₜ R3,
    (∀ j : Component panelB,T '' component panelB j=component panelB j) ∧
    (∀ e : E panelB,(∀ i : Slot,e≠slotB i) → ∀ t : Time,T (linkMap panelB (sampleLink panelB e t))=linkMap panelB (sampleLink panelB e t)) ∧
    (∀ i : Slot,∀ s : Time,T (linkMap panelB (sampleLink panelB (slotB i) (BlueTwistBox.time i s)))=IndependentBStrip.physical i s) := by
  obtain ⟨T₀,h₀,f₀,m₀⟩ := one_slot 0
  obtain ⟨T₁,h₁,f₁,m₁⟩ := one_slot 1
  obtain ⟨T₂,h₂,f₂,m₂⟩ := one_slot 2
  let T := (T₀.trans T₁).trans T₂
  refine ⟨T,?_,?_,?_⟩
  · intro j
    change (fun x => T₂ (T₁ (T₀ x))) '' component panelB j=_
    calc
      _ = T₂ '' ((fun x => T₁ (T₀ x)) '' component panelB j) := (Set.image_image (T₂ : R3 → R3) (fun x => T₁ (T₀ x)) _).symm
      _ = T₂ '' (T₁ '' (T₀ '' component panelB j)) := congrArg (fun S : Set R3 => T₂ '' S) (Set.image_image (T₁ : R3 → R3) (T₀ : R3 → R3) _).symm
      _ = _ := by rw [component_image _ h₀,component_image _ h₁,component_image _ h₂]
  · intro e he t
    change T₂ (T₁ (T₀ _))=_
    rw [f₀ _ (he 0),f₁ _ (he 1),f₂ _ (he 2)]
  · intro i s
    change T₂ (T₁ (T₀ _))=_
    have neq (i j : Slot) (hij : i≠j) : slotB i≠slotB j := fun he => hij (slot_injective he)
    fin_cases i
    · change T₂ (T₁ (T₀ (linkMap panelB (sampleLink panelB (slotB 0) (BlueTwistBox.time 0 s)))))=IndependentBStrip.physical 0 s
      rw [m₀,IndependentBStrip.physical,f₁ _ (neq 0 1 (by decide)),f₂ _ (neq 0 2 (by decide))]
    · change T₂ (T₁ (T₀ (linkMap panelB (sampleLink panelB (slotB 1) (BlueTwistBox.time 1 s)))))=IndependentBStrip.physical 1 s
      rw [f₀ _ (neq 1 0 (by decide)),m₁,IndependentBStrip.physical,f₂ _ (neq 1 2 (by decide))]
    · change T₂ (T₁ (T₀ (linkMap panelB (sampleLink panelB (slotB 2) (BlueTwistBox.time 2 s)))))=IndependentBStrip.physical 2 s
      rw [f₀ _ (neq 2 0 (by decide)),f₁ _ (neq 2 1 (by decide)),m₂]

/-- A single ambient homeomorphism identifies the whole physical
survivor and independent B, now matching the actual independent
smooth-box lane parameters (not the old transported B intervals). -/
theorem from_marked (H : R3 ≃ₜ R3)
    (hH : ∀ x : BlueSpliceGraphMatching.K,H (linkMap BlueSpliceData.splice (BlueSpliceGraphMatching.A x))=linkMap panelB (BlueSpliceGraphMatching.B x)) :
    ∃ G : R3 ≃ₜ R3,
      G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩ ∧
      G '' original 2=component panelB ⟨1,by decide +kernel⟩ ∧
      ∀ i : Slot,∀ s : Time,G (BlueSmoothBoxes.A (s.val,lane (laneOf i),0))=BlueSmoothBoxes.B (s.val,lane (laneOf i),0) := by
  obtain ⟨F,hF0,hF1,hF⟩ := BlueTwistSlotMarks.from_marked H hH
  obtain ⟨T,hT,_,ht⟩ := all_slots
  refine ⟨F.trans T,?_,?_,?_⟩
  · change (fun x => T (F x)) '' physicalBlack=_; rw [← (Set.image_image (T : R3 → R3) (F : R3 → R3) _),hF0,hT]
  · change (fun x => T (F x)) '' original 2=_; rw [← (Set.image_image (T : R3 → R3) (F : R3 → R3) _),hF1,hT]
  · intro i s
    rw [BlueSmoothBoxes.A_lane,BlueSmoothBoxes.B_lane]
    change T (F (linkMap panelA (sampleLink panelA (slotA i) (BlueTwistBox.time i s))))=_
    rw [hF,ht]


/-- The same global map identifies the complete complementary cores
outside the independently specified boxes. This is not a map of the
whole ambient boxes, which still requires an off-core extension. -/
theorem complementary_cores (G : R3 ≃ₜ R3)
    (hb : G '' physicalBlack=component panelB ⟨0,by decide +kernel⟩)
    (hr : G '' original 2=component panelB ⟨1,by decide +kernel⟩)
    (hm : ∀ i : Slot,∀ s : Time,G (BlueSmoothBoxes.A (s.val,lane (laneOf i),0))=BlueSmoothBoxes.B (s.val,lane (laneOf i),0)) :
    G '' (allSource \ (BlueSmoothBoxes.A '' SmoothThreeLane.box))=
      IndependentBStrip.allB \ (BlueSmoothBoxes.B '' SmoothThreeLane.box) := by
  have hS : G '' allSource=IndependentBStrip.allB := by
    unfold allSource IndependentBStrip.allB
    rw [image_union,hb,hr]
  have he : G '' (BlueSmoothBoxes.A '' BlueTwistProduct.straight)=BlueSmoothBoxes.B '' BlueTwistProduct.straight := by
    rw [image_image]
    apply image_congr
    rintro _ ⟨⟨j,t⟩,rfl⟩
    obtain ⟨i,rfl⟩ := lane_surjective j
    exact hm i t
  have diff_inter (S U : Set R3) : S\U=S\(S∩U) := by ext x; simp
  rw [diff_inter allSource,BlueSmoothBoxes.A_exact,image_diff G.injective,hS,he,← BlueSmoothBoxes.B_exact,← diff_inter]


#print axioms chartB_value
#print axioms orders
#print axioms timeA
#print axioms timeB
#print axioms one_slot
#print axioms all_slots
#print axioms from_marked
#print axioms complementary_cores
end KnotGeometry.BlueIndependentMarks
