import KnotGeometry.RibbonAlignmentExistence

/-! Two genuine simple-projection miter tubes with matched core points.
After a relative vertical correction their small neighborhoods share an
exact center-height function on the plane. The planar comparison is
kept explicit: this is not yet a comparison of the two ribbon images. -/
noncomputable section
namespace KnotGeometry.PairedRibbonCenters
open Set PolygonCycle PolygonRealization MiterTube PlanarMiterRibbon MiterRibbonHeight RibbonAlignmentExistence FramingCoordinates
set_option maxHeartbeats 1500000

variable {A B : Polygon} (DA : Frames A) (DB : Frames B)
variable (P : R2 ≃ₜ R2) (C : Circle ≃ₜ Circle) (d : R2 → ℝ) (hd : Continuous d)

def moved (r : ℝ) (t : Torus) : MiterRibbonHeight.Space :=
  (P (projection (tube DA r t)),(tube DA r t).2.2+d (projection (tube DA r t)))

include hd in
theorem moved_joint : Continuous (fun q : ℝ × Torus => moved DA P d q.1 q.2) := by
  have ht := tube_joint DA
  have hp := (continuous_fst.prodMk continuous_snd.fst).comp ht
  exact (P.continuous.comp hp).prodMk (ht.snd.snd.add (hd.comp hp))

variable (hmark : ∀ w : Circle, moved DA P d 0 (zeroDisk,C w)=
    (planarCore DB w,center (P := B) w))
variable (O : Set MiterRibbonHeight.Space) (ho : IsOpen O)
variable (hO : ∀ w : Circle,(planarCore DB w,center (P := B) w)∈O)

include hd hmark ho hO in
/-- The same correction works at every sufficiently small source and
 target radius. It fixes the entire complement of the chosen open set
 and the common center graph, with no angular-transition hypotheses. -/
theorem align (ha : Function.Injective (projection ∘ polygonMap A))
    (hb : Function.Injective (projection ∘ polygonMap B)) :
    ∃ (H : MiterRibbonHeight.Space ≃ₜ MiterRibbonHeight.Space) (h : R2 → ℝ) (e : ℝ),
      Continuous h ∧ 0<e ∧ (∀ p∉O,H p=p) ∧
      (∀ w,H (planarCore DB w,center (P := B) w)=(planarCore DB w,center (P := B) w)) ∧
      ∀ r : ℝ,0<r → r≤e → ∀ (z : Disk) (w : Circle),
        H (moved DA P d r (z,w))=(P (ribbon DA r (realPart z,w)),h (P (ribbon DA r (realPart z,w)))+r*z.val.im) ∧
        tube DB r (z,w)=(let p := ribbon DB r (realPart z,w); (p.1,p.2,h p+r*z.val.im)) := by
  obtain ⟨a,ha0,_,haR⟩ := ribbon_exists DA ha
  obtain ⟨b,hb0,_,hbR⟩ := ribbon_exists DB hb
  obtain ⟨f,hf,hfa⟩ := height_extension DA a (haR a ha0 le_rfl).1
  obtain ⟨h,hh,hhb⟩ := height_extension DB b (hbR b hb0 le_rfl).1
  let k : R2 → ℝ := fun p => f (P.symm p)+d (P.symm p)
  let δ : R2 → ℝ := fun p => k p-h p
  have hk : Continuous k := (hf.comp P.symm.continuous).add (hd.comp P.symm.continuous)
  have hδ : Continuous δ := hk.sub hh
  have hB (w : Circle) : h (planarCore DB w)=center (P := B) w := by
    have he := hhb (origin,w)
    rw [ribbon_core] at he; exact he
  have hA (w : Circle) : f (planarCore DA w)=center (P := A) w := by
    have he := hfa (origin,w)
    rw [ribbon_core] at he; exact he
  have hmark' (w : Circle) : P (planarCore DA (C w))=planarCore DB w ∧
    center (P := A) (C w)+d (planarCore DA (C w))=center (P := B) w := by
    have he := hmark w
    unfold moved at he
    rw [tube_core] at he
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hz (w : Circle) : δ (planarCore DB w)=0 := by
    change f (P.symm (planarCore DB w))+d (P.symm (planarCore DB w))-h (planarCore DB w)=0
    have hp : P.symm (planarCore DB w)=planarCore DA (C w) := by rw [← (hmark' w).1,P.symm_apply_apply]
    rw [hp,hA,hB,(hmark' w).2,sub_self]
  have hgraph (w : Circle) : graphCore DB h w∈O := by
    unfold graphCore; rw [hB]; exact hO w
  obtain ⟨H,N,hN,hNcore,htrans,hfix⟩ := exists_alignment DB h δ hh hδ O ho hgraph hz hb
  let bad : Set (ℝ × Torus) := (fun q => moved DA P d q.1 q.2) ⁻¹' Nᶜ
  have hbad : IsClosed bad := hN.isClosed_compl.preimage (moved_joint DA P d hd)
  have h0 (t : Torus) : (0,t)∉bad := by
    intro hn
    have he : moved DA P d 0 t=moved DA P d 0 (zeroDisk,t.2) := by
      unfold moved tube
      rw [spatial_zero,spatial_zero]
    change moved DA P d 0 t∉N at hn
    rw [he,← C.apply_symm_apply t.2,hmark] at hn
    apply hn
    simpa [graphCore,hB] using hNcore (C.symm t.2)
  obtain ⟨c,hc,hcN⟩ := MiterTube.small_parameter bad hbad h0
  let e := min a (min b (c/2))
  have he : 0<e := lt_min ha0 (lt_min hb0 (by positivity))
  refine ⟨H,h,e,hh,he,hfix,?_,?_⟩
  · intro w
    have hmem : (planarCore DB w,center (P := B) w)∈N := by simpa [graphCore,hB] using hNcore w
    rw [htrans _ hmem]; simp [hz]
  · intro r hr hre z w
    have hra : r≤a := hre.trans (min_le_left _ _)
    have hrb : r≤b := hre.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrc : |r|<c := by rw [abs_of_pos hr]; exact (hre.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)
    have hmem : moved DA P d r (z,w)∈N := by
      by_contra hn
      exact hcN r hrc (z,w) hn
    constructor
    · rw [htrans _ hmem]
      unfold moved
      rw [tube_projection,tube_height]
      change (_,center (P := A) w+r*z.val.im+d (ribbon DA r (realPart z,w))-δ (P (ribbon DA r (realPart z,w))))=_
      unfold δ k
      rw [P.symm_apply_apply,height_small DA a f hfa ha0 r hr.le hra]
      congr 1; ring
    · exact tube_graph DB b h hhb hb0 r hr.le hrb z w

#print axioms moved_joint
#print axioms align
end KnotGeometry.PairedRibbonCenters
