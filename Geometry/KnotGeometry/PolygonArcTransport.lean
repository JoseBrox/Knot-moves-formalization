import KnotGeometry.StraightArcTransport
import KnotGeometry.MiterTube

/-! Move an interior subinterval of an actual polygon edge to another
interior subinterval of the same edge. The entire complement of that
edge in the polygonal link is fixed; every complete edge set is preserved.
Only a straight affine coordinate chart is needed, not a new mesh. -/
noncomputable section
namespace KnotGeometry.PolygonArcTransport
open Set PolygonCycle PolygonRealization SlabMoves StraightArcTransport

variable (L : Link)
def edgeSet (e : E L) : Set R3 := range (segment (start L e) (finish L e))
def otherEdges (e : E L) : Set R3 := ⋃ f : {f : E L // f≠e}, edgeSet L f.val

theorem other_compact (e : E L) : IsCompact (otherEdges L e) :=
  isCompact_iUnion (fun f => isCompact_range (continuous_segment (start L f.val) (finish L f.val)))

theorem other_mem (e f : E L) (h : f≠e) (t : Time) :
    segment (start L f) (finish L f) t∈otherEdges L e :=
  mem_iUnion.mpr ⟨⟨f,h⟩,⟨t,rfl⟩⟩

private theorem half_inj {e f : E L} {t u : Time} (ht : t.val<1) (hu : u.val<1)
    (h : sampleLink L e t=sampleLink L f u) : e=f ∧ t=u := by
  rcases e with ⟨i,e⟩; rcases f with ⟨j,f⟩
  have he : i=j := congrArg Sigma.fst h
  subst j
  have he' : sample e t=sample f u := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  obtain ⟨rfl,rfl⟩ := MiterTube.half_sample_injective ht hu he'
  exact ⟨rfl,rfl⟩

theorem interior_unique (hL : Good L) (e f : E L) (t u : Time) (ht : 0<t.val) (ht' : t.val<1)
    (h : segment (start L e) (finish L e) t=segment (start L f) (finish L f) u) : e=f ∧ t=u := by
  have he := linkMap_injective L hL (show linkMap L (sampleLink L e t)=linkMap L (sampleLink L f u) from h)
  rcases lt_or_eq_of_le u.property.2 with hu|hu
  · exact half_inj L ht' hu he
  · have hu' : u=oneTime := Subtype.ext hu
    subst u
    have he' : sampleLink L e t=sampleLink L (nextE f) zeroTime := by
      rw [he]; simp only [sampleLink,nextE,sample_end,vertex]
    have he'' := (half_inj L ht' (by norm_num [zeroTime]) he').2
    exact False.elim ((ne_of_gt ht) (congrArg Subtype.val he''))

variable (e : E L) (l h : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<1)

def scaled (t : ℝ) : ℝ := (t-l)/(h-l)

include hlh in
theorem scaled_mono : StrictMono (scaled l h) := fun _ _ ht => div_lt_div_of_pos_right (sub_lt_sub_right ht l) (sub_pos.mpr hlh)

variable (C : R3 ≃ₜ Space)
variable (hC : ∀ t : Time,C (segment (start L e) (finish L e) t)=axis (scaled l h t.val))

include hl hlh hh hC in
theorem chart_clear (hL : Good L) : Disjoint (C '' otherEdges L e) (interval 0 1) := by
  rw [Set.disjoint_left]
  rintro p ⟨q,hq,rfl⟩ ⟨s,hs,he⟩
  obtain ⟨f,hf⟩ := mem_iUnion.mp hq
  obtain ⟨u,hu⟩ := hf
  let t : Time := ⟨l+(h-l)*s,by
    have h₀ := mul_nonneg (sub_nonneg.mpr hlh.le) hs.1
    have h₁ := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hlh.le)
    constructor <;> linarith⟩
  have ht0 : 0<t.val := by dsimp [t]; linarith [mul_nonneg (sub_nonneg.mpr hlh.le) hs.1]
  have ht1 : t.val<1 := by dsimp [t]; linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hlh.le)]
  have ht : scaled l h t.val=s := by unfold scaled; dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlh)]
  have he' : segment (start L e) (finish L e) t=segment (start L f.val) (finish L f.val) u := by
    apply C.injective
    rw [hC,ht,hu,he]
  exact f.property (interior_unique L hL e f.val t u ht0 ht1 he').1.symm

include hlh hC in
theorem chart_edge : C '' edgeSet L e=interval (scaled l h 0) (scaled l h 1) := by
  ext p; constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨scaled l h t.val,⟨(scaled_mono l h hlh).monotone t.property.1,(scaled_mono l h hlh).monotone t.property.2⟩,(hC t).symm⟩
  · rintro ⟨s,hs,rfl⟩
    have h₀ : 0≤l+(h-l)*s := by
      have he := (div_le_iff₀ (sub_pos.mpr hlh)).mp (show (0-l)/(h-l)≤s from hs.1)
      linarith
    have h₁ : l+(h-l)*s≤1 := by
      have he := (le_div_iff₀ (sub_pos.mpr hlh)).mp (show s≤(1-l)/(h-l) from hs.2)
      linarith
    let t : Time := ⟨l+(h-l)*s,h₀,h₁⟩
    refine ⟨_,⟨t,rfl⟩,?_⟩
    rw [hC]
    congr 1
    unfold scaled; dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlh)]

variable (a b c d : ℝ) (ha : l<a) (hab : a<b) (hb : b<h)
variable (hc : l<c) (hcd : c<d) (hd : d<h)


include hl hlh hh hC ha hab hb hc hcd hd in
/-- The selected subintervals may be quite far apart along the edge;
only the transverse clearance is shrunk. No additional assumption on
the remaining components of the link is required. -/
theorem exists_transport (hL : Good L) :
    ∃ H : R3 ≃ₜ R3,
      (∀ f : E L,H '' edgeSet L f=edgeSet L f) ∧
      (∀ f : E L,f≠e → ∀ t : Time,H (segment (start L f) (finish L f) t)=segment (start L f) (finish L f) t) ∧
      (∀ t : Time,∀ u v : Time,u.val=a+(b-a)*t.val → v.val=c+(d-c)*t.val →
        H (segment (start L e) (finish L e) u)=segment (start L e) (finish L e) v) := by
  have hm := scaled_mono l h hlh
  have hs0 : scaled l h l=0 := by simp [scaled]
  have hs1 : scaled l h h=1 := by simp [scaled,ne_of_gt (sub_pos.mpr hlh)]
  obtain ⟨G,hG,hV,hE⟩ := StraightArcTransport.exists_motion (scaled l h a) (scaled l h b) (scaled l h c) (scaled l h d)
    (hs0 ▸ hm ha) (hm hab) (hs1 ▸ hm hb) (hs0 ▸ hm hc) (hm hcd) (hs1 ▸ hm hd)
    (C '' otherEdges L e) ((other_compact L e).image C.continuous) (chart_clear L e l h hl hlh hh C hC hL)
  let H := (C.trans G).trans C.symm
  have hfix (f : E L) (hf : f≠e) (t : Time) : H (segment (start L f) (finish L f) t)=segment (start L f) (finish L f) t := by
    change C.symm (G (C _))=_
    rw [hG _ ⟨_,other_mem L e f hf t,rfl⟩,Homeomorph.symm_apply_apply]
  refine ⟨H,?_,hfix,?_⟩
  · intro f
    by_cases hf : f=e
    · subst f
      have h₀ : scaled l h 0≤scaled l h l := hm.monotone hl.le
      have h₁ : scaled l h h≤scaled l h 1 := hm.monotone hh.le
      rw [hs0] at h₀
      rw [hs1] at h₁
      have he := hE (scaled l h 0) (scaled l h 1) h₀ h₁
      apply (Set.image_injective.mpr C.injective)
      rw [image_image,show (fun x => C (H x))=fun x => G (C x) from funext (fun x => C.apply_symm_apply _),← image_image,chart_edge L e l h hlh C hC,he]
    · have he : ∀ p∈edgeSet L f,H p=p := by rintro _ ⟨t,rfl⟩; exact hfix f hf t
      rw [image_congr he]; simp
  · intro t u v hu hv
    apply C.injective
    change C (C.symm (G (C _)))=C _
    rw [C.apply_symm_apply,hC,hC]
    have h₁ : scaled l h u.val=scaled l h a+(scaled l h b-scaled l h a)*t.val := by rw [hu]; unfold scaled; ring
    have h₂ : scaled l h v.val=scaled l h c+(scaled l h d-scaled l h c)*t.val := by rw [hv]; unfold scaled; ring
    rw [h₁,h₂]
    exact hV t.val t.property

#print axioms other_compact
#print axioms interior_unique
#print axioms chart_clear
#print axioms chart_edge
#print axioms exists_transport
end KnotGeometry.PolygonArcTransport
