import KnotGeometry.RibbonHeightAlignment

/-! Choose the supported vertical correction inside ANY open neighborhood
of the common simple-projection core. The radius and the height of the
slab are obtained by compactness, including the full miter seams. -/
noncomputable section
namespace KnotGeometry.RibbonAlignmentExistence
open Set PolygonCycle PolygonRealization MiterTube PlanarMiterRibbon MiterRibbonHeight RibbonHeightAlignment
set_option maxHeartbeats 300000

variable {P : Polygon} (D : Frames P)
variable (h δ : R2 → ℝ) (hh : Continuous h) (hd : Continuous δ)
variable (O : Set RibbonHeightAlignment.Space) (ho : IsOpen O)

def planarCore (_D : Frames P) (w : Circle) : R2 := projection (polygonMap P ((domainHomeo P.n).symm w))
def graphCore (w : Circle) : RibbonHeightAlignment.Space := (planarCore D w,h (planarCore D w))

theorem planarCore_cont : Continuous (planarCore D) :=
  (continuous_fst.prodMk continuous_snd.fst).comp ((continuous_polygonMap P).comp (domainHomeo P.n).symm.continuous)

variable (hc : ∀ w : Circle,graphCore D h w∈O) (hzero : ∀ w : Circle,δ (planarCore D w)=0)

include hh ho hc in
theorem vertical_clearance : ∃ b : ℝ,0<b ∧ ∀ w : Circle,∀ v : U,
    (planarCore D w,h (planarCore D w)+b*v.val)∈O := by
  let F : ℝ × (Circle × U) → RibbonHeightAlignment.Space := fun q => (planarCore D q.2.1,h (planarCore D q.2.1)+q.1*q.2.2.val)
  have hp : Continuous (fun q : ℝ × (Circle × U) => planarCore D q.2.1) := (planarCore_cont D).comp continuous_snd.fst
  have hF : Continuous F := hp.prodMk ((hh.comp hp).add (continuous_fst.mul (continuous_subtype_val.comp continuous_snd.snd)))
  let bad := F ⁻¹' Oᶜ
  have hb : IsClosed bad := ho.isClosed_compl.preimage hF
  have h0 (x : Circle × U) : (0,x)∉bad := by
    simp only [bad,mem_preimage,mem_compl_iff,not_not]
    simpa [F,graphCore] using hc x.1
  obtain ⟨e,he,hs⟩ := MiterTube.small_parameter bad hb h0
  refine ⟨e/2,by positivity,?_⟩
  intro w v
  have he' : |e/2|<e := by rw [abs_of_pos (by positivity)]; linarith
  have h := hs (e/2) he' (w,v)
  simpa only [bad,mem_preimage,mem_compl_iff,not_not,F] using h

include hh hd ho hzero in
/-- The entire closed target ribbon slab avoids the obstacle, and the
center discrepancy is uniformly small throughout it. -/
theorem ribbon_clearance (b : ℝ) (hb : 0<b)
    (hvert : ∀ w : Circle,∀ v : U,(planarCore D w,h (planarCore D w)+b*v.val)∈O) :
    ∃ e : ℝ,0<e ∧ ∀ σ : ℝ, |σ|<e →
      (∀ q : Model,|δ (ribbon D σ q)|<b/2) ∧
      (∀ q : Model,∀ v : U,(ribbon D σ q,h (ribbon D σ q)+b*v.val)∈O) := by
  let F : ℝ × (Model × U) → R2 := (fun q : ℝ × Model => ribbon D q.1 q.2) ∘ (fun q => (q.1,q.2.1))
  have hpr : Continuous (fun q : ℝ × (Model × U) => (q.1,q.2.1)) := continuous_fst.prodMk continuous_snd.fst
  have hF : Continuous F := (ribbon_joint D).comp hpr
  let G : ℝ × (Model × U) → RibbonHeightAlignment.Space := fun q => (F q,h (F q)+b*q.2.2.val)
  have hG : Continuous G := hF.prodMk ((hh.comp hF).add (continuous_const.mul (continuous_subtype_val.comp continuous_snd.snd)))
  let bad := {q : ℝ × (Model × U) | b/2≤|δ (F q)|} ∪ G ⁻¹' Oᶜ
  have hbad : IsClosed bad := (isClosed_le continuous_const (hd.comp hF).abs).union (ho.isClosed_compl.preimage hG)
  have h0 (x : Model × U) : (0,x)∉bad := by
    have he : F (0,x)=planarCore D x.1.2 := ribbon_zero D x.1
    rintro (ha|ha)
    · change b/2≤|δ (F (0,x))| at ha
      rw [he,hzero,abs_zero] at ha; linarith
    · change G (0,x)∉O at ha
      apply ha
      change (F (0,x),h (F (0,x))+b*x.2.val)∈O
      rw [he]; exact hvert x.1.2 x.2
  obtain ⟨e,he,hs⟩ := MiterTube.small_parameter bad hbad h0
  refine ⟨e,he,fun σ hσ => ⟨?_,?_⟩⟩
  · intro q
    have hp := hs σ hσ (q,origin)
    exact lt_of_not_ge (fun he => hp (Or.inl he))
  · intro q v
    by_contra hn
    exact hs σ hσ (q,v) (Or.inr hn)

include hh hd ho hc hzero in
/-- An ambient map of the entire finite space, with an open neighborhood
of exact height translation and support in the prescribed open set. -/
theorem exists_alignment (hi : Function.Injective (projection ∘ polygonMap P)) :
    ∃ (H : RibbonHeightAlignment.Space ≃ₜ RibbonHeightAlignment.Space) (N : Set RibbonHeightAlignment.Space),
      IsOpen N ∧ (∀ w : Circle,graphCore D h w∈N) ∧
      (∀ p∈N,H p=(p.1,p.2-δ p.1)) ∧
      (∀ p∉O,H p=p) := by
  obtain ⟨b,hb,hvert⟩ := vertical_clearance D h hh O ho hc
  obtain ⟨e,he,hsmall⟩ := ribbon_clearance D h δ hh hd O ho hzero b hb hvert
  obtain ⟨a,ha,ha1,haR⟩ := ribbon_exists D hi
  let σ := min a (e/2)
  have hσ : 0<σ := lt_min ha (by positivity)
  have hσa : σ≤a := min_le_left _ _
  have hσe : |σ|<e := by rw [abs_of_pos hσ]; exact (min_le_right _ _).trans_lt (by linarith)
  let C := PlanarMiterRibbon.chart D σ hσ (hσa.trans ha1.le) (haR σ hσ hσa).1
  have hC : ∀ q : Model,|δ (C.map q)|<b/2 := (hsmall σ hσe).1
  let H := RibbonHeightAlignment.ambient C h hh b hb δ hd hC rfl
  let N := VerticalHeightShear.shear h hh '' ((ribbon D (σ/2) '' PlanarMiterRibbon.inside) ×ˢ Ioo (-(b/2)) (b/2))
  refine ⟨H,N,?_,?_,?_,?_⟩
  · exact (VerticalHeightShear.shear h hh).isOpenMap _ ((ribbon_open D (σ/2) (by positivity) (by linarith [ha1,hσa])).prod isOpen_Ioo)
  · intro w
    refine ⟨(ribbon D (σ/2) (origin,w),0),⟨⟨(origin,w),by norm_num [PlanarMiterRibbon.inside,origin],rfl⟩,by constructor <;> linarith⟩,?_⟩
    change (ribbon D (σ/2) (origin,w),0+h (ribbon D (σ/2) (origin,w)))=graphCore D h w
    rw [ribbon_core,zero_add]; rfl
  · rintro p ⟨⟨p,z⟩,⟨⟨q,hq,rfl⟩,hz⟩,rfl⟩
    let v : Model := (scaled (σ/2) σ hσ (by positivity) (by linarith) q.1,q.2)
    have heq : C.map v=ribbon D (σ/2) q := (scaled_ribbon D (σ/2) σ hσ (by positivity) (by linarith) q.1 q.2).symm
    have hv : |v.1.val|≤1/2 := by
      change |σ/2/σ*q.1.val|≤1/2
      have heq' : σ/2/σ=(1/2:ℝ) := by field_simp [hσ.ne'] <;> ring
      rw [heq',abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      have hq' := abs_le.mpr q.1.property
      linarith
    let x : Box b := (v,⟨z,by constructor <;> linarith [hz.1,hz.2]⟩)
    have hx : slabMap C h b x=VerticalHeightShear.shear h hh (ribbon D (σ/2) q,z) := by
      change (C.map v,h (C.map v)+z)=(ribbon D (σ/2) q,z+h (ribbon D (σ/2) q))
      rw [heq]; congr 1; ring
    have htrans := ambient_translate C h hh b hb δ hd hC rfl x hv (abs_le.mpr ⟨hz.1.le,hz.2.le⟩)
    change H (slabMap C h b x)=(C.map v,h (C.map v)+z-δ (C.map v)) at htrans
    rw [hx,heq] at htrans
    rw [htrans]; change _=(ribbon D (σ/2) q,z+h (ribbon D (σ/2) q)-δ (ribbon D (σ/2) q)); congr 1; ring
  · intro p hp
    apply ambient_off C h hh b hb δ hd hC rfl
    rintro ⟨⟨q,z⟩,_,rfl⟩
    let v : U := ⟨z.val/b,by
      constructor
      · exact (le_div_iff₀ hb).mpr (by simpa using z.property.1)
      · exact (div_le_iff₀ hb).mpr (by simpa using z.property.2)⟩
    have hval : b*v.val=z.val := by change b*(z.val/b)=z.val; field_simp [hb.ne']
    apply hp
    change (ribbon D σ q,h (ribbon D σ q)+z.val)∈O
    rw [← hval]; exact (hsmall σ hσe).2 q v

#print axioms vertical_clearance
#print axioms ribbon_clearance
#print axioms exists_alignment
end KnotGeometry.RibbonAlignmentExistence
