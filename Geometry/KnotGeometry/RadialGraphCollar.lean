import KnotGeometry.AnnularPeripheralComparison
import KnotGeometry.CoreExteriorFraming

/-! A nested solid torus whose boundary is a positive single-valued
radial graph has an actual marked annular product. The entire deleted
region is forced by the boundary graph and the common core; it is not
assumed as another hypothesis. The angular map must be an actual
homeomorphism, and its diagonal isotopy is kept explicit. -/
noncomputable section
namespace KnotGeometry.RadialGraphCollar
open Set FramedTubes FramingCoordinates SolidTorusExtension CoreTubeFilling
open CoreExteriorFraming AnnularPeripheralComparison PeripheralBoundaryExtension
open scoped Topology
abbrev I := ↥(Icc (0:ℝ) 1)

def ray (s : I) (b : Boundary) : Torus :=
  (diskOf (s.val • b.1.val) (by rw [norm_smul,Real.norm_of_nonneg s.property.1,circleNorm,mul_one]; exact s.property.2),b.2)

theorem ray_norm (s : I) (b : Boundary) : ‖(ray s b).1.val‖=s.val := by
  change ‖s.val • b.1.val‖=s.val
  rw [norm_smul,Real.norm_of_nonneg s.property.1,circleNorm,mul_one]

theorem ray_continuous : Continuous (fun p : I×Boundary => ray p.1 p.2) :=
  (((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd.fst)).subtype_mk _).prodMk continuous_snd.snd

theorem ray_zero (b : Boundary) : ray ⟨0,by norm_num⟩ b=(zeroDisk,b.2) := by
  apply Prod.ext
  · apply Subtype.ext; change (0:ℝ) • b.1.val=0; simp
  · rfl

theorem ray_one (b : Boundary) : ray ⟨1,by norm_num⟩ b=fillingInclusion b := by
  apply Prod.ext
  · apply Subtype.ext; exact one_smul ℝ b.1.val
  · rfl

theorem ray_inj {s t : I} {b c : Boundary} (hs : 0<s.val) (h : ray s b=ray t c) : s=t ∧ b=c := by
  have he : s=t := Subtype.ext (by rw [← ray_norm s b,h,ray_norm])
  subst t
  refine ⟨rfl,Prod.ext ?_ (congrArg (fun z : Torus => z.2) h)⟩
  apply Subtype.ext
  have hh : s.val • b.1.val=s.val • c.1.val := congrArg (fun p : Torus => p.1.val) h
  have hh' := congrArg (fun z : ℂ => s.val⁻¹ • z) hh
  simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using hh'

def radial (x : Torus) (hx : x.1.val≠0) : Boundary := (unitFactor x.1.val hx,x.2)
def radius (x : Torus) : I := ⟨‖x.1.val‖,norm_nonneg _,diskNorm x.1⟩

theorem ray_recover (x : Torus) (hx : x.1.val≠0) : ray (radius x) (radial x hx)=x := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖x.1.val‖ • (x.1.val/(‖x.1.val‖:ℂ))=x.1.val
    rw [Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx))
  · rfl

variable (L : FramedTubes Torus Unit) (hin : ∀ i t,L.tube i t∈tubeInterior)
variable (hcore : ∀ w : Circle,(zeroDisk,w)∈L.removed)
variable (p : Boundary → I) (hp : Continuous p)
variable (hpos : ∀ b,0<(p b).val) (hlt : ∀ b,(p b).val<1)
variable (F : Boundary ≃ₜ Boundary)
variable (hboundary : ∀ b,L.tube () (fillingInclusion b)=ray (p (F b)) (F b))

/-- The tube range is the union of its open interior and parametrized boundary. -/
theorem range_split (x : Torus) : x∈range (L.tube ()) → x∉L.removed → ∃ b,L.tube () (fillingInclusion b)=x := by
  rintro ⟨t,rfl⟩ h
  have hn : ‖t.1.val‖=1 := le_antisymm (diskNorm _) (le_of_not_gt (fun hn => h ((mem_removed L _).mpr ⟨(),t,hn,rfl⟩)))
  let b : Boundary := (⟨t.1.val,by simpa [Metric.mem_sphere,dist_zero_right] using hn⟩,t.2)
  exact ⟨b,congrArg (L.tube ()) (Prod.ext (Subtype.ext rfl) rfl)⟩

include hpos hboundary in
theorem on_boundary_iff (s : I) (b : Boundary) :
    (∃ c,L.tube () (fillingInclusion c)=ray s b) ↔ s=p b := by
  constructor
  · rintro ⟨c,hc⟩
    rw [hboundary] at hc
    obtain ⟨h₁,h₂⟩ := ray_inj (hpos (F c)) hc
    rw [h₂] at h₁
    exact h₁.symm
  · intro hs
    refine ⟨F.symm b,?_⟩
    rw [hboundary,F.apply_symm_apply,hs]

private theorem separated : Disjoint L.removed (range (L.tube ()))ᶜ := by
  rw [disjoint_left]
  intro x hx hn
  obtain ⟨i,t,_,he⟩ := (mem_removed L x).mp hx
  cases i
  exact hn ⟨t,he⟩

include hin hcore hboundary hpos hlt in
/-- Along a complete radial fibre, the only transition between the
actual removed set and the exterior of the closed tube occurs at the
prescribed boundary radius. Connectedness proves both inequalities. -/
theorem ray_removed (s : I) (b : Boundary) : ray s b∈L.removed ↔ s.val<(p b).val := by
  let R (t : I) := ray t b
  have hR : Continuous R := ray_continuous.comp (continuous_id.prodMk continuous_const)
  let U := R ⁻¹' L.removed
  let V := R ⁻¹' (range (L.tube ()))ᶜ
  have hU : IsOpen U := L.removed_open.preimage hR
  have hV : IsOpen V := (isCompact_range (L.continuous_tube ())).isClosed.isOpen_compl.preimage hR
  have hd : Disjoint U V := (separated L).preimage R
  have hcov (t : I) (ht : t≠p b) : t∈U∪V := by
    by_cases h : R t∈L.removed
    · exact Or.inl h
    · apply Or.inr
      intro hr
      exact ht ((on_boundary_iff L p hpos F hboundary t b).mp (range_split L _ hr h))
  have hlo : Iio (p b)⊆U := by
    apply IsPreconnected.subset_left_of_subset_union hU hV hd
    · intro t ht; exact hcov t (ne_of_lt ht)
    · refine ⟨⟨0,by norm_num⟩,hpos b,?_⟩
      change ray ⟨0,by norm_num⟩ b∈L.removed
      rw [ray_zero]; exact hcore b.2
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have he : Subtype.val '' Iio (p b)=Ico (0:ℝ) (p b).val := by
        ext x; constructor
        · rintro ⟨q,hq,rfl⟩; exact ⟨q.property.1,hq⟩
        · intro hx; exact ⟨⟨x,hx.1,hx.2.le.trans (p b).property.2⟩,hx.2,rfl⟩
      rw [he]; exact isPreconnected_Ico
  have hhi : Ioi (p b)⊆V := by
    apply IsPreconnected.subset_right_of_subset_union hU hV hd
    · intro t ht; exact hcov t (ne_of_gt ht)
    · refine ⟨⟨1,by norm_num⟩,hlt b,?_⟩
      change ray ⟨1,by norm_num⟩ b∉range (L.tube ())
      rintro ⟨t,ht⟩
      have hn := hin () t
      rw [ht,ray_one] at hn
      change ‖b.1.val‖<1 at hn
      rw [circleNorm] at hn
      exact (lt_irrefl _ hn)
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have he : Subtype.val '' Ioi (p b)=Ioc (p b).val (1:ℝ) := by
        ext x; constructor
        · rintro ⟨q,hq,rfl⟩; exact ⟨hq,q.property.2⟩
        · intro hx; exact ⟨⟨x,(p b).property.1.trans hx.1.le,hx.2⟩,hx.1,rfl⟩
      rw [he]; exact isPreconnected_Ioc
  constructor
  · intro h
    rcases lt_trichotomy s (p b) with h₁|h₁|h₁
    · exact h₁
    · have h' := (on_boundary_iff L p hpos F hboundary s b).mpr h₁
      obtain ⟨c,hc⟩ := h'
      exact False.elim (L.boundary_avoids () c (hc.symm ▸ h))
    · exact False.elim (Set.disjoint_left.mp hd h (hhi h₁))
  · exact fun h => hlo h


/-- The annular coordinate interpolates from the boundary graph to the
unchanged outer boundary. -/
def interp (b : Boundary) (t : I) : I :=
  ⟨(p b).val+(1-(p b).val)*t.val,by
    constructor
    · exact add_nonneg (p b).property.1 (mul_nonneg (sub_nonneg.mpr (p b).property.2) t.property.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr (p b).property.2) (sub_nonneg.mpr t.property.2)]⟩

theorem interp_ge (b : Boundary) (t : I) : (p b).val≤(interp p b t).val := by
  change (p b).val≤(p b).val+(1-(p b).val)*t.val
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (p b).property.2) t.property.1)

def annulusPoint (q : I×Boundary) : Exterior L :=
  ⟨ray (interp p q.2 q.1) q.2,fun hn => (not_lt_of_ge (interp_ge p q.2 q.1)) ((ray_removed L hin hcore p hpos hlt F hboundary _ _).mp hn)⟩

include hp in
theorem annulusPoint_continuous : Continuous (annulusPoint L hin hcore p hpos hlt F hboundary) := by
  have h : Continuous (fun q : I×Boundary => interp p q.2 q.1) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (hp.comp continuous_snd)).add
      ((continuous_const.sub (continuous_subtype_val.comp (hp.comp continuous_snd))).mul (continuous_subtype_val.comp continuous_fst))
  exact (ray_continuous.comp (h.prodMk continuous_snd)).subtype_mk _

theorem annulusPoint_bijective : Function.Bijective (annulusPoint L hin hcore p hpos hlt F hboundary) := by
  constructor
  · rintro ⟨s,b⟩ ⟨t,c⟩ he
    have he' : ray (interp p b s) b=ray (interp p c t) c := congrArg Subtype.val he
    obtain ⟨hs,hb⟩ := ray_inj ((hpos b).trans_le (interp_ge p b s)) he'
    subst c
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    have hr : (1-(p b).val)*s.val=(1-(p b).val)*t.val := by
      have hh := congrArg Subtype.val hs
      change (p b).val+(1-(p b).val)*s.val=(p b).val+(1-(p b).val)*t.val at hh
      linarith
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr (hlt b))) hr
  · intro x
    have hn : x.val.1.val≠0 := by
      intro hn
      have he : x.val=(zeroDisk,x.val.2) := Prod.ext (Subtype.ext hn) rfl
      exact x.property (he ▸ hcore x.val.2)
    let b := radial x.val hn
    have he := ray_recover x.val hn
    have hge : (p b).val≤(radius x.val).val := le_of_not_gt (fun h => x.property (he ▸ (ray_removed L hin hcore p hpos hlt F hboundary _ _).mpr h))
    let t : I := ⟨((radius x.val).val-(p b).val)/(1-(p b).val),
      div_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr (hlt b).le),
      (div_le_one (sub_pos.mpr (hlt b))).mpr (sub_le_sub_right (radius x.val).property.2 _)⟩
    refine ⟨(t,b),Subtype.ext ?_⟩
    change ray (interp p b t) b=x.val
    have ht : interp p b t=radius x.val := by
      apply Subtype.ext
      change (p b).val+(1-(p b).val)*(((radius x.val).val-(p b).val)/(1-(p b).val))=(radius x.val).val
      field_simp [ne_of_gt (sub_pos.mpr (hlt b))]
    rw [ht]
    exact he

def annulusChart : (I×Boundary) ≃ₜ Exterior L :=
  (Equiv.ofBijective _ (annulusPoint_bijective L hin hcore p hpos hlt F hboundary)).toHomeomorphOfContinuousClosed
    (annulusPoint_continuous L hin hcore p hp hpos hlt F hboundary)
    (annulusPoint_continuous L hin hcore p hp hpos hlt F hboundary).isClosedMap

theorem chart_outer (b : Boundary) : annulusChart L hin hcore p hp hpos hlt F hboundary (⟨1,by norm_num⟩,b)=LocalTubeCancellation.innerAttach L hin b := by
  apply Subtype.ext
  change ray (interp p b ⟨1,by norm_num⟩) b=fillingInclusion b
  have he : interp p b ⟨1,by norm_num⟩=⟨1,by norm_num⟩ := by
    apply Subtype.ext
    change (p b).val+(1-(p b).val)*1=1
    ring
  rw [he,ray_one]

theorem chart_inner (b : Boundary) : annulusChart L hin hcore p hp hpos hlt F hboundary (⟨0,by norm_num⟩,F b)=L.originalAttach ((),b) := by
  apply Subtype.ext
  change ray (interp p (F b) ⟨0,by norm_num⟩) (F b)=L.tube () (fillingInclusion b)
  have he : interp p (F b) ⟨0,by norm_num⟩=p (F b) := by
    apply Subtype.ext
    change (p (F b)).val+(1-(p (F b)).val)*0=(p (F b)).val
    ring
  rw [he,hboundary]

variable (r : ℝ) (hr : 0<r) (hr' : r<1)

private theorem core_inside (w : Circle) : (zeroDisk,w)∈(coreTube r hr hr').removed := by
  rw [core_removed]
  change ‖(0:ℂ)‖<r
  simpa using hr

private theorem core_boundary (b : Boundary) :
    (coreTube r hr hr').tube () (fillingInclusion b)=ray (⟨r,hr.le,hr'.le⟩ : I) b := by
  apply Prod.ext
  · apply Subtype.ext; rfl
  · rfl

def standardChart : (I×Boundary) ≃ₜ E r hr hr' :=
  annulusChart (coreTube r hr hr') (FilledTubeCollar.inside r hr hr') (core_inside r hr hr')
    (fun _ => ⟨r,hr.le,hr'.le⟩) continuous_const (fun _ => hr) (fun _ => hr') (Homeomorph.refl _) (core_boundary r hr hr')

theorem standard_outer (b : Boundary) : standardChart r hr hr' (⟨1,by norm_num⟩,b)=outerBoundary r hr hr' b :=
  chart_outer _ _ _ _ _ _ _ _ _ b

theorem standard_inner (b : Boundary) : standardChart r hr hr' (⟨0,by norm_num⟩,b)=(coreTube r hr hr').originalAttach ((),b) :=
  chart_inner _ _ _ _ _ _ _ _ _ b

/-- A positive radial graph with an actual boundary angular homeomorphism
and a diagonal isotopy suffices for the marked annular product, with
its two exact seam identities. No nested-tube uniqueness is assumed. -/
def markedCollar (D : DiagonalIsotopy F) : MarkedCollar L hin r hr hr' where
  exterior := (annulusChart L hin hcore p hp hpos hlt F hboundary).symm.trans (standardChart r hr hr')
  boundary := F
  outer := by
    intro b
    rw [Homeomorph.trans_apply,← chart_outer L hin hcore p hp hpos hlt F hboundary,Homeomorph.symm_apply_apply,standard_outer]
  inner := by
    intro b
    rw [Homeomorph.trans_apply,← chart_inner L hin hcore p hp hpos hlt F hboundary,Homeomorph.symm_apply_apply,standard_inner]
  isotopy := D

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The same explicit product gives an equivalence of the two independently
defined filling quotients. The radial graph and diagonal isotopy remain
geometric hypotheses. -/
def radialFilling (D : DiagonalIsotopy F) (Q : FramedTubes X Unit) :
    Filled (LocalTubeCancellation.nestedTube Q L hin) ≃ₜ Filled Q :=
  AnnularPeripheralComparison.actualFilling L hin r hr hr' (markedCollar L hin hcore p hp hpos hlt F hboundary r hr hr' D) Q

#print axioms markedCollar
#print axioms radialFilling
#print axioms ray_removed
#print axioms annulusChart
#print axioms chart_outer
#print axioms chart_inner
end KnotGeometry.RadialGraphCollar
