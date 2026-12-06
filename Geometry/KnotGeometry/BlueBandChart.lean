import KnotGeometry.BlueDetourArc
import KnotGeometry.StagedTubeSystem

/-! A genuine three-dimensional chart on the exterior part of the actual
A detour band. This extends the *actual* flattened band to all of
three-space by a triangular coordinate change, with no change to the
marked detour surface. Its open subset in the upper surgery quotient
contains every band point except the attaching seam, avoids the full
blue/red tubes and identifies the entire source-core intersection as
the straight lower line, including an open continuation across the
two marked endpoints. The meridional-disk collar and its seam-adapted
attachment are separate obligations. -/
noncomputable section
namespace KnotGeometry.BlueBandChart
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BluePreferredSystem BlueRoundCoordinates
open BlueParallelBand (rad rad_bounds rad_eq top timeValue physicalTop)
open GraphDisks StraightenedRegions CollarStraightening PanelDisks
open StereographicExterior
open scoped Topology
set_option maxHeartbeats 6000000

def realHeight (v : ℝ) : ℝ := (v-1/2)/10
def realTime (ρ v : ℝ) : ℝ := (realHeight v+2-rad ρ/120)/(4-rad ρ/120)
def topX (ρ v : ℝ) : ℝ :=
  (chartA (20+20*realTime ρ v,200-rad ρ,-1+2*realTime ρ v)).1

theorem topX_marked (ρ : ℝ) (v : Time) :
    topX ρ v.val=(top ρ v).1 := rfl

theorem topX_continuous (ρ : ℝ) : Continuous (topX ρ) := by
  unfold topX realTime realHeight
  exact continuous_fst.comp (chartA.continuous.comp (by fun_prop))

def y₀ (ρ : ℝ) : ℝ := 200-rad ρ
def y₁ : ℝ := 2200/23

theorem gap_neg (ρ : ℝ) : y₁-y₀ ρ<0 := by
  unfold y₀ y₁
  linarith [(rad_bounds ρ).2]

def flat (ρ : ℝ) (q : R3) : R3 :=
  (mix (topX ρ q.2.1) 30 q.1+q.2.2,mix (y₀ ρ) y₁ q.1,realHeight q.2.1)

def uCoord (ρ : ℝ) (p : R3) : ℝ := (p.2.1-y₀ ρ)/(y₁-y₀ ρ)
def vCoord (p : R3) : ℝ := 10*p.2.2+1/2

def inverse (ρ : ℝ) (p : R3) : R3 :=
  (uCoord ρ p,vCoord p,p.1-mix (topX ρ (vCoord p)) 30 (uCoord ρ p))

theorem u_flat (ρ : ℝ) (q : R3) : uCoord ρ (flat ρ q)=q.1 := by
  unfold uCoord flat mix
  field_simp [(gap_neg ρ).ne] <;> ring

theorem v_flat (ρ : ℝ) (q : R3) : vCoord (flat ρ q)=q.2.1 := by
  unfold vCoord flat realHeight
  ring

theorem inverse_flat (ρ : ℝ) (q : R3) : inverse ρ (flat ρ q)=q := by
  unfold inverse
  rw [u_flat,v_flat]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change mix (topX ρ q.2.1) 30 q.1+q.2.2-mix (topX ρ q.2.1) 30 q.1=q.2.2
      ring

theorem flat_inverse (ρ : ℝ) (p : R3) : flat ρ (inverse ρ p)=p := by
  apply Prod.ext
  · change mix (topX ρ (vCoord p)) 30 (uCoord ρ p)+
      (p.1-mix (topX ρ (vCoord p)) 30 (uCoord ρ p))=p.1
    ring
  · apply Prod.ext
    · change mix (y₀ ρ) y₁ (uCoord ρ p)=p.2.1
      unfold mix uCoord
      field_simp [(gap_neg ρ).ne] <;> ring
    · change realHeight (vCoord p)=p.2.2
      unfold realHeight vCoord
      ring

theorem flat_continuous (ρ : ℝ) : Continuous (flat ρ) := by
  unfold flat mix realHeight
  have h : Continuous (fun q : R3 => topX ρ q.2.1) := (topX_continuous ρ).comp continuous_snd.fst
  exact (((continuous_const.sub continuous_fst).mul h).add
    (continuous_fst.mul continuous_const) |>.add continuous_snd.snd).prodMk
    ((((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const)).prodMk
      ((continuous_snd.fst.sub continuous_const).div_const _))

theorem inverse_continuous (ρ : ℝ) : Continuous (inverse ρ) := by
  have hu : Continuous (uCoord ρ) := by unfold uCoord; fun_prop
  have hv : Continuous vCoord := by unfold vCoord; fun_prop
  have ht := (topX_continuous ρ).comp hv
  unfold inverse mix
  exact hu.prodMk (hv.prodMk (continuous_fst.sub
    (((continuous_const.sub hu).mul ht).add (hu.mul continuous_const))))

def flatChart (ρ : ℝ) : R3 ≃ₜ R3 where
  toFun := flat ρ
  invFun := inverse ρ
  left_inv := inverse_flat ρ
  right_inv := flat_inverse ρ
  continuous_toFun := flat_continuous ρ
  continuous_invFun := inverse_continuous ρ

def physical (ρ : ℝ) : R3 ≃ₜ R3 := (flatChart ρ).trans chartA.symm

def markedPoint (p : Rect) : R3 := (p.1.val,p.2.val,0)

theorem flat_marked (ρ : ℝ) (p : Rect) :
    flat ρ (markedPoint p)=BlueParallelBand.flatBand ρ p := by
  change (mix (topX ρ p.2.val) 30 p.1.val+0,mix (y₀ ρ) y₁ p.1.val,realHeight p.2.val)=_
  rw [topX_marked,add_zero]
  rfl

theorem physical_marked (ρ : ℝ) (p : Rect) :
    physical ρ (markedPoint p)=BlueParallelBand.band ρ p := by
  change chartA.symm (flat ρ (markedPoint p))=chartA.symm (BlueParallelBand.flatBand ρ p)
  rw [flat_marked]

theorem physical_flat (ρ : ℝ) (q : R3) :
    chartA (physical ρ q)=flat ρ q := chartA.apply_symm_apply _

def spherical (ρ : ℝ) (q : R3) : Sphere3 := blueSphere (physical ρ q)

theorem spherical_continuous (ρ : ℝ) : Continuous (spherical ρ) :=
  blueSphere_continuous.comp (physical ρ).continuous

theorem spherical_injective (ρ : ℝ) : Function.Injective (spherical ρ) :=
  blueSphere_injective.comp (physical ρ).injective

theorem sphereEmbed_open : IsOpenMap sphereEmbed := by
  have h : IsOpen ({p : Sphere3 | p.val≠((0,1):ℂ × ℂ)}) :=
    (isClosed_eq (continuous_subtype_val : Continuous (Subtype.val : Sphere3 → ℂ × ℂ))
      continuous_const).isOpen_compl
  exact h.isOpenMap_subtype_val.comp stereo.isOpenMap

theorem spherical_open (ρ : ℝ) : IsOpenMap (spherical ρ) :=
  (sphereEmbed_open.comp blueChart.isOpenMap).comp (physical ρ).isOpenMap

def innerBox : Set R3 := {q | 20<q.1 ∧ q.1<40 ∧ 80<q.2.1 ∧ q.2.1<210 ∧
  -(1/10:ℝ)<q.2.2 ∧ q.2.2<1/10}

theorem innerBox_open : IsOpen innerBox :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt continuous_snd.snd continuous_const)))))

theorem innerBox_subset : innerBox⊆box gridA := by
  rintro p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨⟨h₁.le,h₂.le,h₃.le,h₄.le⟩,by simpa [MarkedDiskCollars.width] using And.intro h₅.le h₆.le⟩

theorem flat_marked_inner (ρ : ℝ) (p : Rect) (hp : 0<p.1.val) :
    flat ρ (markedPoint p)∈innerBox := by
  rw [flat_marked]
  obtain ⟨hx,hx'⟩ := BlueParallelBand.top_x ρ p.2
  obtain ⟨hr,hr'⟩ := rad_bounds ρ
  obtain ⟨hu,hu'⟩ := p.1.property
  obtain ⟨hv,hv'⟩ := BlueSourceBand.height_bounds p.2
  change 20<mix (top ρ p.2).1 30 p.1.val ∧ mix (top ρ p.2).1 30 p.1.val<40 ∧
    80<mix (200-rad ρ) (2200/23) p.1.val ∧
    mix (200-rad ρ) (2200/23) p.1.val<210 ∧
    -(1/10:ℝ)<BlueSourceBand.height p.2 ∧ BlueSourceBand.height p.2<1/10
  have hL : 20<mix (top ρ p.2).1 30 p.1.val := by
    unfold mix
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hx),
      mul_pos hp (by norm_num : (0:ℝ)<30-20)]
  have hR : mix (top ρ p.2).1 30 p.1.val<40 := by
    unfold mix
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hx'),
      mul_pos hp (by norm_num : (0:ℝ)<40-30)]
  have hy : (90:ℝ)≤mix (200-rad ρ) (2200/23) p.1.val :=
    mix_ge (by linarith) (by norm_num) hu hu'
  have hy' : mix (200-rad ρ) (2200/23) p.1.val≤200 :=
    mix_le (by linarith) (by norm_num) hu hu'
  exact ⟨hL,hR,by linarith,by linarith,hv,hv'⟩

variable (D : BlueActualDetour.Data)

def forbidden : Set Sphere3 := range ((upper D).tube ()) ∪
  (range ((actual D).tube (.inl ())) ∪ range ((actual D).tube (.inr 2)))

theorem forbidden_closed : IsClosed (forbidden D) :=
  (isCompact_range ((upper D).continuous_tube ())).isClosed.union
    ((isCompact_range ((actual D).continuous_tube (.inl ()))).isClosed.union
      (isCompact_range ((actual D).continuous_tube (.inr 2))).isClosed)

def domain : Set R3 := {q | 0<q.1 ∧ flat D.ρ q∈innerBox ∧ spherical D.ρ q∉forbidden D}

theorem domain_open : IsOpen (domain D) := by
  change IsOpen ({q : R3 | 0<q.1} ∩ ((flat D.ρ) ⁻¹' innerBox ∩
    (spherical D.ρ) ⁻¹' (forbidden D)ᶜ))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((innerBox_open.preimage (flat_continuous D.ρ)).inter
      ((forbidden_closed D).isOpen_compl.preimage (spherical_continuous D.ρ)))

theorem marked_in_domain (p : Rect) (hp : 0<p.1.val) : markedPoint p∈domain D := by
  refine ⟨hp,flat_marked_inner D.ρ p hp,?_⟩
  change spherical D.ρ (markedPoint p)∉forbidden D
  have he : spherical D.ρ (markedPoint p)=physicalBand D p :=
    congrArg blueSphere (physical_marked D.ρ p)
  rw [he]
  rintro (⟨t,ht⟩|⟨t,ht⟩|⟨t,ht⟩)
  · have hh := (upper_exact D p t ht.symm).1
    have hz := congrArg Subtype.val hh
    change p.1.val=0 at hz
    linarith
  · exact band_avoids_blue D p t ht.symm
  · exact band_avoids_red D p t ht.symm

/-- In the actual open chart the *whole* original nonblue source
link is exactly the lower vertical continuation, not just the two
marked endpoints. -/
theorem source_line (q : R3) (hq : q∈domain D) :
    physical D.ρ q∈other Figure2Realizations.panelA 2 ↔ q.1=1 ∧ q.2.2=0 := by
  have he : physical D.ρ q∈other Figure2Realizations.panelA 2 ↔ flat D.ρ q∈transportedA := by
    constructor
    · intro h
      exact ⟨physical D.ρ q,h,physical_flat D.ρ q⟩
    · rintro ⟨p,hp,he⟩
      have hh := chartA.injective (he.trans (physical_flat D.ρ q).symm)
      rw [← hh]
      exact hp
  rw [he]
  have hb := innerBox_subset hq.2.1
  have hf : flat D.ρ q∈transportedA ↔ flat D.ρ q∈markedA := by
    rw [← A_exact_region]
    exact ⟨fun h => ⟨h,hb⟩,fun h => h.1⟩
  rw [hf]
  have hgap := gap_neg D.ρ
  have hrad := rad_eq D.ρ ⟨D.positive.le,D.small⟩
  constructor
  · rintro (⟨s,_,_,h⟩|⟨s,_,_,h⟩)
    · have hy := congrArg (fun p : R3 => p.2.1) h
      change mix (y₀ D.ρ) y₁ q.1=200 at hy
      unfold mix y₀ at hy
      have hneg : (y₁-y₀ D.ρ)*q.1<0 := mul_neg_of_neg_of_pos hgap hq.1
      unfold y₀ at hneg
      rw [hrad] at hy hneg
      nlinarith [D.positive]
    · have hy := congrArg (fun p : R3 => p.2.1) h
      change mix (y₀ D.ρ) y₁ q.1=y₁ at hy
      have hz : (y₁-y₀ D.ρ)*(q.1-1)=0 := by unfold mix at hy; linear_combination hy
      have hu := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hgap.ne)
      have hx := congrArg Prod.fst h
      change mix (topX D.ρ q.2.1) 30 q.1+q.2.2=30 at hx
      rw [hu] at hx
      simp [mix] at hx
      exact ⟨hu,by linarith⟩
  · rintro ⟨hu,hw⟩
    right
    have hz₀ := hq.2.1.2.2.2.2.1
    have hz₁ := hq.2.1.2.2.2.2.2
    refine ⟨realHeight q.2.1,hz₀.le,hz₁.le,?_⟩
    simp [flat,mix,hu,hw,y₁]

abbrev Domain := ↥(domain D)

def exteriorPoint (q : Domain D) : Exterior (upper D) :=
  ⟨spherical D.ρ q.val,by
    intro h
    obtain ⟨i,t,_,he⟩ := (mem_removed _ _).mp h
    cases i
    exact q.property.2.2 (Or.inl ⟨t,he⟩)⟩

def fillMap (q : Domain D) : Filled (upper D) := Quot.mk _ (.inl (exteriorPoint D q))

theorem fillMap_continuous : Continuous (fillMap D) :=
  continuous_quot_mk.comp (continuous_inl.comp
    (((spherical_continuous D.ρ).comp continuous_subtype_val).subtype_mk _))

theorem fillMap_injective : Function.Injective (fillMap D) := by
  intro q q' h
  have he := DetourDisk.left_exact (upper D).surgeryAttach pieceInclusion
    (DetourDisk.attach_injective (upper D)) DetourDisk.piece_injective h
  exact Subtype.ext (spherical_injective D.ρ (congrArg (fun x : Exterior (upper D) => x.val) he))

theorem no_seam (q : Domain D) (v : Piece Unit) :
    fillMap D q≠Quot.mk _ (.inr v) := by
  intro h
  obtain ⟨b,hb,_⟩ := DetourDisk.cross_exact (upper D).surgeryAttach pieceInclusion
    (DetourDisk.attach_injective (upper D)) DetourDisk.piece_injective h
  rcases b with ⟨⟨⟩,u,w⟩
  exact q.property.2.2 (Or.inl ⟨(asDisk w,u),congrArg (fun x : Exterior (upper D) => x.val) hb⟩)

def sphericalImage (U : Set (Domain D)) : Set Sphere3 :=
  spherical D.ρ '' (Subtype.val '' U)

theorem quotient_preimage (U : Set (Domain D)) :
    (Quot.mk (Seam (upper D).surgeryAttach pieceInclusion)) ⁻¹' (fillMap D '' U)=
      Sum.inl '' (Subtype.val ⁻¹' (sphericalImage D U) : Set (Exterior (upper D))) := by
  ext p
  cases p with
  | inl x =>
    constructor
    · rintro ⟨q,hq,he⟩
      have hh := DetourDisk.left_exact (upper D).surgeryAttach pieceInclusion
        (DetourDisk.attach_injective (upper D)) DetourDisk.piece_injective he
      exact ⟨x,⟨q.val,⟨q,hq,rfl⟩,congrArg Subtype.val hh⟩,rfl⟩
    · rintro ⟨y,⟨a,⟨q,hq,hqa⟩,hay⟩,hy⟩
      have hxy : y=x := Sum.inl.inj hy
      subst y
      refine ⟨q,hq,congrArg (fun x : Exterior (upper D) =>
        Quot.mk (Seam (upper D).surgeryAttach pieceInclusion) (.inl x)) (Subtype.ext ?_)⟩
      change spherical D.ρ q.val=x.val
      rw [hqa,hay]
  | inr v =>
    constructor
    · rintro ⟨q,hq,he⟩
      exact (no_seam D q v he).elim
    · rintro ⟨x,hx,he⟩
      cases he

theorem fillMap_open : IsOpenMap (fillMap D) := by
  intro U hU
  have ho : IsOpen (sphericalImage D U) :=
    spherical_open D.ρ _ ((domain_open D).isOpenMap_subtype_val _ hU)
  apply (isQuotientMap_quot_mk :
    Topology.IsQuotientMap (Quot.mk (Seam (upper D).surgeryAttach pieceInclusion))).isOpen_preimage.mp
  rw [quotient_preimage]
  exact (Topology.IsOpenEmbedding.inl :
    Topology.IsOpenEmbedding (Sum.inl : Exterior (upper D) → Exterior (upper D) ⊕ Piece Unit)).isOpenMap _
      (ho.preimage continuous_subtype_val)

theorem fillMap_openEmbedding : Topology.IsOpenEmbedding (fillMap D) :=
  .of_continuous_injective_isOpenMap (fillMap_continuous D) (fillMap_injective D) (fillMap_open D)

theorem filling_band (p : Rect) (hp : 0<p.1.val) :
    fillMap D ⟨markedPoint p,marked_in_domain D p hp⟩ =
      DetourDisk.outsideClass (upper D) (longitude D) (-1) (detourBand D) p := by
  apply congrArg (fun x : Exterior (upper D) =>
    Quot.mk (Seam (upper D).surgeryAttach pieceInclusion) (.inl x))
  apply Subtype.ext
  exact congrArg blueSphere (physical_marked D.ρ p)

#print axioms flatChart
#print axioms physical_marked
#print axioms spherical_open
#print axioms innerBox_subset
#print axioms flat_marked_inner
#print axioms forbidden_closed
#print axioms domain_open
#print axioms marked_in_domain
#print axioms source_line
#print axioms fillMap_injective
#print axioms no_seam
#print axioms quotient_preimage
#print axioms fillMap_openEmbedding
#print axioms filling_band
end KnotGeometry.BlueBandChart
