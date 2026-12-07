import KnotGeometry.BlueUpperGermMotion

/-! Place the compact inverse-chart motion inside the actual preferred
upper tube, relative to its whole boundary, its core and every other
framed tube. This supplies a new peripheral marking with exact circular
coordinates near the puncture. -/
noncomputable section
namespace KnotGeometry.BlueUpperBoxPlacement
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle PolygonRealization
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueNestedPair
open BlueUpperChartGerms BlueUpperChartExact BlueUpperGermMotion BoxGermExtension FibreGermExtension
open BlueRoundCoordinates CollarStraightening SlabMoves
open scoped Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def physicalHomeo : Point ≃ₜ R3 where
  toFun p := physical p.1.1 p.1.2 p.2
  invFun p := ((p.2.1-200,p.2.2-(p.1-30)/10),p.1-30)
  left_inv := by
    rintro ⟨⟨u,v⟩,l⟩
    change ((200+u-200,l/10+v-(30+l-30)/10),30+l-30)=((u,v),l)
    apply Prod.ext (Prod.ext (by ring) (by ring)) (by ring)
  right_inv := by
    rintro ⟨x,y,z⟩
    change (30+(x-30),200+(y-200),(x-30)/10+(z-(x-30)/10))=(x,y,z)
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  continuous_toFun := by unfold physical; fun_prop
  continuous_invFun := by fun_prop

def placement (b : ℝ) (p : Box b) : Sphere3 := blueSphere (physicalHomeo (coords p))

theorem coords_injective (b : ℝ) : Function.Injective (coords : Box b → Point) := by
  rintro ⟨⟨u,v⟩,l⟩ ⟨⟨u',v'⟩,l'⟩ h
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun p : Point => p.1.1) h)) (Subtype.ext (congrArg (fun p : Point => p.1.2) h))) (Subtype.ext (congrArg Prod.snd h))

theorem placement_continuous (b : ℝ) : Continuous (placement b) :=
  blueSphere_continuous.comp (physicalHomeo.continuous.comp (coords_continuous b))

theorem placement_injective (b : ℝ) : Function.Injective (placement b) :=
  blueSphere_injective.comp (physicalHomeo.injective.comp (coords_injective b))

theorem placement_open (b : ℝ) : IsOpen (placement b '' {p | inside p}) := by
  have he : placement b '' {p | inside p} = blueSphere '' (physicalHomeo '' {p : Point | |p.1.1|<b ∧ |p.1.2|<b ∧ |p.2|<b}) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨_,⟨coords p,hp,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨((⟨p.1.1,abs_le.mp hp.1.le⟩,⟨p.1.2,abs_le.mp hp.2.1.le⟩),⟨p.2,abs_le.mp hp.2.2.le⟩),hp,rfl⟩
  rw [he]
  exact (MeridianCompressionAmbient.sphereEmbed_open.comp blueChart.isOpenMap) _ (physicalHomeo.isOpenMap _
    ((isOpen_lt (continuous_fst.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (continuous_snd.comp continuous_fst).abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))))

def chart (b : ℝ) : RelativeChartMotion.Chart (X := Sphere3) (K := Box b) :=
  ⟨placement b,placement_continuous b,placement_injective b,{p | inside p},placement_open b⟩

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

def time {b : ℝ} (hb : b≤1) (p : Box b) : Time := ⟨(p.2.val+10)/20,by
  obtain ⟨hl,hu⟩ := p.2.property
  constructor <;> linarith⟩

def normal {b : ℝ} (hb : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (p : Box b) : Disk :=
  diskOf (E.D.ρ⁻¹ • (⟨p.1.1.val,p.1.2.val⟩ : ℂ)) (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have h : ‖(⟨p.1.1.val,p.1.2.val⟩:ℂ)‖≤2*b := by
      calc
        _ ≤ |p.1.1.val|+|p.1.2.val| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2*b := by linarith [abs_le.mpr p.1.1.property,abs_le.mpr p.1.2.property]
    rw [← div_eq_inv_mul]
    exact (div_le_one hρ).mpr (h.trans hb.le))

theorem normal_inner {b : ℝ} (hb : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (p : Box b) : ‖(normal (E:=E) hb hρ p).val‖<1 := by
  change ‖E.D.ρ⁻¹ • (⟨p.1.1.val,p.1.2.val⟩ : ℂ)‖<1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),← div_eq_inv_mul,div_lt_one hρ]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by change |p.1.1.val|+|p.1.2.val|<E.D.ρ; linarith [abs_le.mpr p.1.1.property,abs_le.mpr p.1.2.property])

theorem placement_value {b : ℝ} (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (p : Box b) :
    placement b p = C.L.tube upperIndex (normal (E:=E) hr hρ p,BlueParallelBand.longitude (time hb p)) := by
  rw [BluePeripheralSource.upper_section]
  unfold placement
  apply congrArg blueSphere
  change physical p.1.1.val p.1.2.val p.2.val = _
  unfold physical time normal
  simp only [diskOf,Complex.smul_re,Complex.smul_im]
  have he : E.D.ρ*E.D.ρ⁻¹=1 := mul_inv_cancel₀ hρ.ne'
  apply Prod.ext
  · ring
  · apply Prod.ext
    · change 200+p.1.1.val=200+E.D.ρ*(E.D.ρ⁻¹*p.1.1.val)
      rw [← mul_assoc,he,one_mul]
    · change p.2.val/10+p.1.2.val= -1+2*((p.2.val+10)/20)+E.D.ρ*(E.D.ρ⁻¹*p.1.2.val)
      rw [← mul_assoc E.D.ρ,he,one_mul]
      ring

theorem placement_interior {b : ℝ} (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (p : Box b) : placement b p∈V C := by
  change placement b p∈C.L.tube upperIndex '' tubeInterior
  refine ⟨(normal (E:=E) hr hρ p,BlueParallelBand.longitude (time hb p)),?_,?_⟩
  · change ‖(normal (E:=E) hr hρ p).val‖<1
    exact normal_inner hr hρ p
  · exact (placement_value C hb hr hρ p).symm

theorem placement_axis {b : ℝ} (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (p : Box b) (w : Circle)
    (h : placement b p=C.L.tube upperIndex (zeroDisk,w)) : p.1.1.val=0 ∧ p.1.2.val=0 := by
  rw [placement_value C hb hr hρ p] at h
  have he := congrArg (fun t : Torus => t.1.val) (C.L.injective_tube upperIndex h)
  change E.D.ρ⁻¹ • (⟨p.1.1.val,p.1.2.val⟩ : ℂ)=0 at he
  have hz := (smul_eq_zero.mp he).resolve_left (inv_ne_zero hρ.ne')
  exact ⟨congrArg Complex.re hz,congrArg Complex.im hz⟩

def ambient {b : ℝ} (M : Model b) : Sphere3 ≃ₜ Sphere3 :=
  RelativeChartMotion.ambient (chart b) M.H M.fixed

theorem ambient_off {b : ℝ} (M : Model b) (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (x : Sphere3) (hx : x∉V C) : ambient M x=x := by
  apply RelativeChartMotion.ambient_fixed
  rintro ⟨p,_,rfl⟩
  exact hx (placement_interior C hb hr hρ p)

theorem ambient_core {b : ℝ} (M : Model b) (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (w : Circle) :
    ambient M (C.L.tube upperIndex (zeroDisk,w))=C.L.tube upperIndex (zeroDisk,w) := by
  by_cases h : C.L.tube upperIndex (zeroDisk,w)∈RelativeChartMotion.interiorImage (chart b)
  · obtain ⟨p,hp,he⟩ := h
    change placement b p=C.L.tube upperIndex (zeroDisk,w) at he
    rw [← he,show ambient M (placement b p)=placement b (M.H p) from RelativeChartMotion.ambient_on _ _ _ p]
    obtain ⟨hu,hv⟩ := placement_axis C hb hr hρ p w he
    rw [M.axis p hu hv]
  · exact RelativeChartMotion.ambient_fixed _ _ _ _ h

theorem ambient_retained {b : ℝ} (M : Model b) (hb : b≤1) (hr : 2*b<E.D.ρ) (hρ : 0<E.D.ρ) (j : Ind) (hj : j≠upperIndex) (t : Torus) :
    ambient M (C.L.tube j t)=C.L.tube j t := by
  apply ambient_off C M hb hr hρ
  rintro ⟨p,_,he⟩
  exact hj (C.L.component_of_eq he.symm)

/-- The box has a smaller centered region on which its ambient motion
is exactly the prescribed circular chart. -/
theorem small_exact (b : ℝ) (M : Model b) : ∃ d : ℝ,0<d ∧ d≤M.d ∧ d≤1/2 ∧
    ∀ p : Point,cube d p → blueChart.symm (circular p.1.1 p.1.2 p.2)=physical (germ p).1.1 (germ p).1.2 (germ p).2 := by
  obtain ⟨d₁,hd₁,h₁⟩ := small_box first first_continuous (first_axis 0) 1 (by norm_num)
  let X : Point → Point := fun p => ((unwarpX (roundU ((p.1.2,p.2),p.1.1)) p.2 (roundV ((roundU ((p.1.2,p.2),p.1.1),p.2),p.1.2)),0),0)
  have hX : Continuous X := by
    have hc : Continuous (fun p : Point => unwarpX p.1.1 p.2 p.1.2) := by
      unfold unwarpX shift clip warp tent CollarStraightening.center hat
      fun_prop
    exact ((hc.comp (second_continuous.comp first_continuous)).prodMk continuous_const).prodMk continuous_const
  have hx0 : X ((0,0),0)=((0,0),0) := by
    unfold X
    rw [roundU_axis,roundV_axis]
    norm_num [unwarpX,shift,clip,CollarStraightening.center,hat,warp,tent] <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  obtain ⟨d₂,hd₂,h₂⟩ := small_box X hX hx0 1 (by norm_num)
  let d := min M.d (min (1/2) (min d₁ d₂))
  refine ⟨d,lt_min M.pos (lt_min (by norm_num) (lt_min hd₁ hd₂)),min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro p hp
  have hsmall := cube_mono ((min_le_right _ _).trans (min_le_left _ _)) hp
  have hu := h₁ p (cube_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp)
  have hx := h₂ p (cube_mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hp)
  exact exact_germ _ _ _ (hsmall.1.trans (by norm_num)) (hsmall.2.1.trans (by norm_num)) hsmall.2.2 hu.1 hx.1

theorem ambient_exact {b : ℝ} (M : Model b) : ∃ d : ℝ,0<d ∧ d<b ∧
    ∀ p : Point,cube d p → ambient M (blueSphere (physical p.1.1 p.1.2 p.2))=sphereEmbed (circular p.1.1 p.1.2 p.2) := by
  obtain ⟨d,hd,hM,_,he⟩ := small_exact b M
  have hb : d<b := hM.trans_lt M.small
  refine ⟨d,hd,hb,?_⟩
  intro p hp
  let k : Box b := ((⟨p.1.1,abs_le.mp (hp.1.trans hb.le)⟩,⟨p.1.2,abs_le.mp (hp.2.1.trans hb.le)⟩),⟨p.2,abs_le.mp (hp.2.2.trans hb.le)⟩)
  have hk : coords k=p := rfl
  have hmap := M.exact_on k (cube_mono hM (show cube d (coords k) from hp))
  change ambient M (placement b k)=_
  rw [show ambient M (placement b k)=placement b (M.H k) from RelativeChartMotion.ambient_on _ _ _ k]
  unfold placement
  rw [hmap,hk]
  change blueSphere (physical (germ p).1.1 (germ p).1.2 (germ p).2)=_
  rw [← he p hp]
  exact congrArg sphereEmbed (blueChart.apply_symm_apply _)

#print axioms placement_open
#print axioms placement_value
#print axioms placement_interior
#print axioms placement_axis
#print axioms ambient_off
#print axioms ambient_core
#print axioms ambient_retained
#print axioms ambient_exact
end KnotGeometry.BlueUpperBoxPlacement
