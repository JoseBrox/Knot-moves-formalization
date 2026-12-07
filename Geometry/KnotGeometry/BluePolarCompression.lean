import KnotGeometry.BlueNestedPair
import KnotGeometry.BluePolarTube
import KnotGeometry.PolarProfileOrder

/-! Choose the protected compression with specified polar coordinates.
The entire restricted actual blue tube is mapped to circular normal
sections around the upper puncture, with no change of its angular
parameter. The two retained tubes and the restricted upper tube are
unchanged. This is the data needed for an actual peripheral comparison
inside the upper torus. -/
noncomputable section
namespace KnotGeometry.BluePolarCompression
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open BlueSlideExterior BlueRadialAdmissible BlueDiskNeighborhood BlueNestedPair
open BlueProtectedCompression BlueCompressionClearance
open BlueRoundCoordinates (blueDiskPoint blue_diskPoint_norm)
open MeridianCompressionCylinder MeridianCompressionAmbient ProtectedCompressionAmbient
open PolarCompression CoreTubeFilling ExteriorTubePullback FramedTubeRestrictionAt
open scoped Topology
set_option maxHeartbeats 2500000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

abbrev p := blueDiskPoint 0
abbrev α : ℝ := 1/32
abbrev β : ℝ := 31/32

def recenter : ℂ ≃ₜ ℂ := (PlateauPointTransport.move α β (by norm_num) p
  (by rw [blue_diskPoint_norm]; norm_num)).symm

theorem recenter_inner (z : ℂ) (hz : ‖z‖≤α) : recenter.symm z=z+p :=
  PlateauPointTransport.move_small α β (by norm_num) p (by rw [blue_diskPoint_norm]; norm_num) z hz

theorem recenter_outer (z : ℂ) (hz : β≤‖z‖) : recenter.symm z=z :=
  PlateauPointTransport.move_off α β (by norm_num) p (by rw [blue_diskPoint_norm]; norm_num) z hz

theorem recenter_zero : recenter.symm 0=p := by rw [recenter_inner 0 (by norm_num),zero_add]

theorem recenter_supported : DiskPointTransport.Supported DiskPointTransport.unitOpen recenter := by
  intro z hz
  have hn : 1≤‖z‖ := by simpa [DiskPointTransport.unitOpen,Metric.mem_ball,dist_zero_right,not_lt] using hz
  exact PlateauPointTransport.inverse_off _ _ _ _ _ _ ((by norm_num : β≤1).trans hn)

variable {E : Admissible} {R : Restriction E} (C : ClearSystem E R)

/-- The polar profile describes the full actual tube (both disk
coordinates, not just its meridian core). -/
structure PolarNested where
  N : Nested C
  radius : Disk → ℝ
  height : Disk → ℝ
  radius_pos : ∀ z,0<radius z
  height_zero : height zeroDisk=0
  exact_blue : ∀ z w,N.L.tube blueIndex (z,w)=sphereEmbed (radius z • w.val+p,height z)

/-- A common restriction and supported compression, with arbitrary
specified smallness and a fixed open neighborhood of the retained
core and tubes. Independent of a choice of outer peripheral marking. -/
structure PolarMotion (ε : ℝ) where
  H : Sphere3 ≃ₜ Sphere3
  U : Set Sphere3
  U_open : IsOpen U
  upper_core : ∀ w : Circle,C.L.tube upperIndex (zeroDisk,w)∈U
  lower_tube : ∀ t : Torus,C.L.tube lowerIndex t∈U
  red_tube : ∀ t : Torus,C.L.tube redIndex t∈U
  fixed : ∀ x∈U,H x=x
  s : ℝ
  s_pos : 0<s
  s_lt : s<1
  radius : Disk → ℝ
  height : Disk → ℝ
  radius_pos : ∀ z,0<radius z
  height_zero : height zeroDisk=0
  radius_small : ∀ z,radius z<ε
  height_small : ∀ z,|height z|<ε
  exact_blue : ∀ z w,H (C.L.tube blueIndex (coreMap s s_pos s_lt (z,w)))=sphereEmbed (radius z • w.val+p,height z)
  blue_interior : ∀ t : Torus,H (C.L.tube blueIndex (coreMap s s_pos s_lt t))∈V C

/-- Retain the scalar data of the actual compression, including its
strict radial order near the original unit circle. -/
structure ProfileData (radius height : Disk → ℝ) where
  k : ℝ
  k_pos : 0<k
  k_lt : k<1
  f : ℝ × ℝ → ℝ
  continuous_f : Continuous f
  η : ℝ
  η_pos : 0<η
  strict_f : ∀ h : ℝ,|h|≤η → StrictMonoOn (fun x => f (1+x,h)) (Icc (-η) η)
  radius_eq : ∀ z,radius z=f (BluePolarTube.rad k z,BluePolarTube.ht k z)
  height_eq : ∀ z,height z=BluePolarTube.ht k z

theorem polar_motion_profile_exists (ε : ℝ) (hε : 0<ε) :
    ∃ M : PolarMotion C ε, Nonempty (ProfileData M.radius M.height) := by
  obtain ⟨e,he,hfit⟩ := chart_fits recenter recenter_supported (open_support C) (disk_support C)
  have hp := puncture_interior C
  obtain ⟨d₀,hd₀,hball⟩ := Metric.isOpen_iff.mp ((V_open C).preimage sphereEmbed_continuous) (p,0) hp
  let d := min d₀ ε
  have hd : 0<d := lt_min hd₀ hε
  let a := min (min (d/4) (α/4)) (1/2)
  let c := min (baseRadius e/2) (min (d/(4*(1+e))) (α/(4*(1+e))))
  have ha : 0<a := lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
  have ha' : a≤1 := (min_le_right _ _).trans (by norm_num)
  have hc : 0<c := lt_min (by have := base_pos e he; positivity) (lt_min (by positivity) (by positivity))
  have hc' : c<baseRadius e := (min_le_left _ _).trans_lt (by linarith [base_pos e he])
  let H := ProtectedCompressionAmbient.H recenter e he a c ha ha' hc hc'
  let f : ℝ × ℝ → ℝ := fun q => profile a c ha ha' hc e he hc' q.1 q.2
  have hf : Continuous f := profile_continuous _ _ _ _ _ _ _ _
  have hfa : f (1,0)≤a+(1+e)*c := profile_center_bound _ _ _ _ _ _ _ _
  have hca : (1+e)*c≤α/4 := by
    have hh := (le_div_iff₀ (show 0<4*(1+e) by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _) : c≤α/(4*(1+e)))
    linarith
  have hcd : (1+e)*c≤d/4 := by
    have hh := (le_div_iff₀ (show 0<4*(1+e) by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _) : c≤d/(4*(1+e)))
    linarith
  have haα : a≤α/4 := (min_le_left _ _).trans (min_le_right _ _)
  have had : a≤d/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hα : f (1,0)<α := hfa.trans_lt ((add_le_add haα hca).trans_lt (by norm_num))
  have hd' : f (1,0)<d := by linarith
  let W : Set (ℝ × ℝ) := {q | β<q.1 ∧ q.1<1+e ∧ -e<q.2 ∧ q.2<e ∧
      f q<α ∧ f q<d ∧ |q.2|<d}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter ((isOpen_lt hf continuous_const).inter
      ((isOpen_lt hf continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))))))
  have h0 : (1,0)∈W := by
    change β<1 ∧ (1:ℝ)<1+e ∧ -e<0 ∧ 0<e ∧ f (1,0)<α ∧ f (1,0)<d ∧ |(0:ℝ)|<d
    exact ⟨by norm_num,by linarith,by linarith,he,hα,hd',by simpa using hd⟩
  obtain ⟨δ,hδ,huniform⟩ := BluePolarTube.profile_uniform W hW h0
  let s := min (δ/2) (1/2)
  have hs : 0<s := lt_min (by positivity) (by norm_num)
  have hs' : s<1 := (min_le_right _ _).trans_lt (by norm_num)
  let k := E.D.R.s*s
  have hk : 0<k := mul_pos E.D.R.s_pos hs
  have hk' : k<δ := by
    have hh := mul_lt_mul_of_pos_right E.D.R.s_lt hs
    change E.D.R.s*s<δ
    exact (by simpa using hh : E.D.R.s*s<s).trans ((min_le_left _ _).trans_lt (by linarith))
  let rr : Disk → ℝ := fun z => f (BluePolarTube.rad k z,BluePolarTube.ht k z)
  let hh : Disk → ℝ := BluePolarTube.ht k
  have hWz (z : Disk) : (BluePolarTube.rad k z,BluePolarTube.ht k z)∈W := huniform k hk.le hk' z
  have hpos (z : Disk) : 0<rr z := by
    obtain ⟨hr,hr',hl,hu,_,_,_⟩ := hWz z
    exact profile_pos _ _ _ _ _ _ _ _ _ _ ((by norm_num : 0<β).trans hr) hr'.le hl.le hu.le
  have hblue (z : Disk) (w : Circle) :
      H (C.L.tube blueIndex (coreMap s hs hs' (z,w)))=sphereEmbed (rr z • w.val+p,hh z) := by
    rw [BluePeripheralSource.blue_exact_product C,BluePolarTube.polar_value]
    obtain ⟨hr,hr',hl,hu,hsmall,_,_⟩ := hWz z
    exact H_polar _ _ _ _ _ _ _ _ recenter p α β recenter_outer recenter_inner _ _ ((by norm_num : 0<β).trans hr) hr'.le hr.le hl.le hu.le hsmall.le w
  have hblueV (t : Torus) : H (C.L.tube blueIndex (coreMap s hs hs' t))∈V C := by
    rcases t with ⟨z,w⟩
    rw [hblue]
    apply hball
    apply lt_of_lt_of_le _ (min_le_left d₀ ε)
    change dist (rr z • w.val+p,hh z) (p,0)<d
    obtain ⟨_,_,_,_,_,hr,ht⟩ := hWz z
    rw [Prod.dist_eq, max_lt_iff,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (hpos z).le,circleNorm,mul_one,Real.dist_eq,sub_zero]
    exact ⟨hr,ht⟩
  obtain ⟨hl,hr,hu⟩ := annulus_avoids C recenter e he c hc recenter_zero hfit
  let U := (annulus recenter e c)ᶜ
  have hU : IsOpen U := (annulus_closed recenter e c).isOpen_compl
  have hfixed (x : Sphere3) (hx : x∈U) : H x=x := H_fixed recenter e he a c ha ha' hc hc' x hx
  let M : PolarMotion C ε := ⟨H,U,hU,hu,hl,hr,hfixed,s,hs,hs',rr,hh,hpos,
    by simp [hh,BluePolarTube.ht,zeroDisk,diskOf],
    fun z => (hWz z).2.2.2.2.2.1.trans_le (min_le_right _ _),
    fun z => (hWz z).2.2.2.2.2.2.trans_le (min_le_right _ _),hblue,hblueV⟩
  have hk1 : k<1 := (mul_lt_of_lt_one_left hs E.D.R.s_lt).trans hs'
  let η := min (e/2) (1/2)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  refine ⟨M,⟨k,hk,hk1,f,hf,η,hη,?_,fun _ => rfl,fun _ => rfl⟩⟩
  intro h hh x hx y hy hxy
  have hηe : η≤e/2 := min_le_left _ _
  have hη1 : η≤1/2 := min_le_right _ _
  have hm := PolarProfileOrder.profile_strict a c ha ha' hc e he hc' h
    (by linarith [(abs_le.mp hh).1]) (by linarith [(abs_le.mp hh).2])
  exact hm (show 1+x∈Icc (0:ℝ) (1+e) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (show 1+y∈Icc (0:ℝ) (1+e) from ⟨by linarith [hy.1],by linarith [hy.2]⟩) (show 1+x<1+y by linarith)

theorem polar_motion_exists (ε : ℝ) (hε : 0<ε) : Nonempty (PolarMotion C ε) := by
  obtain ⟨M,_⟩ := polar_motion_profile_exists C ε hε
  exact ⟨M⟩

/-- The original nested statement is recovered with the original
preferred outer marking. -/
theorem polar_nested_exists : Nonempty (PolarNested C) := by
  obtain ⟨M⟩ := polar_motion_exists C 1 zero_lt_one
  let H := M.H
  let U := M.U
  let s := M.s
  have hs := M.s_pos
  have hs' := M.s_lt
  have hU := M.U_open
  have hu := M.upper_core
  have hl := M.lower_tube
  have hr := M.red_tube
  have hfixed := M.fixed
  have hblueV := M.blue_interior
  have hblue := M.exact_blue
  obtain ⟨r,hposr,hltr,hupper⟩ := restrict_core (C.L.tube BlueDiskNeighborhood.upperIndex) (C.L.continuous_tube _) U hU hu
  let A := restrictAt C.L BlueDiskNeighborhood.upperIndex r hposr hltr
  let B := restrictAt A blueIndex s hs hs'
  let L := B.push H
  have hup (t : Torus) : L.tube BlueDiskNeighborhood.upperIndex t=(Q C).tube () (coreMap r hposr hltr t) := by
    change H ((restrictAt A blueIndex s hs hs').tube BlueDiskNeighborhood.upperIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.upperIndex≠blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hposr hltr).tube BlueDiskNeighborhood.upperIndex t)=_
    rw [chosen,hfixed _ (hupper t)]
    rfl
  have hb (t : Torus) : L.tube blueIndex t=H (C.L.tube blueIndex (coreMap s hs hs' t)) := by
    change H ((restrictAt A blueIndex s hs hs').tube blueIndex t)=_
    rw [chosen]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hposr hltr).tube blueIndex (coreMap s hs hs' t))=_
    rw [other _ _ _ _ _ _ (by decide : blueIndex≠BlueDiskNeighborhood.upperIndex)]
  have hlow (t : Torus) : L.tube lowerIndex t=C.L.tube lowerIndex t := by
    change H ((restrictAt A blueIndex s hs hs').tube lowerIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : lowerIndex≠blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hposr hltr).tube lowerIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : lowerIndex≠BlueDiskNeighborhood.upperIndex),hfixed _ (hl t)]
  have hred (t : Torus) : L.tube BlueDiskNeighborhood.redIndex t=C.L.tube BlueDiskNeighborhood.redIndex t := by
    change H ((restrictAt A blueIndex s hs hs').tube BlueDiskNeighborhood.redIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.redIndex≠blueIndex)]
    change H ((restrictAt C.L BlueDiskNeighborhood.upperIndex r hposr hltr).tube BlueDiskNeighborhood.redIndex t)=_
    rw [other _ _ _ _ _ _ (by decide : BlueDiskNeighborhood.redIndex≠BlueDiskNeighborhood.upperIndex),hfixed _ (hr t)]
  let N : Nested C := ⟨L,r,hposr,hltr,hup,fun t => by rw [hb]; exact hblueV t,hlow,hred,
    C.filling.trans ((FramedTubeRestrictionAt.filling C.L BlueDiskNeighborhood.upperIndex r hposr hltr).symm.trans
      ((FramedTubeRestrictionAt.filling A blueIndex s hs hs').symm.trans (B.filledPush H)))⟩
  refine ⟨⟨N,M.radius,M.height,M.radius_pos,M.height_zero,?_⟩⟩
  intro z w
  change L.tube blueIndex (z,w)=_
  rw [hb,hblue]

#print axioms recenter_inner
#print axioms recenter_outer
#print axioms recenter_zero
#print axioms recenter_supported
#print axioms polar_motion_profile_exists
#print axioms polar_motion_exists
#print axioms polar_nested_exists
end KnotGeometry.BluePolarCompression
