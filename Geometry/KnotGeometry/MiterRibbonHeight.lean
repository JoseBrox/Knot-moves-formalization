import KnotGeometry.PlanarMiterRibbon
import KnotGeometry.VerticalHeightShear
import KnotGeometry.CoreTubeFilling

/-! The mitered disk has a planar ribbon coordinate and an independent
vertical coordinate. In the simple-projection case its center height
extends continuously over the whole plane. Shrinking a tube preserves
this height exactly. -/
noncomputable section
namespace KnotGeometry.MiterRibbonHeight
open Set PolygonCycle PolygonRealization MiterTube PlanarMiterRibbon FramingCoordinates CoreTubeFilling
set_option maxHeartbeats 1500000

abbrev Space := R2 × ℝ
variable {P : Polygon} (D : Frames P)

def center (w : Circle) : ℝ := (polygonMap P ((domainHomeo P.n).symm w)).2.2

theorem center_continuous : Continuous (center (P := P)) :=
  ((continuous_polygonMap P).comp (domainHomeo P.n).symm.continuous).snd.snd

theorem ribbon_joint : Continuous (fun q : ℝ × Model => ribbon D q.1 q.2) := by
  let w : ℝ × Model → Domain P.n := fun q => (domainHomeo P.n).symm q.2.2
  have hw : Continuous w := (domainHomeo P.n).symm.continuous.comp continuous_snd.snd
  have hc : Continuous (polygonMap P ∘ w) := (continuous_polygonMap P).comp hw
  have hn : Continuous (field D ∘ w) := (field_continuous D).comp hw
  have hu : Continuous (fun q : ℝ × Model => q.1*q.2.1.val) :=
    continuous_fst.mul (continuous_subtype_val.comp continuous_snd.fst)
  change Continuous (fun q : ℝ × Model =>
    ((polygonMap P (w q)).1+q.1*q.2.1.val*(field D (w q)).1,
     (polygonMap P (w q)).2.1+q.1*q.2.1.val*(field D (w q)).2))
  exact (hc.fst.add (hu.mul hn.fst)).prodMk (hc.snd.fst.add (hu.mul hn.snd))

theorem ribbon_zero (q : Model) : ribbon D 0 q=projection (polygonMap P ((domainHomeo P.n).symm q.2)) := by
  unfold ribbon tube; rw [spatial_zero]

def origin : U := ⟨0,by norm_num⟩

theorem ribbon_core (ρ : ℝ) (w : Circle) : ribbon D ρ (origin,w)=projection (polygonMap P ((domainHomeo P.n).symm w)) := by
  have h : realDisk origin=zeroDisk := by apply Subtype.ext; simp [realDisk,origin,zeroDisk,diskOf]
  unfold ribbon; rw [h,tube_core]

/-- Exact change of physical ribbon width, with no change of longitude. -/
def scaled (a b : ℝ) (hb : 0<b) (ha : 0≤a) (hab : a≤b) (u : U) : U := ⟨a/b*u.val,by
  have h : 0≤a/b ∧ a/b≤1 := ⟨div_nonneg ha hb.le,(div_le_one hb).mpr hab⟩
  change -1≤a/b*u.val ∧ a/b*u.val≤1
  rw [← abs_le,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_mul h.2 (abs_le.mpr u.property) (abs_nonneg _) zero_le_one).trans (by norm_num)⟩

theorem scaled_ribbon (a b : ℝ) (hb : 0<b) (ha : 0≤a) (hab : a≤b) (u : U) (w : Circle) :
    ribbon D a (u,w)=ribbon D b (scaled a b hb ha hab u,w) := by
  have he : b*(scaled a b hb ha hab u).val=a*u.val := by
    change b*(a/b*u.val)=a*u.val
    field_simp [hb.ne']
  unfold ribbon tube spatial
  change ((polygonMap P ((domainHomeo P.n).symm w)).1+a*u.val*(field D ((domainHomeo P.n).symm w)).1,
    (polygonMap P ((domainHomeo P.n).symm w)).2.1+a*u.val*(field D ((domainHomeo P.n).symm w)).2)=_
  rw [← he]; rfl

/-- The tube formula is valid for every disk coordinate, not just its
meridian or the center graph. -/
theorem height_extension (b : ℝ) (hi : Function.Injective (ribbon D b)) :
    ∃ h : R2 → ℝ,Continuous h ∧ ∀ q : Model,h (ribbon D b q)=center (P := P) q.2 :=
  VerticalHeightShear.extend_difference (ribbon D b) (ribbon_continuous D b)
    (fun q : Model => center (P := P) q.2) (center_continuous.comp continuous_snd)
    (fun x y he => congrArg (fun q : Model => center (P := P) q.2) (hi he))

theorem height_small (b : ℝ) (h : R2 → ℝ) (hh : ∀ q : Model,h (ribbon D b q)=center (P := P) q.2)
    (hb : 0<b) (a : ℝ) (ha : 0≤a) (hab : a≤b) (q : Model) : h (ribbon D a q)=center (P := P) q.2 := by
  rw [show ribbon D a q=ribbon D b (scaled a b hb ha hab q.1,q.2) from scaled_ribbon D a b hb ha hab q.1 q.2,hh]

theorem tube_graph (b : ℝ) (h : R2 → ℝ) (hh : ∀ q : Model,h (ribbon D b q)=center (P := P) q.2)
    (hb : 0<b) (a : ℝ) (ha : 0≤a) (hab : a≤b) (z : Disk) (w : Circle) :
    tube D a (z,w)=let p := ribbon D a (realPart z,w); (p.1,p.2,h p+a*z.val.im) := by
  apply Prod.ext
  · exact congrArg (fun p : R2 => p.1) (tube_projection D a z w)
  · apply Prod.ext
    · exact congrArg (fun p : R2 => p.2) (tube_projection D a z w)
    · change (tube D a (z,w)).2.2=h (ribbon D a (realPart z,w))+a*z.val.im
      rw [tube_height, height_small D b h hh hb a ha hab (realPart z,w)]
      rfl

/-- Concentric restriction scales the raw miter radius exactly. -/
theorem scale_tube (ρ r : ℝ) (hr : 0<r) (hr' : r<1) (t : Torus) :
    tube D ρ (coreMap r hr hr' t)=tube D (ρ*r) t := by
  have hre : (coreMap r hr hr' t).1.val.re=r*t.1.val.re := by
    change (r • t.1.val).re=_
    simp [Complex.real_smul]
  have him : (coreMap r hr hr' t).1.val.im=r*t.1.val.im := by
    change (r • t.1.val).im=_
    simp [Complex.real_smul]
  unfold tube spatial
  change (_,_,_) = (_,_,_)
  rw [hre,him,show (coreMap r hr hr' t).2=t.2 from rfl]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

#print axioms ribbon_joint
#print axioms scaled_ribbon
#print axioms height_extension
#print axioms tube_graph
#print axioms scale_tube
end KnotGeometry.MiterRibbonHeight
