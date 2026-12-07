import KnotGeometry.MeridianDiskCompression
import KnotGeometry.MiterTube

/-! A height-preserving compression of the compact disk cylinder,
fixed on its boundary and vertical axis. -/
noncomputable section
namespace KnotGeometry.MeridianCompressionCylinder
open Set FramedTubes FramingCoordinates StereographicExterior PolygonCycle
open MeridianDiskCompression DiskPointTransport
open scoped Topology
set_option maxHeartbeats 3000000

abbrev K := Disk × Time

def mid : Time := ⟨1/2,by norm_num⟩
def weight (t : Time) : ℝ := 1-|2*t.val-1|
def amount (a : ℝ) (t : Time) : ℝ := 1-(1-a)*weight t

theorem weight_bounds (t : Time) : 0≤weight t ∧ weight t≤1 := by
  have h : |2*t.val-1|≤1 := abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  unfold weight
  constructor <;> linarith [abs_nonneg (2*t.val-1)]

theorem amount_bounds (a : ℝ) (ha : 0<a) (ha' : a≤1) (t : Time) : 0<amount a t ∧ amount a t≤1 := by
  obtain ⟨h,h'⟩ := weight_bounds t
  unfold amount
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ha')]
  · linarith [mul_nonneg (sub_nonneg.mpr ha') h]

def cylMap (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (p : K) : K :=
  (diskMap (amount a p.2) b (amount_bounds a ha ha' p.2).1 (amount_bounds a ha ha' p.2).2 hb hb' p.1,p.2)

theorem cylMap_continuous (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) : Continuous (cylMap a b ha ha' hb hb') := by
  apply Continuous.prodMk _ continuous_snd
  apply Continuous.subtype_mk
  change Continuous (fun p : K => factor (amount a p.2) b ‖p.1.val‖ • p.1.val)
  unfold factor amount weight
  exact ((by fun_prop : Continuous (fun p : K =>
    (1-(1-a)*(1-|2*p.2.val-1|))*b+(1-(1-(1-a)*(1-|2*p.2.val-1|))*b)/(1-b)*max 0 (‖p.1.val‖-b))).div
      (by fun_prop) (fun _ => ne_of_gt (hb.trans_le (le_max_left _ _)))).smul (continuous_subtype_val.comp continuous_fst)

def cylHomeo (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) : K ≃ₜ K :=
  (Equiv.ofBijective (cylMap a b ha ha' hb hb') ⟨by
    rintro ⟨x,t⟩ ⟨y,s⟩ h
    have he : t=s := congrArg Prod.snd h
    subst s
    exact Prod.ext (diskMap_injective (amount a t) b (amount_bounds a ha ha' t).1 (amount_bounds a ha ha' t).2 hb hb' (congrArg Prod.fst h)) rfl,
    by rintro ⟨y,t⟩; obtain ⟨x,hx⟩ := diskMap_surjective (amount a t) b (amount_bounds a ha ha' t).1 (amount_bounds a ha ha' t).2 hb hb' y
       exact ⟨(x,t),Prod.ext hx rfl⟩⟩).toHomeomorphOfContinuousClosed
      (cylMap_continuous a b ha ha' hb hb') (cylMap_continuous a b ha ha' hb hb').isClosedMap

def inside : Set K := {p | ‖p.1.val‖<1 ∧ 0<p.2.val ∧ p.2.val<1}

theorem cyl_boundary (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (p : K) (hp : p∉inside) :
    cylHomeo a b ha ha' hb hb' p=p := by
  change cylMap a b ha ha' hb hb' p=p
  refine Prod.ext ?_ rfl
  change diskMap (amount a p.2) b (amount_bounds a ha ha' p.2).1 (amount_bounds a ha ha' p.2).2 hb hb' p.1=p.1
  by_cases hn : ‖p.1.val‖=1
  · exact diskMap_boundary _ _ _ _ _ _ _ hn
  · have hn' := lt_of_le_of_ne (diskNorm p.1) hn
    have ht : p.2.val=0 ∨ p.2.val=1 := by
      by_contra h
      push_neg at h
      exact hp ⟨hn',lt_of_le_of_ne p.2.property.1 h.1.symm,lt_of_le_of_ne p.2.property.2 h.2⟩
    have he : amount a p.2=1 := by rcases ht with h|h <;> norm_num [amount,weight,h]
    apply Subtype.ext
    change factor (amount a p.2) b ‖p.1.val‖ • p.1.val=p.1.val
    rw [he]
    exact congrArg Subtype.val (diskMap_one b hb hb' p.1)

theorem cyl_axis (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (t : Time) :
    cylHomeo a b ha ha' hb hb' (zeroDisk,t)=(zeroDisk,t) := by
  change cylMap a b ha ha' hb hb' (zeroDisk,t)=(zeroDisk,t)
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (diskMap (amount a t) b (amount_bounds a ha ha' t).1 (amount_bounds a ha ha' t).2 hb hb' zeroDisk).val=zeroDisk.val
  rw [diskMap_small _ _ _ _ _ _ _ (by simpa [zeroDisk,diskOf] using hb.le)]
  simp [zeroDisk,diskOf]

theorem cyl_middle (a b : ℝ) (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b<1) (z : Disk) (hz : ‖z.val‖≤b) :
    (cylHomeo a b ha ha' hb hb' (z,mid)).1.val=a • z.val := by
  change (diskMap (amount a mid) b (amount_bounds a ha ha' mid).1 (amount_bounds a ha ha' mid).2 hb hb' z).val=_
  rw [diskMap_small _ _ _ _ _ _ _ hz]
  have he : amount a mid=a := by norm_num [amount,weight,mid]
  rw [he]


#print axioms cylHomeo
#print axioms cyl_boundary
#print axioms cyl_axis
#print axioms cyl_middle
end KnotGeometry.MeridianCompressionCylinder
