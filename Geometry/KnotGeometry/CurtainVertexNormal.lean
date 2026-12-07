import KnotGeometry.ActualMixedGrid
import KnotGeometry.AnnularCellShrink
import KnotGeometry.RectilinearFrames

/-! Exact transverse normal coordinates at a mixed polygon vertex.
The two horizontal source edges may have different lengths and
vertical slopes. The normal coordinate still has its strict signed
horizontal order and the exact vertical order on the center fibre. -/
noncomputable section
namespace KnotGeometry.CurtainVertexNormal
open Set PolygonCycle PolygonRealization BoundaryDegree FramingCoordinates
open MixedCurtain CurtainCells MiterTube RectilinearFrames
open AnnularCellShrink SquarePhaseDegree
open scoped Topology
set_option maxHeartbeats 1500000

variable (P Q : Polygon) (i : Edge P.n) (j : Edge Q.n)

def eps : ℤ := if (P.at i).positive then 1 else -1
def lx : ℤ := (raw P (prev i)).L
def rx : ℤ := (raw P i).L
def nx : ℤ := -(raw Q j).dy
def ny : ℤ := (raw Q j).dx

/-- Integer certificate for the exact physical transverse frame. -/
def Certified : Prop :=
  (P.at i).x=(Q.at j).x ∧ (P.at i).y=(Q.at j).y ∧
  (P.at i).z = -1 ∧ (Q.at j).z=1 ∧
  (raw Q j).a=0 ∧ nx Q j^2+ny Q j^2=1 ∧
  0<lx P i ∧ 0<rx P i ∧
  (P.at i).x-(P.at (prev i)).x=eps P i*lx P i*nx Q j ∧
  (P.at i).y-(P.at (prev i)).y=eps P i*lx P i*ny Q j ∧
  (P.at (next i)).x-(P.at i).x=eps P i*rx P i*nx Q j ∧
  (P.at (next i)).y-(P.at i).y=eps P i*rx P i*ny Q j

instance : Decidable (Certified P Q i j) := by unfold Certified; infer_instance

def lifted (s t : Interval) : R3 :=
  let x := polygonMap P (parameter P.n i.val s)
  (x.1,x.2.1,x.2.2+4*t.val)

theorem lifted_continuous : Continuous (fun p : Interval × Interval => lifted P i p.1 p.2) := by
  let x := polygonMap P ∘ parameter P.n i.val
  have hx : Continuous x := (continuous_polygonMap P).comp (parameter_continuous P.n i.val)
  exact (hx.fst.comp continuous_fst).prodMk ((hx.snd.fst.comp continuous_fst).prodMk
    ((hx.snd.snd.comp continuous_fst).add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))

def normal (s t : Interval) : ℂ :=
  let x := lifted P i s t
  ⟨(x.1-(Q.at j).x)*nx Q j+(x.2.1-(Q.at j).y)*ny Q j,
    x.2.2-(Q.at j).z⟩

theorem normal_continuous : Continuous (fun p : Interval × Interval => normal P Q i j p.1 p.2) := by
  let X := fun p : Interval × Interval => lifted P i p.1 p.2
  have hX : Continuous X := lifted_continuous P i
  exact Complex.equivRealProdCLM.symm.continuous.comp ((((hX.fst.sub continuous_const).mul continuous_const).add
    ((hX.snd.fst.sub continuous_const).mul continuous_const)).prodMk (hX.snd.snd.sub continuous_const))

def slope (s : Interval) : ℝ := if s.val≤1/2 then lx P i else rx P i

def horizontalOffset (s : Interval) : ℝ := (eps P i:ℝ)*slope P i s*(s.val-1/2)

variable (hc : Certified P Q i j)

include hc in
theorem horizontal_coords (s t : Interval) :
    (lifted P i s t).1=(Q.at j).x+horizontalOffset P i s*nx Q j ∧
    (lifted P i s t).2.1=(Q.at j).y+horizontalOffset P i s*ny Q j := by
  rcases hc with ⟨hx,hy,hz,hz',ha,hn,hl,hr,hxl,hyl,hxr,hyr⟩
  have hx' : ((P.at i).x:ℝ)=(Q.at j).x := by exact_mod_cast hx
  have hy' : ((P.at i).y:ℝ)=(Q.at j).y := by exact_mod_cast hy
  have hxl' : ((P.at i).x:ℝ)-(P.at (prev i)).x=(eps P i:ℝ)*lx P i*nx Q j := by exact_mod_cast hxl
  have hyl' : ((P.at i).y:ℝ)-(P.at (prev i)).y=(eps P i:ℝ)*lx P i*ny Q j := by exact_mod_cast hyl
  have hxr' : ((P.at (next i)).x:ℝ)-(P.at i).x=(eps P i:ℝ)*rx P i*nx Q j := by exact_mod_cast hxr
  have hyr' : ((P.at (next i)).y:ℝ)-(P.at i).y=(eps P i:ℝ)*rx P i*ny Q j := by exact_mod_cast hyr
  unfold lifted horizontalOffset slope
  by_cases hs : s.val≤1/2
  · rw [parameter_first P.n i s hs,if_pos hs]
    change (segment (P.at (prev i)) (P.at (next (prev i))) (firstTime s hs)).1=_ ∧
      (segment (P.at (prev i)) (P.at (next (prev i))) (firstTime s hs)).2.1=_
    rw [next_prev]
    change lerp (P.at (prev i)).x (P.at i).x (s.val+1/2)=_ ∧ lerp (P.at (prev i)).y (P.at i).y (s.val+1/2)=_
    unfold lerp
    constructor <;> nlinarith only [hx',hy',hxl',hyl',congrArg (fun x : ℝ => x*(s.val-1/2)) hxl',congrArg (fun x : ℝ => x*(s.val-1/2)) hyl']
  · rw [parameter_second P.n i s (le_of_not_ge hs),if_neg hs]
    change lerp (P.at i).x (P.at (next i)).x (s.val-1/2)=_ ∧ lerp (P.at i).y (P.at (next i)).y (s.val-1/2)=_
    unfold lerp
    constructor <;> nlinarith only [hx',hy',hxr',hyr',congrArg (fun x : ℝ => x*(s.val-1/2)) hxr',congrArg (fun x : ℝ => x*(s.val-1/2)) hyr']

include hc in
theorem normal_real (s t : Interval) : (normal P Q i j s t).re=horizontalOffset P i s := by
  obtain ⟨hx,hy⟩ := horizontal_coords P Q i j hc s t
  have hn : (nx Q j:ℝ)^2+(ny Q j:ℝ)^2=1 := by exact_mod_cast hc.2.2.2.2.2.1
  unfold normal
  dsimp only
  rw [hx,hy]
  calc
    _ = horizontalOffset P i s*((nx Q j:ℝ)^2+(ny Q j:ℝ)^2) := by ring
    _ = _ := by rw [hn,mul_one]

include hc in
theorem slope_pos (s : Interval) : 0<slope P i s := by
  unfold slope
  split
  · exact_mod_cast hc.2.2.2.2.2.2.1
  · exact_mod_cast hc.2.2.2.2.2.2.2.1

include hc in
theorem center_imag (t : Interval) : (normal P Q i j mid t).im=4*(t.val-1/2) := by
  have hv := (parameter_vertex P.n i i mid).mpr ⟨rfl,rfl⟩
  unfold normal lifted
  rw [hv]
  have he : polygonMap P (vertex i)=point (P.at i) := by change PolygonRealization.segment (P.at i) (P.at (next i)) zeroTime=_; exact segment_zero _ _
  rw [he]
  change ((P.at i).z:ℝ)+4*t.val-(Q.at j).z=_
  rw [hc.2.2.1,hc.2.2.2.1]
  push_cast
  ring

include hc in
theorem normal_center : normal P Q i j mid mid=0 := by
  apply Complex.ext
  · rw [normal_real P Q i j hc]
    norm_num [horizontalOffset,mid]
  · rw [center_imag P Q i j hc]
    norm_num [mid]

include hc in
theorem normal_ne (s t : Interval) (h : s≠mid ∨ t≠mid) : normal P Q i j s t≠0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [normal_real P Q i j hc] at hr
  change horizontalOffset P i s=0 at hr
  have hs : s.val=1/2 := by
    have hε : (eps P i:ℝ)≠0 := by unfold eps; split <;> norm_num
    unfold horizontalOffset at hr
    have hh := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero hε (slope_pos P Q i j hc s).ne')
    linarith
  have heq : s=mid := Subtype.ext hs
  rw [heq,center_imag P Q i j hc] at hi
  have ht : t=mid := Subtype.ext (by change t.val=1/2; change 4*(t.val-1/2)=0 at hi; linarith)
  exact h.elim (fun h => h heq) (fun h => h ht)

include hc in
/-- The actual lifted point is in the constant target vertex meridian
plane, with its exact original frame. -/
theorem tube_value (good : check Q=true) (ρ : ℝ) (hρ : 0<ρ) (s t : Interval)
    (hsmall : ‖ρ⁻¹ • normal P Q i j s t‖≤1) :
    tube (frames Q good) ρ (diskOf (ρ⁻¹ • normal P Q i j s t) hsmall,domainHomeo Q.n (vertex j))=lifted P i s t := by
  have hn : (field (frames Q good) (vertex j))=((nx Q j:ℝ),(ny Q j:ℝ)) := by
    change normalSample (frames Q good) (j,zeroTime)=_
    unfold normalSample lerp normalStart
    simp only [zeroTime,sub_zero,one_mul,zero_mul,add_zero]
    change (((raw Q j).a:ℝ)*(raw Q j).dx-(raw Q j).dy,((raw Q j).a:ℝ)*(raw Q j).dy+(raw Q j).dx)=_
    rw [hc.2.2.2.2.1]
    simp [nx,ny]
  have hsc : ρ*ρ⁻¹=1 := mul_inv_cancel₀ hρ.ne'
  unfold tube
  rw [Homeomorph.symm_apply_apply]
  unfold spatial
  rw [hn]
  have he : polygonMap Q (vertex j)=point (Q.at j) := by change PolygonRealization.segment (Q.at j) (Q.at (next j)) zeroTime=_; exact segment_zero _ _
  rw [he]
  change (((Q.at j).x:ℝ)+ρ*(ρ⁻¹ • normal P Q i j s t).re*nx Q j,
    ((Q.at j).y:ℝ)+ρ*(ρ⁻¹ • normal P Q i j s t).re*ny Q j,
    ((Q.at j).z:ℝ)+ρ*(ρ⁻¹ • normal P Q i j s t).im)=_
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_assoc,hsc,one_mul,normal_real P Q i j hc]
  obtain ⟨hx,hy⟩ := horizontal_coords P Q i j hc s t
  apply Prod.ext hx.symm
  apply Prod.ext hy.symm
  change (Q.at j).z+((lifted P i s t).2.2-(Q.at j).z)=(lifted P i s t).2.2
  ring

#print axioms horizontal_coords
#print axioms normal_real
#print axioms center_imag
#print axioms normal_ne
#print axioms tube_value
end KnotGeometry.CurtainVertexNormal
