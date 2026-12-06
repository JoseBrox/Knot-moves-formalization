import KnotGeometry.RedPunctureGrid
import KnotGeometry.BlackMeridianBoundary
import KnotGeometry.RectangleShrink

/-! Actual normal coordinates at all three punctures of the red disk.
The computation uses the exact flat source passages, not a derivative
of the piecewise-linear graph at a crease. Along the zero-real-normal
line the imaginary normal displacement is exactly the negative
certified height difference. -/
noncomputable section
namespace KnotGeometry.RedLocalNormal
open Set PolygonCycle PolygonRealization GraphDisks PanelDisks Figure2Realizations
open SourcePassages RedPunctureGrid MiterTube RectilinearFrames
open FramingCoordinates BoundaryDegree
open GraphMeridian (blackIndex)

def mark (i : Fin 3) : E panelC := ![edgeC0,edgeC1,edgeC2] i

def edge (i : Fin 3) : Edge P.n :=
  ![⟨58,by decide⟩,⟨33,by decide⟩,⟨67,by decide⟩] i

def data (i : Fin 3) : MiterEdge.Data := blackFrames.edge (edge i)

def tau (i : Fin 3) (s : ℝ) : ℝ :=
  ![paramC0 s,paramC1 s,paramC2 s] i

def axis (i : Fin 3) (s : ℝ) : R2 :=
  ![(40,108-4*s),(55-5*s,110),(220/3+10*s/3,110)] i

theorem tau_bounds (i : Fin 3) (s : ℝ) (hs : |s|≤1/10) :
    0<tau i s ∧ tau i s<1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  fin_cases i <;> norm_num [tau,paramC0,paramC1,paramC2] <;> constructor <;> linarith

theorem axis_zero (i : Fin 3) : axis i 0=puncture i := by
  fin_cases i <;> apply Prod.ext <;> norm_num [axis,puncture]

theorem flat_axis (i : Fin 3) (s : ℝ) (hs : |s|≤1/10) :
    flatten gridC ((data i).forward (tau i s,0,0)) =
      ((axis i s).1,(axis i s).2,s) := by
  have ht := tau_bounds i s hs
  let t : Time := ⟨tau i s,ht.1.le,ht.2.le⟩
  have hc := blackFrames.core_eq (edge i) t
  change (data i).forward (tau i s,0,0)=
    PolygonRealization.segment (P.at (edge i)) (P.at (next (edge i))) t at hc
  rw [hc]
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  fin_cases i
  · exact flatC0 s hl hu
  · exact flatC1 s hl hu
  · exact flatC2 s hl hu

theorem axis_forward (i : Fin 3) (s : ℝ) (hs : |s|≤1/10) :
    (data i).forward (tau i s,0,-s)=graphPoint (axis i s) := by
  let p := (data i).forward (tau i s,0,0)
  have he : flatten gridC p=((axis i s).1,(axis i s).2,s) := flat_axis i s hs
  have hxy : projection p=axis i s := by
    have h := congrArg projection he
    exact h
  have hz : p.2.2-heightR gridC.terms (projection p)=s := congrArg (fun q : R3 => q.2.2) he
  have hp : graphPoint (axis i s)=(p.1,p.2.1,p.2.2-s) := by
    rw [← hxy]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change heightR gridC.terms (projection p)=p.2.2-s
        linarith
  rw [hp]
  unfold p MiterEdge.Data.forward MiterEdge.Data.xi
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change (data i).z0+((data i).z1-(data i).z0)*tau i s+ -s =
        (data i).z0+((data i).z1-(data i).z0)*tau i s+0-s
      ring

theorem axis_inverse (i : Fin 3) (s : ℝ) (hs : |s|≤1/10) :
    (data i).inverse (graphPoint (axis i s))=(tau i s,0,-s) := by
  rw [← axis_forward i s hs]
  apply (data i).inverse_forward
  change |(0:ℝ)|<1
  norm_num

theorem axis_target (i : Fin 3) (s : ℝ) (hs : |s|≤1/10) :
    graphPoint (axis i s)∈(data i).target := by
  rw [← axis_forward i s hs]
  change |(data i).normalCoord ((data i).forward (tau i s,0,-s))|<1
  rw [(data i).normal_forward]
  norm_num

def normal (i : Fin 3) (p : R2) : R3 :=
  (data i).inverse (graphPoint p)

theorem normal_center (i : Fin 3) : normal i (puncture i)=(tau i 0,0,0) := by
  have h := axis_inverse i 0 (by norm_num)
  rw [axis_zero,neg_zero] at h
  exact h

theorem data0 : (data 0).dx=0 ∧ (data 0).dy=1 ∧ (data 0).x=40 ∧ (data 0).y=100 := by
  have hr : (raw P (edge 0)).dx=0 ∧ (raw P (edge 0)).dy=1 := by decide +kernel
  have hp : P.at (edge 0)=(⟨40,100,1,24,false⟩:V) := rfl
  change ((raw P (edge 0)).dx:ℝ)=0 ∧ ((raw P (edge 0)).dy:ℝ)=1 ∧
    ((P.at (edge 0)).x:ℝ)=40 ∧ ((P.at (edge 0)).y:ℝ)=100
  rw [hr.1,hr.2,hp]
  norm_num

theorem data1 : (data 1).dx=(-1:ℝ) ∧ (data 1).dy=0 ∧ (data 1).x=60 ∧ (data 1).y=110 := by
  have hr : (raw P (edge 1)).dx=(-1:ℤ) ∧ (raw P (edge 1)).dy=0 := by decide +kernel
  have hp : P.at (edge 1)=(⟨60,110,0,0,false⟩:V) := rfl
  change ((raw P (edge 1)).dx:ℝ)=-1 ∧ ((raw P (edge 1)).dy:ℝ)=0 ∧
    ((P.at (edge 1)).x:ℝ)=60 ∧ ((P.at (edge 1)).y:ℝ)=110
  rw [hr.1,hr.2,hp]
  norm_num

theorem data2 : (data 2).dx=1 ∧ (data 2).dy=0 ∧ (data 2).x=70 ∧ (data 2).y=110 := by
  have hr : (raw P (edge 2)).dx=1 ∧ (raw P (edge 2)).dy=0 := by decide +kernel
  have hp : P.at (edge 2)=(⟨70,110,0,0,false⟩:V) := rfl
  change ((raw P (edge 2)).dx:ℝ)=1 ∧ ((raw P (edge 2)).dy:ℝ)=0 ∧
    ((P.at (edge 2)).x:ℝ)=70 ∧ ((P.at (edge 2)).y:ℝ)=110
  rw [hr.1,hr.2,hp]
  norm_num

theorem normal_re0 (p : R2) : (normal 0 p).2.1=40-p.1 := by
  obtain ⟨a,b,c,d⟩ := data0
  change -(data 0).dy*(p.1-(data 0).x)+(data 0).dx*(p.2-(data 0).y)=_
  rw [a,b,c,d]
  ring

theorem normal_re1 (p : R2) : (normal 1 p).2.1=110-p.2 := by
  obtain ⟨a,b,c,d⟩ := data1
  change -(data 1).dy*(p.1-(data 1).x)+(data 1).dx*(p.2-(data 1).y)=_
  rw [a,b,c,d]
  ring

theorem normal_re2 (p : R2) : (normal 2 p).2.1=p.2-110 := by
  obtain ⟨a,b,c,d⟩ := data2
  change -(data 2).dy*(p.1-(data 2).x)+(data 2).dx*(p.2-(data 2).y)=_
  rw [a,b,c,d]
  ring

theorem normal_im0 (p : R2) (hx : p.1=40) (hy : |p.2-108|≤1/10) :
    (normal 0 p).2.2=(p.2-108)/4 := by
  let s := (108-p.2)/4
  have hs : |s|≤1/10 := by
    apply abs_le.mpr
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    dsimp [s]
    constructor <;> linarith
  have he : axis 0 s=p := by
    apply Prod.ext
    · change (40:ℝ)=p.1
      exact hx.symm
    · change 108-4*s=p.2
      unfold s
      ring
  have h := axis_inverse 0 s hs
  rw [he] at h
  change normal 0 p=(tau 0 s,0,-s) at h
  rw [h]
  change -s=(p.2-108)/4
  unfold s
  ring

theorem normal_im1 (p : R2) (hy : p.2=110) (hx : |p.1-55|≤1/10) :
    (normal 1 p).2.2=(p.1-55)/5 := by
  let s := (55-p.1)/5
  have hs : |s|≤1/10 := by
    apply abs_le.mpr
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    dsimp [s]
    constructor <;> linarith
  have he : axis 1 s=p := by
    apply Prod.ext
    · change 55-5*s=p.1
      unfold s
      ring
    · exact hy.symm
  have h := axis_inverse 1 s hs
  rw [he] at h
  change normal 1 p=(tau 1 s,0,-s) at h
  rw [h]
  change -s=(p.1-55)/5
  unfold s
  ring

theorem normal_im2 (p : R2) (hy : p.2=110) (hx : |p.1-220/3|≤1/10) :
    (normal 2 p).2.2= -(3/10)*(p.1-220/3) := by
  let s := (3/10)*(p.1-220/3)
  have hs : |s|≤1/10 := by
    apply abs_le.mpr
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    dsimp [s]
    constructor <;> linarith
  have he : axis 2 s=p := by
    apply Prod.ext
    · change 220/3+10*s/3=p.1
      unfold s
      ring
    · exact hy.symm
  have h := axis_inverse 2 s hs
  rw [he] at h
  change normal 2 p=(tau 2 s,0,-s) at h
  rw [h]
  change -s= _
  unfold s
  ring

def cell (i : Fin 3) : RectangleShrink.Cell where
  xl := xCut i.val
  xr := xCut (i.val+1)
  yb := 100
  yt := 120
  center := puncture i
  xl_lt := (puncture_interior i).1
  xr_gt := (puncture_interior i).2.1
  yb_lt := (puncture_interior i).2.2.1
  yt_gt := (puncture_interior i).2.2.2

def localSet (ρ : ℝ) (i : Fin 3) : Set R2 :=
  graphPoint ⁻¹' ((data i).target ∩ (data i).inverse ⁻¹'
    {q | 0<q.1 ∧ q.1<1 ∧ q∈MiterEdge.Data.crossInterior ρ}) ∩
  {p | |p.1-(puncture i).1|<1/10 ∧ |p.2-(puncture i).2|<1/10}

theorem localSet_open (ρ : ℝ) (i : Fin 3) : IsOpen (localSet ρ i) := by
  apply IsOpen.inter
  · apply IsOpen.preimage graphPoint_continuous
    apply (data i).inverse_continuousOn.isOpen_inter_preimage (data i).target_open
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (MiterEdge.Data.cross_open ρ))
  · exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)

theorem center_local (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) : puncture i∈localSet ρ i := by
  have ht := tau_bounds i 0 (by norm_num)
  have htarget := axis_target i 0 (by norm_num)
  rw [axis_zero] at htarget
  refine ⟨⟨htarget,?_⟩,?_⟩
  · change 0<(normal i (puncture i)).1 ∧ (normal i (puncture i)).1<1 ∧
      (normal i (puncture i))∈MiterEdge.Data.crossInterior ρ
    rw [normal_center]
    exact ⟨ht.1,ht.2,by change (0:ℝ)^2+0^2<ρ^2; nlinarith⟩
  · norm_num

theorem small_square_exists (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) :
    ∃ S : RectangleShrink.Size (cell i), RectangleShrink.smallSquare (cell i) S⊆localSet ρ i :=
  RectangleShrink.size_exists _ _ (localSet_open ρ i) (center_local ρ hρ i)

abbrev Local (ρ : ℝ) (i : Fin 3) := ↥(localSet ρ i)

def localTime (ρ : ℝ) (i : Fin 3) (p : Local ρ i) : Time :=
  ⟨(normal i p.val).1,p.property.1.2.1.le,p.property.1.2.2.1.le⟩

def localDisk (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) (p : Local ρ i) : Disk :=
  diskOf ⟨(normal i p.val).2.1/ρ,(normal i p.val).2.2/ρ⟩
    (disk_of_cross ρ _ _ hρ p.property.1.2.2.2).le

def localTube (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) (p : Local ρ i) : Torus :=
  (localDisk ρ hρ i p,domainHomeo P.n (sample (edge i) (localTime ρ i p)))

theorem local_normal_continuous (ρ : ℝ) (i : Fin 3) :
    Continuous (fun p : Local ρ i => normal i p.val) := by
  have h : ContinuousOn (normal i) (localSet ρ i) :=
    (data i).inverse_continuousOn.comp graphPoint_continuous.continuousOn
      (fun p hp => hp.1.1)
  exact continuousOn_iff_continuous_restrict.mp h

theorem localTube_continuous (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) :
    Continuous (localTube ρ hρ i) := by
  have hn := local_normal_continuous ρ i
  have ht : Continuous (localTime ρ i) := hn.fst.subtype_mk _
  have hd : Continuous (localDisk ρ hρ i) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : Local ρ i => (⟨(normal i p.val).2.1/ρ,(normal i p.val).2.2/ρ⟩:ℂ))
    convert (Complex.continuous_ofReal.comp (hn.snd.fst.div_const ρ)).add
      ((Complex.continuous_ofReal.comp (hn.snd.snd.div_const ρ)).mul
         (continuous_const : Continuous (fun _ : Local ρ i => Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hs : Continuous (fun t : Time => sample (edge i) t) :=
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  exact hd.prodMk ((domainHomeo P.n).continuous.comp (hs.comp ht))

theorem localTube_value (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) (p : Local ρ i) :
    tube blackFrames ρ (localTube ρ hρ i p)=graphPoint p.val := by
  unfold tube localTube
  rw [Homeomorph.symm_apply_apply,spatial_sample]
  have he : samplePoint ρ (localDisk ρ hρ i p) (localTime ρ i p)=normal i p.val := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change ρ*((normal i p.val).2.1/ρ)=(normal i p.val).2.1
        field_simp [hρ.ne']
      · change ρ*((normal i p.val).2.2/ρ)=(normal i p.val).2.2
        field_simp [hρ.ne']
  rw [he]
  exact (data i).forward_inverse _ p.property.1.1

theorem local_normal_nonzero (ρ : ℝ) (hρ : 0<ρ) (i : Fin 3) (p : Local ρ i)
    (hp : cellInside i p.val) (hne : p.val≠puncture i) :
    (localDisk ρ hρ i p).val≠0 := by
  intro hz
  have hd : localDisk ρ hρ i p=zeroDisk := Subtype.ext hz
  have h := localTube_value ρ hρ i p
  unfold localTube at h
  rw [hd,tube_core] at h
  exact cell_no_other_punctures i p.val hp hne ⟨_,h⟩

#print axioms flat_axis
#print axioms axis_forward
#print axioms axis_inverse
#print axioms normal_center
#print axioms normal_re0
#print axioms normal_re1
#print axioms normal_re2
#print axioms normal_im0
#print axioms normal_im1
#print axioms normal_im2
#print axioms small_square_exists
#print axioms localTube_continuous
#print axioms localTube_value
#print axioms local_normal_nonzero
end KnotGeometry.RedLocalNormal
