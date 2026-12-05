import KnotGeometry.TorusSeamAtlas
import Mathlib.Topology.ContinuousOn

/-!
The actual open seam neighborhood inside the quotient of two solid
tori, attached by an independently specified boundary homeomorphism.
The chart uses the radius and angle of each original torus. Its
inverse is constructed by closed pasting of the two half-collars.

This establishes the open seam chart of the surgery space, not just
a chart on an abstract collar. It also identifies the signed
coordinates of the integral exterior rotations. Compatibility of the
full smooth atlas with the two interior charts is a separate step.
-/
noncomputable section
namespace KnotGeometry.ActualFillingCollar
open Set FramingCoordinates TorusSeamAtlas SolidTorusExtension
open scoped Topology Manifold ContDiff

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'

abbrev Angular := Boundary ≃ₜ Boundary

def attach (h : Angular) (b : Boundary) : Torus := fillingInclusion (h b)
abbrev Q (h : Angular) := Glued (attach h) fillingInclusion

def left (h : Angular) (x : Torus) : Q h := Quot.mk _ (.inl x)
def right (h : Angular) (x : Torus) : Q h := Quot.mk _ (.inr x)

theorem left_continuous (h : Angular) : Continuous (left h) :=
  continuous_quot_mk.comp continuous_inl
theorem right_continuous (h : Angular) : Continuous (right h) :=
  continuous_quot_mk.comp continuous_inr

theorem seam (h : Angular) (b : Boundary) :
    left h (fillingInclusion (h b))=right h (fillingInclusion b) :=
  Quot.sound (Seam.join b)

def radius (h : Angular) : Q h → ℝ :=
  Quot.lift (Sum.elim (fun x : Torus => ‖x.1.val‖) (fun x : Torus => ‖x.1.val‖))
    (by intro a b he; cases he with | join b =>
          change ‖(h b).1.val‖=‖b.1.val‖
          rw [circleNorm,circleNorm])

theorem radius_continuous (h : Angular) : Continuous (radius h) := by
  apply continuous_quot_lift
  exact continuous_sum_dom.mpr
    ⟨(continuous_subtype_val.comp continuous_fst).norm,
      (continuous_subtype_val.comp continuous_fst).norm⟩

theorem radius_le_one (h : Angular) (q : Q h) : radius h q≤1 := by
  refine Quot.inductionOn q ?_
  intro x
  cases x with
  | inl x => exact diskNorm x.1
  | inr x => exact diskNorm x.1

def collarSet (h : Angular) : Set (Q h) := {q | 1/2<radius h q}
abbrev Collar (h : Angular) := ↥(collarSet h)

theorem collar_open (h : Angular) : IsOpen (collarSet h) :=
  isOpen_lt continuous_const (radius_continuous h)

def angle (x : Torus) : Boundary :=
  (if hn : x.1.val=0 then 1 else unitFactor x.1.val hn,x.2)

theorem angle_boundary (b : Boundary) : angle (fillingInclusion b)=b := by
  apply Prod.ext
  · have hn : b.1.val≠0 := by
      intro he
      have hh := circleNorm b.1
      rw [he,norm_zero] at hh
      norm_num at hh
    change (if h : b.1.val=0 then 1 else unitFactor b.1.val h)=b.1
    rw [dif_neg hn]
    apply Subtype.ext
    change b.1.val/(‖b.1.val‖:ℂ)=b.1.val
    rw [circleNorm,Complex.ofReal_one,div_one]
  · rfl

theorem angle_continuousAt (x : Torus) (hx : x.1.val≠0) : ContinuousAt angle x := by
  let U : Set Torus := {x | x.1.val≠0}
  have hU : IsOpen U := (isClosed_eq (continuous_subtype_val.comp continuous_fst)
    continuous_const).isOpen_compl
  have hc : ContinuousOn angle U := by
    rw [continuousOn_iff_continuous_restrict]
    have hn (p : U) : p.val.1.val≠0 := p.property
    have h1 : Continuous (fun p : U => p.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous (fun p : U => p.val.2) := continuous_snd.comp continuous_subtype_val
    have he : U.restrict angle =
        fun p : U => (unitFactor p.val.1.val (hn p),p.val.2) := by
      funext p
      change ((if h : p.val.1.val=0 then 1 else unitFactor p.val.1.val h),p.val.2)=_
      rw [dif_neg (hn p)]
    rw [he]
    exact (continuous_unitFactor _ h1 hn).prodMk h2
  exact hc.continuousAt (hU.mem_nhds hx)

def signed (h : Angular) : Q h → Boundary × ℝ :=
  Quot.lift (Sum.elim (fun x : Torus => (h.symm (angle x),1-‖x.1.val‖))
    (fun x : Torus => (angle x,‖x.1.val‖-1))) (by
      intro a b he
      cases he with
      | join b =>
        change (h.symm (angle (fillingInclusion (h b))),1-‖(h b).1.val‖)=
          (angle (fillingInclusion b),‖b.1.val‖-1)
        rw [angle_boundary,angle_boundary,Homeomorph.symm_apply_apply,
          circleNorm,circleNorm]; simp)

theorem signed_left (h : Angular) (x : Torus) :
    signed h (left h x)=(h.symm (angle x),1-‖x.1.val‖) := rfl
theorem signed_right (h : Angular) (x : Torus) :
    signed h (right h x)=(angle x,‖x.1.val‖-1) := rfl

theorem signed_continuousOn (h : Angular) : ContinuousOn (signed h) (collarSet h) := by
  have hq : Topology.IsQuotientMap (@Quot.mk (Torus ⊕ Torus) (Seam (attach h) fillingInclusion)) :=
    isQuotientMap_quot_mk
  apply (hq.continuousOn_isOpen_iff (collar_open h)).mpr
  intro x hx
  cases x with
  | inl t =>
    have ht : 1/2<‖t.1.val‖ := hx
    have hn : t.1.val≠0 := by
      intro he
      rw [he,norm_zero] at ht
      norm_num at ht
    have hc : ContinuousAt (fun x : Torus => (h.symm (angle x),1-‖x.1.val‖)) t :=
      (h.symm.continuous.continuousAt.comp (angle_continuousAt t hn)).prodMk
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst).norm).continuousAt
    have he := (Topology.IsOpenEmbedding.inl : Topology.IsOpenEmbedding
      (Sum.inl : Torus → Torus ⊕ Torus)).continuousAt_iff.mp
      (show ContinuousAt ((signed h ∘ Quot.mk (Seam (attach h) fillingInclusion)) ∘ Sum.inl) t from hc)
    exact he.continuousWithinAt
  | inr t =>
    have ht : 1/2<‖t.1.val‖ := hx
    have hn : t.1.val≠0 := by
      intro he
      rw [he,norm_zero] at ht
      norm_num at ht
    have hc : ContinuousAt (fun x : Torus => (angle x,‖x.1.val‖-1)) t :=
      (angle_continuousAt t hn).prodMk
        ((continuous_subtype_val.comp continuous_fst).norm.sub continuous_const).continuousAt
    have he := (Topology.IsOpenEmbedding.inr : Topology.IsOpenEmbedding
      (Sum.inr : Torus → Torus ⊕ Torus)).continuousAt_iff.mp
      (show ContinuousAt ((signed h ∘ Quot.mk (Seam (attach h) fillingInclusion)) ∘ Sum.inr) t from hc)
    exact he.continuousWithinAt

def strip : Set (Boundary × ℝ) := {p | |p.2|<1/2}
abbrev Strip := ↥strip

theorem strip_open : IsOpen strip := isOpen_lt continuous_snd.abs continuous_const

theorem signed_radius (h : Angular) (q : Q h) :
    |(signed h q).2|=1-radius h q := by
  refine Quot.inductionOn q ?_
  intro x
  cases x with
  | inl t =>
    change |1-‖t.1.val‖|=1-‖t.1.val‖
    exact abs_of_nonneg (sub_nonneg.mpr (diskNorm t.1))
  | inr t =>
    change |‖t.1.val‖-1|=1-‖t.1.val‖
    rw [abs_of_nonpos (sub_nonpos.mpr (diskNorm t.1))]
    ring

def toStrip (h : Angular) (q : Collar h) : Strip :=
  ⟨signed h q.val,by
    change |(signed h q.val).2|<1/2
    rw [signed_radius]
    have hq : 1/2<radius h q.val := q.property
    linarith⟩

theorem toStrip_continuous (h : Angular) : Continuous (toStrip h) :=
  ((continuousOn_iff_continuous_restrict.mp (signed_continuousOn h))).subtype_mk _

def atRadius (b : Boundary) (r : ℝ) (hr : 0≤r) (hr' : r≤1) : Torus :=
  (diskOf (r • b.1.val) (by rw [norm_smul,Real.norm_of_nonneg hr,circleNorm,mul_one]; exact hr'),b.2)

theorem atRadius_norm (b : Boundary) (r : ℝ) (hr : 0≤r) (hr' : r≤1) :
    ‖(atRadius b r hr hr').1.val‖=r := by
  change ‖r • b.1.val‖=r
  rw [norm_smul,Real.norm_of_nonneg hr,circleNorm,mul_one]

theorem atRadius_angle (b : Boundary) (r : ℝ) (hr : 0<r) (hr' : r≤1) :
    angle (atRadius b r hr.le hr')=b := by
  have hn : r • b.1.val≠0 := by
    intro he
    have hh := atRadius_norm b r hr.le hr'
    change ‖r • b.1.val‖=r at hh
    rw [he,norm_zero] at hh
    linarith
  apply Prod.ext
  · change (if h : r • b.1.val=0 then 1 else unitFactor (r • b.1.val) h)=b.1
    rw [dif_neg hn]
    apply Subtype.ext
    change (r • b.1.val)/(‖r • b.1.val‖:ℂ)=b.1.val
    rw [norm_smul,Real.norm_of_nonneg hr.le,circleNorm,mul_one,Complex.real_smul]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  · rfl

theorem atRadius_one (b : Boundary) :
    atRadius b 1 zero_le_one le_rfl=fillingInclusion b := by
  apply Prod.ext
  · apply Subtype.ext
    change (1:ℝ) • b.1.val=b.1.val
    simp
  · rfl

theorem atRadius_recover (x : Torus) (h : 0<‖x.1.val‖) :
    atRadius (angle x) ‖x.1.val‖ (norm_nonneg _) (diskNorm x.1)=x := by
  have hn : x.1.val≠0 := norm_ne_zero_iff.mp h.ne'
  apply Prod.ext
  · apply Subtype.ext
    change ‖x.1.val‖ • ((if h : x.1.val=0 then 1 else unitFactor x.1.val h):Circle).val=x.1.val
    rw [dif_neg hn]
    change ‖x.1.val‖ • (x.1.val/(‖x.1.val‖:ℂ))=x.1.val
    rw [Complex.real_smul,← mul_div_assoc,mul_comm (‖x.1.val‖:ℂ),mul_div_cancel_right₀]
    exact Complex.ofReal_ne_zero.mpr h.ne'
  · rfl

def posPiece (h : Angular) (p : Strip) (hp : 0≤p.val.2) : Torus :=
  atRadius (h p.val.1) (1-p.val.2)
    (by have hh := (abs_lt.mp (show |p.val.2| < (1/2:ℝ) from p.property)).2; linarith) (by linarith)

def negPiece (p : Strip) (hp : p.val.2≤0) : Torus :=
  atRadius p.val.1 (1+p.val.2)
    (by have hh := (abs_lt.mp (show |p.val.2| < (1/2:ℝ) from p.property)).1; linarith) (by linarith)

def fromStripRaw (h : Angular) (p : Strip) : Q h :=
  if hp : 0≤p.val.2 then left h (posPiece h p hp)
  else right h (negPiece p (le_of_not_ge hp))

theorem fromStrip_pos (h : Angular) (p : Strip) (hp : 0≤p.val.2) :
    fromStripRaw h p=left h (posPiece h p hp) := by simp [fromStripRaw,hp]

theorem fromStrip_neg (h : Angular) (p : Strip) (hp : p.val.2≤0) :
    fromStripRaw h p=right h (negPiece p hp) := by
  by_cases hn : 0≤p.val.2
  · have hz := le_antisymm hp hn
    rw [fromStrip_pos h p hn]
    have he1 : posPiece h p hn=fillingInclusion (h p.val.1) := by
      apply Prod.ext
      · apply Subtype.ext
        change (1-p.val.2) • (h p.val.1).1.val=(h p.val.1).1.val
        rw [hz,sub_zero,one_smul]
      · rfl
    have he2 : negPiece p hp=fillingInclusion p.val.1 := by
      apply Prod.ext
      · apply Subtype.ext
        change (1+p.val.2) • p.val.1.1.val=p.val.1.1.val
        rw [hz,add_zero,one_smul]
      · rfl
    rw [he1,he2,seam]
  · simp [fromStripRaw,hn]

theorem fromStrip_radius (h : Angular) (p : Strip) :
    radius h (fromStripRaw h p)=1-|p.val.2| := by
  by_cases hp : 0≤p.val.2
  · rw [fromStrip_pos h p hp,abs_of_nonneg hp]
    exact atRadius_norm _ _ _ _
  · rw [fromStrip_neg h p (le_of_not_ge hp),abs_of_nonpos (le_of_not_ge hp)]
    change ‖(negPiece p (le_of_not_ge hp)).1.val‖=1- -p.val.2
    unfold negPiece
    rw [atRadius_norm]
    ring

def fromStrip (h : Angular) (p : Strip) : Collar h :=
  ⟨fromStripRaw h p,by
    change 1/2<radius h (fromStripRaw h p)
    rw [fromStrip_radius]
    have hp : |p.val.2|<1/2 := p.property
    linarith⟩

theorem fromStripRaw_continuous (h : Angular) : Continuous (fromStripRaw h) := by
  let S : Set Strip := {p | 0≤p.val.2}
  let T : Set Strip := {p | p.val.2≤0}
  have hc : Continuous (fun p : Strip => p.val.2) := continuous_snd.comp continuous_subtype_val
  have hS : IsClosed S := isClosed_le continuous_const hc
  have hT : IsClosed T := isClosed_le hc continuous_const
  have hs : ContinuousOn (fromStripRaw h) S := by
    rw [continuousOn_iff_continuous_restrict]
    let f (p : S) := posPiece h p.val p.property
    have h1 : Continuous (fun p : S => h p.val.val.1) :=
      h.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    have h2 : Continuous (fun p : S => 1-p.val.val.2) :=
      continuous_const.sub (hc.comp continuous_subtype_val)
    have hf : Continuous f := ((h2.smul (continuous_subtype_val.comp h1.fst)).subtype_mk _).prodMk h1.snd
    have he : S.restrict (fromStripRaw h) = fun p => left h (f p) := by
      funext p
      exact fromStrip_pos h p.val p.property
    rw [he]
    exact (left_continuous h).comp hf
  have ht : ContinuousOn (fromStripRaw h) T := by
    rw [continuousOn_iff_continuous_restrict]
    let f (p : T) := negPiece p.val p.property
    have h1 : Continuous (fun p : T => p.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : Continuous (fun p : T => 1+p.val.val.2) :=
      continuous_const.add (hc.comp continuous_subtype_val)
    have hf : Continuous f := ((h2.smul (continuous_subtype_val.comp h1.fst)).subtype_mk _).prodMk h1.snd
    have he : T.restrict (fromStripRaw h) = fun p => right h (f p) := by
      funext p
      exact fromStrip_neg h p.val p.property
    rw [he]
    exact (right_continuous h).comp hf
  have hu : S∪T=univ := by
    ext x
    exact iff_true_intro (le_total 0 x.val.2)
  have he := hs.union_isClosed hS hT ht
  rw [hu] at he
  exact continuous_iff_continuousAt.mpr fun x =>
    (he x (Set.mem_univ x)).continuousAt Filter.univ_mem

theorem fromStrip_continuous (h : Angular) : Continuous (fromStrip h) :=
  (fromStripRaw_continuous h).subtype_mk _

theorem strip_inverse (h : Angular) (p : Strip) : toStrip h (fromStrip h p)=p := by
  apply Subtype.ext
  change signed h (fromStripRaw h p)=p.val
  by_cases hp : 0≤p.val.2
  · rw [fromStrip_pos h p hp,signed_left]
    have hpos : 0<1-p.val.2 := by have hh := (abs_lt.mp (show |p.val.2| < (1/2:ℝ) from p.property)).2; linarith
    have ha : angle (posPiece h p hp)=h p.val.1 := atRadius_angle _ _ hpos _
    rw [ha,Homeomorph.symm_apply_apply]
    apply Prod.ext
    · rfl
    · change 1-‖(posPiece h p hp).1.val‖=p.val.2
      unfold posPiece
      rw [atRadius_norm]
      ring
  · rw [fromStrip_neg h p (le_of_not_ge hp),signed_right]
    have hpos : 0<1+p.val.2 := by have hh := (abs_lt.mp (show |p.val.2| < (1/2:ℝ) from p.property)).1; linarith
    have ha : angle (negPiece p (le_of_not_ge hp))=p.val.1 := atRadius_angle _ _ hpos _
    rw [ha]
    apply Prod.ext
    · rfl
    · change ‖(negPiece p (le_of_not_ge hp)).1.val‖-1=p.val.2
      unfold negPiece
      rw [atRadius_norm]
      ring

theorem collar_inverse (h : Angular) (q : Collar h) : fromStrip h (toStrip h q)=q := by
  rcases q with ⟨q,hq⟩
  apply Subtype.ext
  revert hq
  refine Quot.inductionOn q ?_
  intro x hx
  cases x with
  | inl t =>
    let p : Strip := toStrip h ⟨left h t,hx⟩
    have hp : 0≤p.val.2 := sub_nonneg.mpr (diskNorm t.1)
    change fromStripRaw h p=left h t
    rw [fromStrip_pos h p hp]
    congr 1
    have ht : 1/2<‖t.1.val‖ := hx
    have hpos : 0<‖t.1.val‖ := by linarith
    have he : h p.val.1=angle t := h.apply_symm_apply _
    have hr : 1-p.val.2=‖t.1.val‖ := by change 1-(1-‖t.1.val‖)=_; ring
    unfold posPiece
    simp only [he,hr]
    exact atRadius_recover t hpos
  | inr t =>
    let p : Strip := toStrip h ⟨right h t,hx⟩
    have hp : p.val.2≤0 := sub_nonpos.mpr (diskNorm t.1)
    change fromStripRaw h p=right h t
    rw [fromStrip_neg h p hp]
    congr 1
    have ht : 1/2<‖t.1.val‖ := hx
    have hpos : 0<‖t.1.val‖ := by linarith
    have he : p.val.1=angle t := rfl
    have hr : 1+p.val.2=‖t.1.val‖ := by change 1+(‖t.1.val‖-1)=_; ring
    unfold negPiece
    simp only [he,hr]
    exact atRadius_recover t hpos

/-- An actual open neighborhood of the surgery seam is homeomorphic
to the open signed product collar. -/
def collarHomeo (h : Angular) : Collar h ≃ₜ Strip where
  toFun := toStrip h
  invFun := fromStrip h
  left_inv := collar_inverse h
  right_inv := strip_inverse h
  continuous_toFun := toStrip_continuous h
  continuous_invFun := fromStrip_continuous h

theorem seam_in_collar (h : Angular) (b : Boundary) :
    left h (attach h b)∈collarSet h := by
  change 1/2<‖(h b).1.val‖
  rw [circleNorm]
  norm_num

theorem seam_coordinates (h : Angular) (b : Boundary) :
    (collarHomeo h ⟨left h (attach h b),seam_in_collar h b⟩).val=(b,0) := by
  change (h.symm (angle (fillingInclusion (h b))),1-‖(h b).1.val‖)=(b,0)
  rw [angle_boundary,h.symm_apply_apply,circleNorm,sub_self]

/-! In these independent signed coordinates, the actual integral
exterior rotation from one gluing to the other is the identity. -/
def rotatedAttachment (h : Angular) (n : ℤ) : Angular :=
  h.trans (boundaryRotation n).toHomeomorph

def rotateFilling (h : Angular) (n : ℤ) : Q h ≃ₜ Q (rotatedAttachment h n) :=
  changeGluingBetween _ _ _ (rotation n) (fun b => rotation_on_boundary n (h b))

theorem rotate_radius (h : Angular) (n : ℤ) (q : Q h) :
    radius (rotatedAttachment h n) (rotateFilling h n q)=radius h q := by
  refine Quot.inductionOn q ?_
  intro x
  cases x with
  | inl x => exact rotation_norm n x
  | inr x => rfl

theorem rotate_angle (n : ℤ) (x : Torus) (hx : x.1.val≠0) :
    angle (rotation n x)=boundaryRotation n (angle x) := by
  have hn : (rotation n x).1.val≠0 := by
    rw [← norm_ne_zero_iff,rotation_norm]
    exact norm_ne_zero_iff.mpr hx
  apply Prod.ext
  · change (if h : (rotation n x).1.val=0 then 1 else unitFactor _ h)=
      x.2^n*(if h : x.1.val=0 then 1 else unitFactor _ h)
    rw [dif_neg hn,dif_neg hx]
    apply Subtype.ext
    change (rotation n x).1.val/(‖(rotation n x).1.val‖:ℂ)=
      ((x.2^n:Circle):ℂ)*(x.1.val/(‖x.1.val‖:ℂ))
    rw [rotation_norm,(rotation_coordinates n x).1,mul_div_assoc]
  · rfl

theorem rotate_signed (h : Angular) (n : ℤ) (q : Q h) (hq : q∈collarSet h) :
    signed (rotatedAttachment h n) (rotateFilling h n q)=signed h q := by
  revert hq
  refine Quot.inductionOn q ?_
  intro x hx
  cases x with
  | inl t =>
    have ht : 1/2<‖t.1.val‖ := hx
    have hn : t.1.val≠0 := by
      intro he
      rw [he,norm_zero] at ht
      norm_num at ht
    change ((rotatedAttachment h n).symm (angle (rotation n t)),1-‖(rotation n t).1.val‖)=
      (h.symm (angle t),1-‖t.1.val‖)
    rw [rotation_norm,rotate_angle n t hn]
    apply Prod.ext
    · change h.symm ((boundaryRotation n).toHomeomorph.symm
        ((boundaryRotation n).toHomeomorph (angle t)))=_
      rw [Homeomorph.symm_apply_apply]
    · rfl
  | inr t => rfl

#print axioms radius_continuous
#print axioms collar_open
#print axioms signed_continuousOn
#print axioms atRadius_recover
#print axioms fromStripRaw_continuous
#print axioms strip_inverse
#print axioms collar_inverse
#print axioms collarHomeo
#print axioms seam_coordinates
#print axioms rotateFilling
#print axioms rotate_radius
#print axioms rotate_signed
end KnotGeometry.ActualFillingCollar
