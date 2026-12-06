import KnotGeometry.FramedFilling
import KnotGeometry.GlobalFraming
import KnotGeometry.PolygonCycle
import Mathlib.Logic.Relation

/-! The precise detour surface used in a handle slide. Its two pieces
are the actual exterior band and a meridian disk in the *attached*
solid torus. The ambient quotient is the ordinary framed surgery
quotient. The seam classification prevents any hidden identifications
of interior points. A seam-adapted meridian rectangle gives an explicit
rectangle parameterization of the entire surface. No ambient isotopy
extension theorem is asserted here. -/
noncomputable section
namespace KnotGeometry.DetourDisk
open Set FramedTubes FramingCoordinates PolygonCycle
open scoped Topology

section ExactSeam
variable {E V B : Type*} (e : B → E) (j : B → V)

/-- The only possible identifications when both seam maps are injective. -/
def relation : E ⊕ V → E ⊕ V → Prop
  | .inl x,.inl y => x=y
  | .inr x,.inr y => x=y
  | .inl x,.inr y => ∃ b,e b=x ∧ j b=y
  | .inr x,.inl y => ∃ b,e b=y ∧ j b=x

theorem relation_equivalence (he : Function.Injective e) (hj : Function.Injective j) :
    Equivalence (relation e j) := by
  constructor
  · intro x
    cases x <;> rfl
  · intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · intro x y z h k
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        cases z with
        | inl z => exact Eq.trans h k
        | inr z =>
          obtain ⟨b,hb,hb'⟩ := k
          exact ⟨b,hb.trans h.symm,hb'⟩
      | inr y =>
        cases z with
        | inl z =>
          obtain ⟨b,hb,hb'⟩ := h
          obtain ⟨c,hc,hc'⟩ := k
          have hbc : b=c := hj (hb'.trans hc'.symm)
          subst c
          exact hb.symm.trans hc
        | inr z =>
          obtain ⟨b,hb,hb'⟩ := h
          exact ⟨b,hb,hb'.trans k⟩
    | inr x =>
      cases y with
      | inl y =>
        cases z with
        | inl z =>
          obtain ⟨b,hb,hb'⟩ := h
          exact ⟨b,hb.trans k,hb'⟩
        | inr z =>
          obtain ⟨b,hb,hb'⟩ := h
          obtain ⟨c,hc,hc'⟩ := k
          have hbc : b=c := he (hb.trans hc.symm)
          subst c
          exact hb'.symm.trans hc'
      | inr y =>
        cases z with
        | inl z =>
          obtain ⟨b,hb,hb'⟩ := k
          exact ⟨b,hb,hb'.trans h.symm⟩
        | inr z => exact Eq.trans h k

theorem quotient_exact (he : Function.Injective e) (hj : Function.Injective j)
    {x y : E ⊕ V} (h : Quot.mk (Seam e j) x=Quot.mk (Seam e j) y) :
    relation e j x y := by
  let S : Setoid (E ⊕ V) := ⟨relation e j,relation_equivalence e j he hj⟩
  let f : Glued e j → Quotient S :=
    Quot.lift (Quotient.mk S) (by
      intro a b hab
      cases hab with
      | join c => exact Quotient.sound (show relation e j _ _ from ⟨c,rfl,rfl⟩))
  exact Quotient.exact (congrArg f h)

theorem left_exact (he : Function.Injective e) (hj : Function.Injective j)
    {x y : E} (h : (Quot.mk (Seam e j) (.inl x))=Quot.mk (Seam e j) (.inl y)) :
    x=y := quotient_exact e j he hj h

theorem right_exact (he : Function.Injective e) (hj : Function.Injective j)
    {x y : V} (h : (Quot.mk (Seam e j) (.inr x))=Quot.mk (Seam e j) (.inr y)) :
    x=y := quotient_exact e j he hj h

theorem cross_exact (he : Function.Injective e) (hj : Function.Injective j)
    {x : E} {y : V} (h : (Quot.mk (Seam e j) (.inl x))=Quot.mk (Seam e j) (.inr y)) :
    ∃ b,e b=x ∧ j b=y := quotient_exact e j he hj h

end ExactSeam

section Surface
variable {X : Type*} [TopologicalSpace X] (L : FramedTubes X Unit)

theorem attach_injective : Function.Injective L.surgeryAttach := by
  rintro ⟨⟨⟩,v,u⟩ ⟨⟨⟩,v',u'⟩ h
  have he := L.injective_tube () (congrArg Subtype.val h)
  have hh : (u,v)=(u',v') := GlobalFraming.fillingInclusion_injective he
  cases hh
  rfl

theorem piece_injective : Function.Injective (pieceInclusion : Port Unit → Piece Unit) := by
  rintro ⟨⟨⟩,v,u⟩ ⟨⟨⟩,v',u'⟩ h
  have he : fillingInclusion (v,u)=fillingInclusion (v',u') :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hh := GlobalFraming.fillingInclusion_injective he
  cases hh
  rfl

abbrev Rectangle := Time × Time

variable (w : Time → Circle) (u : Circle)

def bandEdge (v : Time) : Rectangle := (zeroTime,v)
def diskEdge (v : Time) : Disk := asDisk (w v)

abbrev Surface := Glued bandEdge (diskEdge w)

structure Band where
  map : Rectangle → X
  continuous_map : Continuous map
  injective_map : Function.Injective map
  -- The closed tube is met exactly along the upper side.
  tube_exact : ∀ p : Rectangle,∀ t : Torus,
    map p=L.tube () t →
      p.1=zeroTime ∧ t=(asDisk u,w p.2)
  upper : ∀ v,map (bandEdge v)=L.tube () (asDisk u,w v)

variable (D : Band L w u)

def bandExterior (p : Rectangle) : Exterior L :=
  ⟨D.map p,by
    intro h
    obtain ⟨i,t,ht,he⟩ := (mem_removed L _).mp h
    cases i
    have hh := (D.tube_exact p t he.symm).2
    rw [hh] at ht
    change ‖u.val‖<1 at ht
    rw [circleNorm] at ht
    exact (lt_irrefl _) ht⟩

def meridianDisk (z : Disk) : Piece Unit := ⟨(),(z,u)⟩

def outsideClass (p : Rectangle) : Filled L :=
  Quot.mk _ (.inl (bandExterior L w u D p))

def diskClass (z : Disk) : Filled L := Quot.mk _ (.inr (meridianDisk u z))

theorem shared_side (v : Time) :
    outsideClass L w u D (bandEdge v)=diskClass L u (diskEdge w v) := by
  let b : Port Unit := ((),w v,u)
  have h : bandExterior L w u D (bandEdge v)=L.surgeryAttach b := by
    apply Subtype.ext
    exact D.upper v
  change Quot.mk (Seam L.surgeryAttach pieceInclusion)
    (.inl (bandExterior L w u D (bandEdge v)))=_
  rw [h]
  exact Quot.sound (Seam.join b)

def actualSurface : Surface w → Filled L :=
  Quot.lift (Sum.elim (outsideClass L w u D) (diskClass L u)) (by
    intro x y h
    cases h with
    | join v => exact shared_side L w u D v)

theorem outsideClass_continuous : Continuous (outsideClass L w u D) :=
  continuous_quot_mk.comp (continuous_inl.comp (D.continuous_map.subtype_mk _))

theorem meridianDisk_continuous : Continuous (meridianDisk u) :=
  continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)

theorem actualSurface_continuous : Continuous (actualSurface L w u D) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨outsideClass_continuous L w u D,
      continuous_quot_mk.comp (continuous_inr.comp (meridianDisk_continuous u))⟩)

theorem cross_class (p : Rectangle) (z : Disk)
    (h : outsideClass L w u D p=diskClass L u z) :
    p=bandEdge p.2 ∧ z=diskEdge w p.2 := by
  obtain ⟨b,hb,hb'⟩ := cross_exact L.surgeryAttach pieceInclusion
    (attach_injective L) piece_injective h
  rcases b with ⟨⟨⟩,v,u'⟩
  have he : D.map p=L.tube () (asDisk u',v) :=
    (congrArg Subtype.val hb).symm
  obtain ⟨hp,ht⟩ := D.tube_exact p (asDisk u',v) he
  have hv : v=w p.2 := congrArg Prod.snd ht
  have hz : asDisk v=z := congrArg Prod.fst
    (eq_of_heq (Sigma.mk.inj_iff.mp hb').2 :
      fillingInclusion (v,u')=(z,u))
  exact ⟨Prod.ext hp rfl,hz.symm.trans (congrArg asDisk hv)⟩

theorem actualSurface_injective : Function.Injective (actualSurface L w u D) := by
  intro x y
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q => ?_)
  intro h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have he := left_exact L.surgeryAttach pieceInclusion
        (attach_injective L) piece_injective h
      have hh := D.injective_map (congrArg Subtype.val he)
      rw [hh]
    | inr z =>
      obtain ⟨hp,hz⟩ := cross_class L w u D p z h
      have he : (Quot.mk (Seam bandEdge (diskEdge w)) (.inl p))=
          Quot.mk _ (.inl (bandEdge p.2)) := congrArg (fun p =>
            Quot.mk (Seam bandEdge (diskEdge w)) (.inl p)) hp
      exact he.trans ((Quot.sound (Seam.join p.2)).trans
        (congrArg (fun z => Quot.mk (Seam bandEdge (diskEdge w)) (.inr z)) hz.symm))
  | inr z =>
    cases q with
    | inl q =>
      obtain ⟨hq,hz⟩ := cross_class L w u D q z h.symm
      have he : (Quot.mk (Seam bandEdge (diskEdge w)) (.inl q))=
          Quot.mk _ (.inl (bandEdge q.2)) := congrArg (fun q =>
            Quot.mk (Seam bandEdge (diskEdge w)) (.inl q)) hq
      exact (he.trans ((Quot.sound (Seam.join q.2)).trans
        (congrArg (fun z => Quot.mk (Seam bandEdge (diskEdge w)) (.inr z)) hz.symm))).symm
    | inr z' =>
      have he := right_exact L.surgeryAttach pieceInclusion
        (attach_injective L) piece_injective h
      have hz : z=z' := congrArg Prod.fst
        (eq_of_heq (Sigma.mk.inj_iff.mp he).2 : (z,u)=(z',u))
      rw [hz]

theorem actualSurface_band (p : Rectangle) :
    actualSurface L w u D (Quot.mk _ (.inl p))=outsideClass L w u D p := rfl
theorem actualSurface_disk (z : Disk) :
    actualSurface L w u D (Quot.mk _ (.inr z))=diskClass L u z := rfl

/-- An exterior point disjoint from the entire closed upper tube is
on this surface precisely when it is on the physical band. This
excludes unintended intersections inside the meridian disk. -/
theorem exterior_intersection (x : Exterior L)
    (hx : ∀ t,L.tube () t≠x.val) :
    (Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inl x))∈
      range (actualSurface L w u D) ↔ x.val∈range D.map := by
  constructor
  · rintro ⟨q,hq⟩
    revert hq
    refine Quot.inductionOn q ?_
    intro p h
    cases p with
    | inl p =>
      have he := left_exact L.surgeryAttach pieceInclusion
        (attach_injective L) piece_injective h
      exact ⟨p,congrArg Subtype.val he⟩
    | inr z =>
      obtain ⟨b,hb,_⟩ := cross_exact L.surgeryAttach pieceInclusion
        (attach_injective L) piece_injective h.symm
      rcases b with ⟨⟨⟩,v,u'⟩
      exact (hx (asDisk u',v) (congrArg Subtype.val hb)).elim
  · rintro ⟨p,hp⟩
    refine ⟨Quot.mk _ (.inl p),?_⟩
    exact congrArg (fun x : Exterior L => Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inl x))
      (Subtype.ext hp)

end Surface

#print axioms relation_equivalence
#print axioms quotient_exact
#print axioms left_exact
#print axioms right_exact
#print axioms cross_exact
#print axioms attach_injective
#print axioms piece_injective
#print axioms shared_side
#print axioms actualSurface_continuous
#print axioms cross_class
#print axioms actualSurface_injective
#print axioms exterior_intersection
end KnotGeometry.DetourDisk
