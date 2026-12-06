import KnotGeometry.StagedTubeSystem
import KnotGeometry.BlueDetourArc

/-! Relabel the actual four preferred source tubes, fill precisely the
upper component first, retain the other three parametrized tubes in the
actual quotient, and transport them by ambient homeomorphisms of that
quotient. No slide or comparison with B is presumed. -/
noncomputable section
namespace KnotGeometry.TubeRelabel
open Set FramedTubes
open scoped Topology
variable {X I J : Type*} [TopologicalSpace X]

def relabel (L : FramedTubes X I) (e : J ≃ I) : FramedTubes X J where
  tube := fun j => L.tube (e j)
  continuous_tube := fun j => L.continuous_tube (e j)
  injective_tube := fun j => L.injective_tube (e j)
  component_of_eq := fun h => e.injective (L.component_of_eq h)
  interior_open := fun j => L.interior_open (e j)

theorem removed_eq (L : FramedTubes X I) (e : J ≃ I) :
    (relabel L e).removed=L.removed := by
  ext x
  rw [mem_removed,mem_removed]
  constructor
  · rintro ⟨j,t,ht,hx⟩
    exact ⟨e j,t,ht,hx⟩
  · rintro ⟨i,t,ht,hx⟩
    refine ⟨e.symm i,t,ht,?_⟩
    change L.tube (e (e.symm i)) t=x
    rw [e.apply_symm_apply]
    exact hx

def ports (e : J ≃ I) : Port J ≃ Port I :=
  e.prodCongr (Equiv.refl Boundary)

def pieces (e : J ≃ I) : Piece J ≃ₜ Piece I where
  toFun := fun t => ⟨e t.1,t.2⟩
  invFun := fun t => ⟨e.symm t.1,t.2⟩
  left_inv := by
    rintro ⟨j,t⟩
    change (⟨e.symm (e j),t⟩ : Piece J)=⟨j,t⟩
    rw [e.symm_apply_apply]
  right_inv := by
    rintro ⟨i,t⟩
    change (⟨e (e.symm i),t⟩ : Piece I)=⟨i,t⟩
    rw [e.apply_symm_apply]
  continuous_toFun := by
    apply continuous_sigma
    intro j
    exact continuous_sigmaMk (σ:=fun _ : I => Torus) (i:=e j)
  continuous_invFun := by
    apply continuous_sigma
    intro i
    exact continuous_sigmaMk (σ:=fun _ : J => Torus) (i:=e.symm i)

def exterior (L : FramedTubes X I) (e : J ≃ I) :
    Exterior (relabel L e) ≃ₜ Exterior L :=
  StagedTubeSystem.cutEq (removed_eq L e)

theorem exterior_attach (L : FramedTubes X I) (e : J ≃ I) (b : Port J) :
    exterior L e ((relabel L e).surgeryAttach b)=L.surgeryAttach (ports e b) := by
  apply Subtype.ext
  exact StagedTubeSystem.cutEq_val _ _

def filled (L : FramedTubes X I) (e : J ≃ I) :
    Filled (relabel L e) ≃ₜ Filled L :=
  changeGluingBoth _ _ _ _ (exterior L e) (pieces e) (ports e)
    (exterior_attach L e) (fun _ => rfl)

theorem eq_of_tubes {L M : FramedTubes X I} (h : L.tube=M.tube) : L=M := by
  cases L
  cases M
  cases h
  rfl

end KnotGeometry.TubeRelabel

namespace KnotGeometry.BlueStagedTransport
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open BlueActualDetour BluePreferredSystem
open scoped Topology
set_option maxHeartbeats 6000000

local instance : CompactSpace Sphere3 := by
  have hc := isCompact_range meridionalSphere.continuous
  rw [meridionalSphere.surjective.range_eq] at hc
  exact ⟨hc⟩

abbrev Keep := {i : Components // i≠(.inr 0 : Components)}

def labels : Unit ⊕ Keep ≃ Components where
  toFun := Sum.elim (fun _ => .inr 0) Subtype.val
  invFun := fun i => if h : i=(.inr 0 : Components) then .inl () else .inr ⟨i,h⟩
  left_inv := by
    rintro (u|i)
    · cases u
      simp
    · change (if h : i.val=(.inr 0 : Components) then Sum.inl () else
        Sum.inr (⟨i.val,h⟩ : Keep))=Sum.inr i
      rw [dif_neg i.property]
  right_inv := by
    intro i
    by_cases h : i=(.inr 0 : Components)
    · subst i
      simp
    · change Sum.elim (fun _ : Unit => (.inr 0 : Components)) Subtype.val
        (if h : i=(.inr 0 : Components) then Sum.inl () else
          Sum.inr (⟨i,h⟩ : Keep))=i
      rw [dif_neg h]
      rfl

variable (D : Data)

def rest : FramedTubes Sphere3 Keep where
  tube := fun i => (actual D).tube i.val
  continuous_tube := fun i => (actual D).continuous_tube i.val
  injective_tube := fun i => (actual D).injective_tube i.val
  component_of_eq := fun h => Subtype.ext ((actual D).component_of_eq h)
  interior_open := fun i => (actual D).interior_open i.val

theorem disjoint (i : Keep) (t u : Torus) :
    (upper D).tube () t≠(rest D).tube i u :=
  retained_closed_avoid D i.val i.property u t

def sourcePair := StagedTubeSystem.pair (upper D) (rest D) (disjoint D)

theorem sourcePair_eq : sourcePair D=TubeRelabel.relabel (actual D) labels := by
  apply TubeRelabel.eq_of_tubes
  funext i
  cases i <;> rfl

def sourceHomeo : Filled (sourcePair D) ≃ₜ Filled (actual D) := by
  rw [sourcePair_eq]
  exact TubeRelabel.filled (actual D) labels

def retained : FramedTubes (Filled (upper D)) Keep :=
  StagedTubeSystem.retained (upper D) (rest D) (disjoint D)

theorem retained_exact (i : Keep) (t : Torus) :
    (retained D).tube i t=retainedClass D i.val i.property t := rfl

def staged : Filled (actual D) ≃ₜ Filled (retained D) :=
  (sourceHomeo D).symm.trans
    (StagedTubeSystem.actualStaged (upper D) (rest D) (disjoint D))

def transported (F : Filled (upper D) ≃ₜ Filled (upper D)) :
    FramedTubes (Filled (upper D)) Keep := (retained D).push F

theorem transported_value (F : Filled (upper D) ≃ₜ Filled (upper D))
    (i : Keep) (t : Torus) :
    (transported D F).tube i t=F (retainedClass D i.val i.property t) := rfl

theorem transported_fixed (F : Filled (upper D) ≃ₜ Filled (upper D))
    (i : Keep) (h : ∀ t,F (retainedClass D i.val i.property t)=retainedClass D i.val i.property t) :
    (transported D F).tube i=(retained D).tube i := by
  funext t
  rw [transported_value,retained_exact,h]

def transportedFilling (F : Filled (upper D) ≃ₜ Filled (upper D)) :
    Filled (actual D) ≃ₜ Filled (transported D F) :=
  (staged D).trans ((retained D).filledPush F)

end KnotGeometry.BlueStagedTransport

#print axioms KnotGeometry.TubeRelabel.removed_eq
#print axioms KnotGeometry.TubeRelabel.pieces
#print axioms KnotGeometry.TubeRelabel.filled
#print axioms KnotGeometry.BlueStagedTransport.labels
#print axioms KnotGeometry.BlueStagedTransport.sourcePair_eq
#print axioms KnotGeometry.BlueStagedTransport.sourceHomeo
#print axioms KnotGeometry.BlueStagedTransport.retained_exact
#print axioms KnotGeometry.BlueStagedTransport.staged
#print axioms KnotGeometry.BlueStagedTransport.transported_value
#print axioms KnotGeometry.BlueStagedTransport.transported_fixed
#print axioms KnotGeometry.BlueStagedTransport.transportedFilling
