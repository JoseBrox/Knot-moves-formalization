import KnotGeometry.CoreTubeFilling
import KnotGeometry.DisjointPairFilling

/-! A constant change of the longitudinal phase of a parametrized
framed tube changes only the meridional phase of the filling piece.
The entire cut exterior remains pointwise fixed. -/
noncomputable section
namespace KnotGeometry.FramedTubeLongitudePhase
open Set FramedTubes FramingCoordinates SolidTorusExtension DisjointPairFilling
open scoped Topology
set_option maxHeartbeats 1500000

variable (c : Circle)

def circleTurn : Circle ≃ₜ Circle where
  toFun w := c*w
  invFun w := c⁻¹*w
  left_inv := by intro w; simp [← mul_assoc]
  right_inv := by intro w; simp [← mul_assoc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

def longitudeTurn : Torus ≃ₜ Torus := (Homeomorph.refl Disk).prodCongr (circleTurn c)

theorem longitude_inside : longitudeTurn c '' tubeInterior=tubeInterior := by
  ext t
  constructor
  · rintro ⟨p,hp,rfl⟩; exact hp
  · intro ht
    exact ⟨(longitudeTurn c).symm t,ht,(longitudeTurn c).apply_symm_apply t⟩

variable {X I : Type*} [TopologicalSpace X] (L : FramedTubes X I)

/-- Remove phase c from the old longitude parameter. -/
def normalize : FramedTubes X I where
  tube := fun i => L.tube i ∘ longitudeTurn c⁻¹
  continuous_tube := fun i => (L.continuous_tube i).comp (longitudeTurn c⁻¹).continuous
  injective_tube := fun i => (L.injective_tube i).comp (longitudeTurn c⁻¹).injective
  component_of_eq := fun h => L.component_of_eq h
  interior_open := by
    intro i
    change IsOpen ((L.tube i ∘ longitudeTurn c⁻¹) '' tubeInterior)
    rw [Set.image_comp,longitude_inside]
    exact L.interior_open i

theorem removed_eq : L.removed=(normalize c L).removed := by
  have h (i : I) : L.tube i '' tubeInterior=(normalize c L).tube i '' tubeInterior := by
    change L.tube i '' tubeInterior=(L.tube i ∘ longitudeTurn c⁻¹) '' tubeInterior
    rw [Set.image_comp,longitude_inside]
  unfold FramedTubes.removed
  exact congrArg (fun f : I → Set X => ⋃ i, f i) (funext h)

def exterior : Exterior L ≃ₜ Exterior (normalize c L) := cutEq (removed_eq c L)

def ports : Port I ≃ Port I where
  toFun p := (p.1,c*p.2.1,p.2.2)
  invFun p := (p.1,c⁻¹*p.2.1,p.2.2)
  left_inv := by rintro ⟨i,v,u⟩; simp [← mul_assoc]
  right_inv := by rintro ⟨i,v,u⟩; simp [← mul_assoc]

def diskTurn : Torus ≃ₜ Torus := phaseTorus (fun _ => c) continuous_const

def pieces : Piece I ≃ₜ Piece I where
  toFun p := ⟨p.1,diskTurn c p.2⟩
  invFun p := ⟨p.1,(diskTurn c).symm p.2⟩
  left_inv := by rintro ⟨i,t⟩; simp
  right_inv := by rintro ⟨i,t⟩; simp
  continuous_toFun := by
    apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (σ:=fun _ : I => Torus) (i:=i)).comp (diskTurn c).continuous
  continuous_invFun := by
    apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (σ:=fun _ : I => Torus) (i:=i)).comp (diskTurn c).symm.continuous

theorem exterior_attach (b : Port I) : exterior c L (L.surgeryAttach b)=(normalize c L).surgeryAttach (ports c b) := by
  apply Subtype.ext
  rw [exterior,cutEq_val]
  rcases b with ⟨i,v,u⟩
  change L.tube i (asDisk u,v)=L.tube i (asDisk u,c⁻¹*(c*v))
  simp [← mul_assoc]

theorem piece_attach (b : Port I) : pieces c (pieceInclusion b)=pieceInclusion (ports c b) := by
  rcases b with ⟨i,v,u⟩
  change (⟨i,diskTurn c (asDisk v,u)⟩ : Piece I)=(⟨i,(asDisk (c*v),u)⟩ : Piece I)
  congr 1

def filling : Filled L ≃ₜ Filled (normalize c L) :=
  changeGluingBoth L.surgeryAttach pieceInclusion (normalize c L).surgeryAttach pieceInclusion
    (exterior c L) (pieces c) (ports c) (exterior_attach c L) (piece_attach c)

theorem filling_exterior (x : Exterior L) :
    filling c L (Quot.mk _ (.inl x))=Quot.mk _ (.inl (exterior c L x)) := rfl

#print axioms normalize
#print axioms removed_eq
#print axioms exterior_attach
#print axioms piece_attach
#print axioms filling
#print axioms filling_exterior
end KnotGeometry.FramedTubeLongitudePhase
