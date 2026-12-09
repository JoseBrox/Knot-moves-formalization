import KnotGeometry.PolarCollar
import KnotGeometry.FramingOrientation

/-! A boundary isotopy to a diagonal sign map gives an actual extension
 over both the original and the surgery solid torus. This uses isotopy
 data, not merely equality of the angular degrees. -/
noncomputable section
namespace KnotGeometry.PeripheralBoundaryExtension
open Set FramingCoordinates FramingOrientation PolarCollar

def swapHomeo : Boundary ≃ₜ Boundary := Homeomorph.prodComm _ _

def circleSign (s : Bool) : Circle ≃ₜ Circle :=
  if s then SolidTorusExtension.conjugateCircle else Homeomorph.refl _
def diskSign (s : Bool) : Disk ≃ₜ Disk := if s then diskReverse else Homeomorph.refl _

theorem sign_boundary (s : Bool) (b : Circle) : diskSign s (asDisk b)=asDisk (circleSign s b) := by
  cases s <;> rfl

def diagonal (a e : Bool) : Boundary ≃ₜ Boundary := (circleSign a).prodCongr (circleSign e)
def diagonalTube (a e : Bool) : Torus ≃ₜ Torus := (diskSign a).prodCongr (circleSign e)

theorem diagonal_boundary (a e : Bool) (b : Boundary) :
    diagonalTube a e (fillingInclusion b)=fillingInclusion (diagonal a e b) :=
  Prod.ext (sign_boundary a b.1) rfl

/-- The two signs are independent; equal signs are required only for
 the orientation-compatible comparison of equal nonzero coefficients. -/
def Extendible (F : Boundary ≃ₜ Boundary) : Prop :=
  ∃ H : Torus ≃ₜ Torus, ∀ b,H (fillingInclusion b)=fillingInclusion (F b)

structure DiagonalIsotopy (F : Boundary ≃ₜ Boundary) where
  a : Bool
  e : Bool
  motion : I → Boundary ≃ₜ Boundary
  joint : Continuous (fun q : I × Boundary => motion q.1 q.2)
  start : ∀ b,motion ⟨0,by norm_num⟩ b=diagonal a e b
  finish : ∀ b,motion ⟨1,by norm_num⟩ b=F b

variable {F : Boundary ≃ₜ Boundary}

def extension (D : DiagonalIsotopy F) : Torus ≃ₜ Torus := by
  let M (t : I) := (diagonal D.a D.e).symm.trans (D.motion t)
  have hM : Continuous (fun q : I × Boundary => M q.1 q.2) :=
    D.joint.comp (continuous_fst.prodMk ((diagonal D.a D.e).symm.continuous.comp continuous_snd))
  have h0 (b : Boundary) : M ⟨0,by norm_num⟩ b=b := by
    change D.motion ⟨0,by norm_num⟩ ((diagonal D.a D.e).symm b)=b
    rw [D.start,Homeomorph.apply_symm_apply]
  exact (diagonalTube D.a D.e).trans (PolarCollar.extend (1/2) (by norm_num) (by norm_num) M hM h0)

theorem extension_boundary (D : DiagonalIsotopy F) (b : Boundary) :
    extension D (fillingInclusion b)=fillingInclusion (F b) := by
  unfold extension
  simp only [Homeomorph.trans_apply]
  rw [diagonal_boundary,PolarCollar.extend_boundary]
  congr 1
  change D.motion ⟨1,by norm_num⟩ ((diagonal D.a D.e).symm (diagonal D.a D.e b))=F b
  rw [Homeomorph.symm_apply_apply,D.finish]

def swapped (F : Boundary ≃ₜ Boundary) : Boundary ≃ₜ Boundary := (swapHomeo.trans F).trans swapHomeo

def swappedIsotopy (D : DiagonalIsotopy F) : DiagonalIsotopy (swapped F) where
  a := D.e
  e := D.a
  motion := fun t => swapped (D.motion t)
  joint := swapHomeo.continuous.comp (D.joint.comp (continuous_fst.prodMk (swapHomeo.continuous.comp continuous_snd)))
  start := by
    intro b
    change swapHomeo (D.motion ⟨0,by norm_num⟩ (swapHomeo b))=diagonal D.e D.a b
    rw [D.start]
    rfl
  finish := by
    intro b
    change swapHomeo (D.motion ⟨1,by norm_num⟩ (swapHomeo b))=swapHomeo (F (swapHomeo b))
    rw [D.finish]

theorem both_extend (D : DiagonalIsotopy F) : Extendible F ∧ Extendible (swapped F) :=
  ⟨⟨extension D,extension_boundary D⟩,⟨extension (swappedIsotopy D),extension_boundary (swappedIsotopy D)⟩⟩

#print axioms diagonal_boundary
#print axioms extension
#print axioms extension_boundary
#print axioms swappedIsotopy
#print axioms both_extend
end KnotGeometry.PeripheralBoundaryExtension
