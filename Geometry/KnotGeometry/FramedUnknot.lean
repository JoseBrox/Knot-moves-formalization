import KnotGeometry.FramedFilling
import Mathlib.Tactic

/-!
The actual standard unknot tube, its negative framing, and its surgery
space. Here the ambient sphere is represented by the boundary of the
bidisk; radialHomeo identifies it with the unit sphere. All the gluing
maps are on actual spaces. This is a topological filling result, not a
smooth atlas or a numerical framing theorem for arbitrary links.
-/

noncomputable section

open Set ComplexConjugate

namespace KnotGeometry

section TwoSided

variable {E E' V V' B B' : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace V] [TopologicalSpace V']

def sumMap (F : E ≃ₜ E') (G : V ≃ₜ V') : E ⊕ V → E' ⊕ V' :=
  Sum.elim (fun x => .inl (F x)) (fun y => .inr (G y))

theorem continuous_sumMap (F : E ≃ₜ E') (G : V ≃ₜ V') :
    Continuous (sumMap F G) :=
  continuous_sum_dom.mpr ⟨continuous_inl.comp F.continuous,continuous_inr.comp G.continuous⟩

def gluingMapBoth (e : B → E) (j : B → V) (e' : B' → E') (j' : B' → V')
    (F : E ≃ₜ E') (G : V ≃ₜ V') (H : B ≃ B')
    (he : ∀ b, F (e b) = e' (H b)) (hj : ∀ b, G (j b) = j' (H b)) :
    Glued e j → Glued e' j' :=
  Quot.lift (fun x => Quot.mk _ (sumMap F G x)) (by
    intro x y h
    cases h with
    | join b =>
      change Quot.mk (Seam e' j') (.inl (F (e b))) =
        Quot.mk (Seam e' j') (.inr (G (j b)))
      rw [he,hj]
      exact Quot.sound (Seam.join (H b)))

theorem continuous_gluingMapBoth (e : B → E) (j : B → V)
    (e' : B' → E') (j' : B' → V')
    (F : E ≃ₜ E') (G : V ≃ₜ V') (H : B ≃ B')
    (he : ∀ b, F (e b) = e' (H b)) (hj : ∀ b, G (j b) = j' (H b)) :
    Continuous (gluingMapBoth e j e' j' F G H he hj) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sumMap F G))

/-- Reparametrizing both pieces and the seams gives the actual quotient
homeomorphism. The seam index needs only a bijection. -/
def changeGluingBoth (e : B → E) (j : B → V) (e' : B' → E') (j' : B' → V')
    (F : E ≃ₜ E') (G : V ≃ₜ V') (H : B ≃ B')
    (he : ∀ b, F (e b) = e' (H b)) (hj : ∀ b, G (j b) = j' (H b)) :
    Glued e j ≃ₜ Glued e' j' := by
  have he' : ∀ b, F.symm (e' b) = e (H.symm b) := by
    intro b
    have hh := he (H.symm b)
    rw [H.apply_symm_apply] at hh
    rw [← hh,F.symm_apply_apply]
  have hj' : ∀ b, G.symm (j' b) = j (H.symm b) := by
    intro b
    have hh := hj (H.symm b)
    rw [H.apply_symm_apply] at hh
    rw [← hh,G.symm_apply_apply]
  refine ⟨⟨gluingMapBoth e j e' j' F G H he hj,
    gluingMapBoth e' j' e j F.symm G.symm H.symm he' hj',?_,?_⟩,
    continuous_gluingMapBoth e j e' j' F G H he hj,
    continuous_gluingMapBoth e' j' e j F.symm G.symm H.symm he' hj'⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [gluingMapBoth,sumMap]
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [gluingMapBoth,sumMap]

end TwoSided

namespace FramedUnknot

open FramedTubes

theorem norm_le_one (p : BidiskBoundary) :
    ‖p.val.1‖ ≤ 1 ∧ ‖p.val.2‖ ≤ 1 := by
  have h := p.property
  change max ‖p.val.1‖ ‖p.val.2‖ = 1 at h
  exact ⟨(le_max_left _ _).trans h.le,(le_max_right _ _).trans h.le⟩

def tubeMap (t : Torus) : BidiskBoundary := rightEmbedding (twist t)

theorem tubeMap_interior :
    tubeMap '' tubeInterior = {p : BidiskBoundary | ‖p.val.2‖ < 1} := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    change ‖conj (t.2 : ℂ) * (t.1 : ℂ)‖ < 1
    rw [norm_mul,Complex.norm_conj,circleNorm,one_mul]
    exact ht
  · intro hp
    change ‖p.val.2‖ < 1 at hp
    have hm := p.property
    change max ‖p.val.1‖ ‖p.val.2‖ = 1 at hm
    have h₁ : ‖p.val.1‖ = 1 := by
      rcases le_total ‖p.val.1‖ ‖p.val.2‖ with h | h
      · rw [max_eq_right h] at hm
        linarith
      · rwa [max_eq_left h] at hm
    let t : Torus := (diskOf p.val.2 hp.le,circleOf p.val.1 h₁)
    refine ⟨twist.symm t,?_,?_⟩
    · change ‖(t.2 : ℂ) * (t.1 : ℂ)‖ < 1
      rw [norm_mul,circleNorm,one_mul]
      exact hp
    · change rightEmbedding (twist (twist.symm t)) = p
      rw [twist.apply_symm_apply]
      apply Subtype.ext
      rfl

/-- The tube of the coordinate unknot has normal coordinate
(z,w) ↦ (w,conj(w)z). Its framed longitude rotates the disk once
negatively relative to the product longitude. -/
def minusTube : FramedTubes BidiskBoundary Unit where
  tube := fun _ => tubeMap
  continuous_tube := fun _ => continuous_rightEmbedding.comp twist.continuous
  injective_tube := fun _ => rightEmbedding_injective.comp twist.injective
  component_of_eq := fun {_ _ _ _} _ => Subsingleton.elim _ _
  interior_open := by
    intro i
    change IsOpen (tubeMap '' tubeInterior)
    rw [tubeMap_interior]
    exact isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const

theorem minusTube_coordinates (t : Torus) :
    (minusTube.tube () t).val = ((t.2 : ℂ),conj (t.2 : ℂ) * (t.1 : ℂ)) :=
  rfl

theorem minusTube_removed (p : BidiskBoundary) :
    p ∈ minusTube.removed ↔ ‖p.val.2‖ < 1 := by
  rw [mem_removed]
  constructor
  · rintro ⟨i,t,ht,h⟩
    cases i
    have hh : p ∈ tubeMap '' tubeInterior := ⟨t,ht,h⟩
    rw [tubeMap_interior] at hh
    exact hh
  · intro h
    have hh : p ∈ tubeMap '' tubeInterior := by
      rw [tubeMap_interior]
      exact h
    obtain ⟨t,ht,he⟩ := hh
    exact ⟨(),t,ht,he⟩

theorem exterior_norm (p : Exterior minusTube) : ‖p.val.val.2‖ = 1 :=
  le_antisymm (norm_le_one p.val).2
    (le_of_not_gt (fun h => p.property ((minusTube_removed p.val).mpr h)))

def exteriorCoord (p : Exterior minusTube) : Torus :=
  (diskOf p.val.val.1 (norm_le_one p.val).1,
   circleOf p.val.val.2 (exterior_norm p))

def exteriorFrom (t : Torus) : Exterior minusTube :=
  ⟨leftEmbedding t,by
    intro h
    have hh := (minusTube_removed _).mp h
    change ‖(t.2 : ℂ)‖ < 1 at hh
    rw [circleNorm] at hh
    exact (lt_irrefl _ hh)⟩

def exteriorHomeo : Exterior minusTube ≃ₜ Torus where
  toFun := exteriorCoord
  invFun := exteriorFrom
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro t
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  continuous_toFun := by
    exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := continuous_leftEmbedding.subtype_mk _

/-- Reflection of the meridional disk, then the positive disk twist. -/
def reflection : Torus ≃ₜ Torus where
  toFun := fun t => (diskOf (conj (t.1 : ℂ)) (by
    rw [Complex.norm_conj]; exact diskNorm t.1),t.2)
  invFun := fun t => (diskOf (conj (t.1 : ℂ)) (by
    rw [Complex.norm_conj]; exact diskNorm t.1),t.2)
  left_inv := by
    intro t
    apply Prod.ext
    · apply Subtype.ext
      simp [diskOf]
    · rfl
  right_inv := by
    intro t
    apply Prod.ext
    · apply Subtype.ext
      simp [diskOf]
    · rfl
  continuous_toFun :=
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd
  continuous_invFun :=
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd

def fillingReparam : Torus ≃ₜ Torus := reflection.trans twist.symm

def boundaryReparam (b : Boundary) : Boundary :=
  (circleOf ((b.2 : ℂ) * conj (b.1 : ℂ)) (by
    rw [norm_mul,Complex.norm_conj,circleNorm,circleNorm,one_mul]),b.2)

theorem boundaryReparam_involutive (b : Boundary) :
    boundaryReparam (boundaryReparam b) = b := by
  apply Prod.ext
  · apply Subtype.ext
    change (b.2 : ℂ) * conj ((b.2 : ℂ) * conj (b.1 : ℂ)) = (b.1 : ℂ)
    rw [map_mul,Complex.conj_conj]
    rw [← mul_assoc,unit_mul_conj,one_mul]
  · rfl

def portReparam : Port Unit ≃ Boundary where
  toFun := fun b => boundaryReparam b.2
  invFun := fun b => ((),boundaryReparam b)
  left_inv := by intro b; exact Prod.ext (Subsingleton.elim _ _) (boundaryReparam_involutive _)
  right_inv := boundaryReparam_involutive

def pieceHomeo : Piece Unit ≃ₜ Torus where
  toFun := fun t => t.2
  invFun := fun t => ⟨(),t⟩
  left_inv := by rintro ⟨⟨⟩,t⟩; rfl
  right_inv := by intro t; rfl
  continuous_toFun := continuous_sigma (fun _ => continuous_id)
  continuous_invFun := by
    change Continuous (@Sigma.mk Unit (fun _ => Torus) ())
    exact continuous_sigmaMk

theorem outside_boundary (b : Port Unit) :
    (exteriorHomeo.trans twist.symm) (minusTube.surgeryAttach b) =
      meridional (portReparam b) := by
  apply Prod.ext
  · apply Subtype.ext
    change (conj (b.2.1 : ℂ) * (b.2.2 : ℂ)) * (b.2.1 : ℂ) = (b.2.2 : ℂ)
    calc
      _ = (conj (b.2.1 : ℂ) * (b.2.1 : ℂ)) * (b.2.2 : ℂ) := by ring
      _ = _ := by rw [unit_conj_mul,one_mul]
  · apply Subtype.ext
    change conj (b.2.1 : ℂ) * (b.2.2 : ℂ) = (b.2.2 : ℂ) * conj (b.2.1 : ℂ)
    exact mul_comm _ _

theorem inside_boundary (b : Port Unit) :
    (pieceHomeo.trans fillingReparam) (pieceInclusion b) =
      fillingInclusion (portReparam b) := by
  rcases b with ⟨i,v,u⟩
  cases i
  apply Prod.ext
  · apply Subtype.ext
    change (u : ℂ) * conj (v : ℂ) = (u : ℂ) * conj (v : ℂ)
    rfl
  · rfl

/-- The actual tube surgery, not a separate formal slope quotient, is
homeomorphic to the meridional filling. -/
def minusTubeFilling : Filled minusTube ≃ₜ Filling meridional :=
  changeGluingBoth _ _ _ _ (exteriorHomeo.trans twist.symm)
    (pieceHomeo.trans fillingReparam) portReparam outside_boundary inside_boundary

/-- Surgery on this explicitly parametrized negatively twisted standard
unknot in the actual unit sphere yields a space homeomorphic to that
sphere. The result is not yet a smooth diffeomorphism theorem. -/
def minusUnknotSphere : Filled (minusTube.push radialHomeo) ≃ₜ Sphere3 :=
  (minusTube.filledPush radialHomeo).symm.trans
    (minusTubeFilling.trans meridionalSphere)

#print axioms changeGluingBoth
#print axioms minusTube
#print axioms minusTube_coordinates
#print axioms exteriorHomeo
#print axioms minusTubeFilling
#print axioms minusUnknotSphere

end FramedUnknot
end KnotGeometry
