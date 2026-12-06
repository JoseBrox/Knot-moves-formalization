import KnotGeometry.RedCellDegree
import KnotGeometry.RedPerimeterDegree
import KnotGeometry.ActualSourceFraming
import KnotGeometry.RelativeFramingTransport

/-! Discharge the independent reciprocal phase input of the actual
source and checker framing construction, without assuming linking
symmetry or a preferred longitude theorem. -/
noncomputable section
namespace KnotGeometry.ActualReciprocalDegree
open GlobalFraming ActualSourceFraming SourceCheckerMatch RelativeFramingTransport

theorem reciprocal :
    ∃ a : Circle → ℝ, Continuous a ∧
      ∀ w, RedPerimeterDegree.redCharacter w=w*unitExp (a w) :=
  RedPerimeterDegree.reciprocal_from_outer RedCellDegree.actual_outer_change

theorem source_core_phase :
    ∃ a : Circle → ℝ, Continuous a ∧
      ∀ w, CompactBlackCharacter.extended (redPoint w)=w*unitExp (a w) :=
  reciprocal

/-- On the specific checker match, the actual surviving tube can be
normalized and the transported character has exponent -1. This is
a character on the actual relative cut-and-filled complement. -/
theorem actual_checker_framing (N : Match) :
    ∃ (D : Data N.R) (l : ℤ),
      Nonempty (BoundaryCharacter (normalizedCharacter D ∘ normalizedBoundary D l) 1 0) ∧
      ∃ G : RelativeComplement (replacement N) N.M.correction (replacement_seam N)
        (U D) (red_avoids D) → Circle,
        Continuous G ∧ Nonempty (BoundaryCharacter
          (G ∘ relativeBoundary (replacement N) N.M.correction (replacement_seam N)
            (U D) (red_avoids D) (normalizedBoundary D l)) 1 (-1)) := by
  obtain ⟨D⟩ := data_exists N.R N.inside
  obtain ⟨a,ha,h⟩ := source_core_phase
  obtain ⟨l,⟨cr⟩,⟨cb⟩,⟨cd⟩⟩ := normalized_inputs D a ha h
  exact ⟨D,l,⟨cb⟩,checker_transport N (U D) (red_avoids D)
    (normalizedCharacter D) (normalizedCharacter_continuous D)
    (normalizedBoundary D l) cr cb cd⟩

#print axioms reciprocal
#print axioms source_core_phase
#print axioms actual_checker_framing
end KnotGeometry.ActualReciprocalDegree
