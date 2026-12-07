import KnotGeometry.AnnularDegreeGrid
import KnotGeometry.RectangleShrink
import KnotGeometry.SquarePhaseDegree

/-! A punctured vertex-centered annular cell can be shrunk to any
sufficiently small square about its unique puncture, retaining its
actual character and its oriented circulation. -/
noncomputable section
namespace KnotGeometry.AnnularCellShrink
open Set PolygonCycle BoundaryDegree GlobalFraming PuncturedGridDegree
open MixedCurtain CurtainCells AnnularDegreeGrid PerimeterHomotopy
open SquarePhaseDegree
open scoped Topology
set_option maxHeartbeats 1500000

 def unitCell : RectangleShrink.Cell := ⟨0,1,0,1,(1/2,1/2),by norm_num,by norm_num,by norm_num,by norm_num⟩

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Model X n)
variable (F : ↥(A.forbiddenᶜ) → Circle) (hF : Continuous F)
variable (i : ℕ)

def paramX (p : RectangleShrink.Punctured unitCell) : Interval := ⟨p.val.1,p.property.1.1,p.property.1.2.1⟩
def paramY (p : RectangleShrink.Punctured unitCell) : Interval := ⟨p.val.2,p.property.1.2.2.1,p.property.1.2.2.2⟩

def cellPoint (p : RectangleShrink.Punctured unitCell) : ↥(A.forbiddenᶜ) :=
  ⟨cell A i (paramX p) (paramY p),by
    intro h
    obtain ⟨_,hs,ht⟩ := (cell_hit A i _ _).mp h
    apply p.property.2
    exact Prod.ext (congrArg Subtype.val hs) (congrArg Subtype.val ht)⟩

theorem cellPoint_continuous : Continuous (cellPoint A i) :=
  ((cell_continuous A i).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).subtype_mk _

def smallXY (S : RectangleShrink.Size unitCell) (p : Perimeter) : ℝ × ℝ :=
  (1/2+S.δ*p.val.1,1/2+S.δ*p.val.2)

theorem smallXY_continuous (S : RectangleShrink.Size unitCell) : Continuous (smallXY S) := by
  unfold smallXY
  fun_prop

theorem smallXY_inside (S : RectangleShrink.Size unitCell) (p : Perimeter) :
    RectangleShrink.inside unitCell (smallXY S p) := by
  obtain ⟨hx,hy⟩ := bound p
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hδ : S.δ≤1/2 := by have h := S.left; change (0:ℝ)≤1/2-S.δ at h; linarith
  change 0≤1/2+S.δ*p.val.1 ∧ 1/2+S.δ*p.val.1≤1 ∧ 0≤1/2+S.δ*p.val.2 ∧ 1/2+S.δ*p.val.2≤1
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤p.val.1+1 by linarith)]
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤1-p.val.1 by linarith)]
  constructor
  · nlinarith [mul_nonneg S.pos.le (show 0≤p.val.2+1 by linarith)]
  · nlinarith [mul_nonneg S.pos.le (show 0≤1-p.val.2 by linarith)]

theorem smallXY_ne (S : RectangleShrink.Size unitCell) (p : Perimeter) : smallXY S p≠unitCell.center := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change 1/2+S.δ*p.val.1=1/2 at hx
  change 1/2+S.δ*p.val.2=1/2 at hy
  have h₁ : p.val.1=0 := (mul_eq_zero.mp (show S.δ*p.val.1=0 by linarith)).resolve_left S.pos.ne'
  have h₂ : p.val.2=0 := (mul_eq_zero.mp (show S.δ*p.val.2=0 by linarith)).resolve_left S.pos.ne'
  have hp := (square_mem p.val).mp p.property
  rw [h₁,h₂] at hp
  norm_num at hp

def centered (S : RectangleShrink.Size unitCell) (p : Perimeter) : RectangleShrink.Punctured unitCell :=
  ⟨smallXY S p,smallXY_inside S p,smallXY_ne S p⟩

def smallCharacter (S : RectangleShrink.Size unitCell) : Perimeter → Circle := F ∘ cellPoint A i ∘ centered S

include hF in
theorem smallCharacter_continuous (S : RectangleShrink.Size unitCell) : Continuous (smallCharacter A F i S) :=
  hF.comp ((cellPoint_continuous A i).comp ((smallXY_continuous S).subtype_mk _))

/-- The circulation of the actual cell equals that of the small square.
Its right edge is the next actual cell's vertical edge, including the
cyclic seam. -/
theorem shrink_circulation (hi' : i<n+1) (S : RectangleShrink.Size unitCell) :
    circulation (grid A F hF) i 0=changeAngle (smallCharacter A F i S) (smallCharacter_continuous A F hF i S) := by
  let C := F ∘ cellPoint A i
  have hC : Continuous C := hF.comp (cellPoint_continuous A i)
  let L := RectangleShrink.homotopy unitCell S C hC
  have hb (t : Interval) : atTime L.bottom lo t=F (horizontal A i 0 t) := by
    apply congrArg F
    apply Subtype.ext
    have he : (RectangleShrink.bottom unitCell S (lo,t)).val=(t.val,0) := by
      rw [RectangleShrink.bottom_initial]; simp [unitCell,GraphDisks.mix]
    change cell A i (paramX (RectangleShrink.bottom unitCell S (lo,t))) (paramY (RectangleShrink.bottom unitCell S (lo,t)))=cell A i t lo
    rw [show paramX (RectangleShrink.bottom unitCell S (lo,t))=t from Subtype.ext (congrArg Prod.fst he),
      show paramY (RectangleShrink.bottom unitCell S (lo,t))=lo from Subtype.ext (congrArg Prod.snd he)]
  have hr (t : Interval) : atTime L.right lo t=F (vertical A (i+1) t) := by
    apply congrArg F
    apply Subtype.ext
    have he := RectangleShrink.right_initial unitCell S t
    have he' : (RectangleShrink.right unitCell S (lo,t)).val=(1,t.val) := by
      rw [he]; simp [unitCell,GraphDisks.mix]
    change cell A i (paramX (RectangleShrink.right unitCell S (lo,t))) (paramY (RectangleShrink.right unitCell S (lo,t)))=cell A (i+1) lo t
    rw [show paramX (RectangleShrink.right unitCell S (lo,t))=hi from Subtype.ext (congrArg Prod.fst he'),
      show paramY (RectangleShrink.right unitCell S (lo,t))=t from Subtype.ext (congrArg Prod.snd he')]
    exact cell_join A i hi' t
  have ht (t : Interval) : atTime L.top lo t=F (horizontal A i 1 t) := by
    apply congrArg F
    apply Subtype.ext
    have he : (RectangleShrink.top unitCell S (lo,t)).val=(t.val,1) := by
      rw [RectangleShrink.top_initial]; simp [unitCell,GraphDisks.mix]
    change cell A i (paramX (RectangleShrink.top unitCell S (lo,t))) (paramY (RectangleShrink.top unitCell S (lo,t)))=cell A i t hi
    rw [show paramX (RectangleShrink.top unitCell S (lo,t))=t from Subtype.ext (congrArg Prod.fst he),
      show paramY (RectangleShrink.top unitCell S (lo,t))=hi from Subtype.ext (congrArg Prod.snd he)]
  have hl (t : Interval) : atTime L.left lo t=F (vertical A i t) := by
    apply congrArg F
    apply Subtype.ext
    have he : (RectangleShrink.left unitCell S (lo,t)).val=(0,t.val) := by
      rw [RectangleShrink.left_initial]; simp [unitCell,GraphDisks.mix]
    change cell A i (paramX (RectangleShrink.left unitCell S (lo,t))) (paramY (RectangleShrink.left unitCell S (lo,t)))=cell A i lo t
    rw [show paramX (RectangleShrink.left unitCell S (lo,t))=lo from Subtype.ext (congrArg Prod.fst he),
      show paramY (RectangleShrink.left unitCell S (lo,t))=t from Subtype.ext (congrArg Prod.snd he)]
  have hB (t : Interval) : atTime L.bottom hi t=smallCharacter A F i S (SquarePhaseDegree.bottom t) := by
    apply congrArg C
    apply Subtype.ext
    rw [RectangleShrink.bottom_final]
    apply Prod.ext <;> change _ = _ <;> simp only [unitCell,centered,smallXY,SquarePhaseDegree.bottom] <;> (try simp only [GraphDisks.mix,linear]) <;> ring
  have hR (t : Interval) : atTime L.right hi t=smallCharacter A F i S (SquarePhaseDegree.right t) := by
    apply congrArg C
    apply Subtype.ext
    rw [RectangleShrink.right_final]
    apply Prod.ext <;> change _ = _ <;> simp only [unitCell,centered,smallXY,SquarePhaseDegree.right] <;> (try simp only [GraphDisks.mix,linear]) <;> ring
  have hT (t : Interval) : atTime L.top hi t=smallCharacter A F i S (SquarePhaseDegree.top t) := by
    apply congrArg C
    apply Subtype.ext
    rw [RectangleShrink.top_final]
    apply Prod.ext <;> change _ = _ <;> simp only [unitCell,centered,smallXY,SquarePhaseDegree.top] <;> (try simp only [GraphDisks.mix,linear]) <;> ring
  have hL (t : Interval) : atTime L.left hi t=smallCharacter A F i S (SquarePhaseDegree.left t) := by
    apply congrArg C
    apply Subtype.ext
    rw [RectangleShrink.left_final]
    apply Prod.ext <;> change _ = _ <;> simp only [unitCell,centered,smallXY,SquarePhaseDegree.left] <;> (try simp only [GraphDisks.mix,linear]) <;> ring
  have hstart : loopChange (loopAt L lo)=circulation (grid A F hF) i 0 := by
    change phaseChange (atTime L.bottom lo) _+phaseChange (atTime L.right lo) _-
      phaseChange (atTime L.top lo) _-phaseChange (atTime L.left lo) _=
      phaseChange (F ∘ horizontal A i 0) _+phaseChange (F ∘ vertical A (i+1)) _-
      phaseChange (F ∘ horizontal A i 1) _-phaseChange (F ∘ vertical A i) _
    rw [phaseChange_congr _ (hF.comp (horizontal_continuous A i 0)) hb,phaseChange_congr _ (hF.comp (vertical_continuous A (i+1))) hr,phaseChange_congr _ (hF.comp (horizontal_continuous A i 1)) ht,phaseChange_congr _ (hF.comp (vertical_continuous A i)) hl]
  have hend : loopChange (loopAt L hi)=changeAngle (smallCharacter A F i S) (smallCharacter_continuous A F hF i S) := by
    change phaseChange (atTime L.bottom hi) _+phaseChange (atTime L.right hi) _-
      phaseChange (atTime L.top hi) _-phaseChange (atTime L.left hi) _=
      phaseChange (smallCharacter A F i S ∘ SquarePhaseDegree.bottom) _+
      phaseChange (smallCharacter A F i S ∘ SquarePhaseDegree.right) _-
      phaseChange (smallCharacter A F i S ∘ SquarePhaseDegree.top) _-
      phaseChange (smallCharacter A F i S ∘ SquarePhaseDegree.left) _
    rw [phaseChange_congr _ ((smallCharacter_continuous A F hF i S).comp bottom_continuous) hB,phaseChange_congr _ ((smallCharacter_continuous A F hF i S).comp right_continuous) hR,phaseChange_congr _ ((smallCharacter_continuous A F hF i S).comp top_continuous) hT,phaseChange_congr _ ((smallCharacter_continuous A F hF i S).comp left_continuous) hL]
  rw [← hstart,← hend]
  exact (loop_homotopy L).symm

#print axioms cellPoint_continuous
#print axioms smallXY_inside
#print axioms smallXY_ne
#print axioms shrink_circulation
end KnotGeometry.AnnularCellShrink
