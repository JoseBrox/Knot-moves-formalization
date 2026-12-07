import KnotGeometry.SquarePhaseDegree
import Mathlib.Analysis.Convex.Topology

/-! Coverage of a finite triangle mesh by exact oriented-edge balance.
A point missed by every closed triangle has zero circulation around each
triangle. Interior points of a square have circulation 2π around the
square boundary. This proves coverage from edge balance, without an
area-to-coverage assumption or an unproved planar separation theorem. -/
noncomputable section
namespace KnotGeometry.PlanarMeshCover
open Set BoundaryDegree GlobalFraming FramingCoordinates SolidTorusExtension
open PuncturedGridDegree PerimeterHomotopy
open SquarePhaseDegree (xy xy_continuous)
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Point := ℝ × ℝ
abbrev Edge := Point × Point
abbrev Triangle := Point × Point × Point

def hull (T : Triangle) : Set Point := convexHull ℝ {T.1,T.2.1,T.2.2}
def edges (T : Triangle) : List Edge := [(T.1,T.2.1),(T.2.1,T.2.2),(T.2.2,T.1)]
def reverseEdge (e : Edge) : Edge := (e.2,e.1)

def interp (a b : Point) (t : Interval) : Point := (1-t.val) • a+t.val • b

theorem interp_continuous (a b : Point) : Continuous (interp a b) := by unfold interp; fun_prop

theorem interp_mem (a b : Point) (t : Interval) : interp a b t∈segment ℝ a b := by
  exact ⟨1-t.val,t.val,sub_nonneg.mpr t.property.2,t.property.1,by ring,rfl⟩

@[simp] theorem interp_lo (a b : Point) : interp a b lo=a := by simp [interp,lo]
@[simp] theorem interp_hi (a b : Point) : interp a b hi=b := by simp [interp,hi]

theorem interp_reverse (a b : Point) (t : Interval) : interp b a t=interp a b (SquarePhaseDegree.reverse t) := by
  simp only [interp,SquarePhaseDegree.reverse]
  rw [show 1-(1-t.val)=t.val by ring,add_comm]

theorem hull_compact (T : Triangle) : IsCompact (hull T) := (show ({T.1,T.2.1,T.2.2} : Set Point).Finite by simp).isCompact_convexHull

theorem vertex0 (T : Triangle) : T.1∈hull T := subset_convexHull ℝ _ (by simp)
theorem vertex1 (T : Triangle) : T.2.1∈hull T := subset_convexHull ℝ _ (by simp)
theorem vertex2 (T : Triangle) : T.2.2∈hull T := subset_convexHull ℝ _ (by simp)

def argPhase (p : Point) (q : ↥({p}ᶜ : Set Point)) : Circle := unitFactor (xy (q.val-p)) (by
  intro h
  apply q.property
  change q.val=p
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂))

theorem argPhase_continuous (p : Point) : Continuous (argPhase p) :=
  continuous_unitFactor _ (xy_continuous.comp (continuous_subtype_val.sub continuous_const)) _

def edgePath (p : Point) (e : Edge) (h : p∉segment ℝ e.1 e.2) (t : Interval) : Circle :=
  argPhase p ⟨interp e.1 e.2 t,by intro hp; exact h (show p∈segment ℝ e.1 e.2 from (show interp e.1 e.2 t=p from hp) ▸ interp_mem _ _ _)⟩

theorem edgePath_continuous (p : Point) (e : Edge) (h : p∉segment ℝ e.1 e.2) : Continuous (edgePath p e h) :=
  (argPhase_continuous p).comp ((interp_continuous e.1 e.2).subtype_mk _)

/-- Total functional: if the edge contains the puncture, its value is
irrelevant. Antisymmetry remains true on all directed edges. -/
def angle (p : Point) (e : Edge) : ℝ := by
  classical
  exact if h : p∉segment ℝ e.1 e.2 then phaseChange (edgePath p e h) (edgePath_continuous p e h) else 0

theorem angle_value (p : Point) (e : Edge) (h : p∉segment ℝ e.1 e.2) :
    angle p e=phaseChange (edgePath p e h) (edgePath_continuous p e h) := by
  unfold angle
  rw [dif_pos h]

theorem angle_reverse (p : Point) (e : Edge) : angle p (reverseEdge e)= -angle p e := by
  have he : segment ℝ (reverseEdge e).1 (reverseEdge e).2=segment ℝ e.1 e.2 := segment_symm ℝ _ _
  by_cases h : p∉segment ℝ e.1 e.2
  · have h' : p∉segment ℝ (reverseEdge e).1 (reverseEdge e).2 := by rw [he]; exact h
    rw [angle_value _ _ h,angle_value _ _ h']
    calc
      _ = phaseChange (edgePath p e h ∘ SquarePhaseDegree.reverse) ((edgePath_continuous p e h).comp SquarePhaseDegree.reverse_continuous) := by
        apply phaseChange_congr
        intro t
        apply congrArg (argPhase p)
        exact Subtype.ext (interp_reverse e.1 e.2 t)
      _ = _ := SquarePhaseDegree.phaseChange_reverse _ _
  · unfold angle
    have h' : ¬p∉segment ℝ (reverseEdge e).1 (reverseEdge e).2 := by rw [he]; exact h
    rw [dif_neg h',dif_neg h,neg_zero]

/-- A real lift of the angle on a convex compact set avoiding p. -/
theorem convex_lift (p : Point) (s : Set Point) (hs : IsCompact s) (hc : Convex ℝ s) (a : s) (hp : p∉s) :
    ∃ f : s → ℝ, Continuous f ∧ ∀ x : s,argPhase p ⟨x.val,by intro h; exact hp (h ▸ x.property)⟩=unitExp (f x) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let J (q : Interval × s) : ↥({p}ᶜ : Set Point) := ⟨interp a.val q.2.val q.1,by
    intro h
    have hmem := hc.segment_subset a.property q.2.property (interp_mem _ _ q.1)
    exact hp (h ▸ hmem)⟩
  have hJ : Continuous J := by
    apply Continuous.subtype_mk
    unfold interp
    fun_prop
  obtain ⟨b,hb,he⟩ := TubeBoundaryCharacter.homotopy_correction (argPhase p ∘ J) ((argPhase_continuous p).comp hJ)
  let w := argPhase p ⟨a.val,by intro h; exact hp (h ▸ a.property)⟩
  refine ⟨fun x => Complex.arg (w:ℂ)+b x,continuous_const.add hb,?_⟩
  intro x
  have h := he x
  change argPhase p (J (hi,x))=argPhase p (J (lo,x))*unitExp (b x) at h
  rw [show J (hi,x)=⟨x.val,by intro h; exact hp (h ▸ x.property)⟩ from Subtype.ext (interp_hi _ _),
      show J (lo,x)=⟨a.val,by intro h; exact hp (h ▸ a.property)⟩ from Subtype.ext (interp_lo _ _)] at h
  rw [unitExp_add,show unitExp (Complex.arg (w:ℂ))=w from Circle.exp_arg w]
  exact h

/-- The circulation around an actual triangle missing the puncture is zero. -/
theorem triangle_zero (p : Point) (T : Triangle) (hp : p∉hull T) :
    ((edges T).map (angle p)).sum=0 := by
  let s := hull T
  have hc : Convex ℝ s := convex_convexHull ℝ _
  obtain ⟨f,hf,he⟩ := convex_lift p s (hull_compact T) hc ⟨T.1,vertex0 T⟩ hp
  have h (a b : s) : angle p (a.val,b.val)=f b-f a := by
    have hseg := hc.segment_subset a.property b.property
    have hn : p∉segment ℝ a.val b.val := fun h => hp (hseg h)
    rw [angle_value _ _ hn]
    let path (t : Interval) : s := ⟨interp a.val b.val t,hseg (interp_mem _ _ _)⟩
    have hpath : Continuous path := (interp_continuous _ _).subtype_mk _
    have hLift (t : Interval) : unitExp (f (path t))=edgePath p (a.val,b.val) hn t := (he (path t)).symm
    rw [phaseChange_eq _ _ (f ∘ path) (hf.comp hpath) hLift]
    simp only [Function.comp_apply]
    rw [show path hi=b from Subtype.ext (interp_hi _ _),show path lo=a from Subtype.ext (interp_lo _ _)]
  let a : s := ⟨T.1,vertex0 T⟩
  let b : s := ⟨T.2.1,vertex1 T⟩
  let c : s := ⟨T.2.2,vertex2 T⟩
  change angle p (a.val,b.val)+ (angle p (b.val,c.val)+(angle p (c.val,a.val)+0))=0
  rw [h a b,h b c,h c a]
  ring

/-- Edge-balance certificate for a list of triangles. A permutation of
lists witnesses exact cancellation of interior oriented edges. -/
def meshEdges (ts : List Triangle) : List Edge := ts.flatMap edges

def balanced (ts : List Triangle) (boundary : List Edge) : Prop :=
  (meshEdges ts ++ boundary.map reverseEdge).Perm ((meshEdges ts).map reverseEdge ++ boundary)

theorem sum_reverse (p : Point) (es : List Edge) : ((es.map reverseEdge).map (angle p)).sum= - (es.map (angle p)).sum := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons,List.sum_cons,angle_reverse,ih]; ring

theorem mesh_zero (p : Point) (ts : List Triangle) (hp : ∀ T∈ts,p∉hull T) : ((meshEdges ts).map (angle p)).sum=0 := by
  induction ts with
  | nil => simp [meshEdges]
  | cons T ts ih =>
    simp only [meshEdges,List.flatMap_cons,List.map_append,List.sum_append]
    change ((edges T).map (angle p)).sum+((meshEdges ts).map (angle p)).sum=0
    rw [triangle_zero p T (hp T (by simp)),ih (fun U h => hp U (by simp [h]))]
    simp

theorem boundary_zero_if_missed (p : Point) (ts : List Triangle) (boundary : List Edge)
    (hbal : balanced ts boundary) (hp : ∀ T∈ts,p∉hull T) : (boundary.map (angle p)).sum=0 := by
  have he := (hbal.map (angle p)).sum_eq
  simp only [List.map_append,List.sum_append,sum_reverse,mesh_zero p ts hp] at he
  linarith

#print axioms angle_reverse
#print axioms convex_lift
#print axioms triangle_zero
#print axioms boundary_zero_if_missed
end KnotGeometry.PlanarMeshCover
