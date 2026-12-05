import KnotGeometry.MiterTube
import KnotGeometry.GraphMeridian

/-!
Integer certificates for the shared miter sections of rectilinear
polygons. These are computed from the actual checked polygon vertices,
not from an abstract Gauss word. The reference normal frame is not
identified with the preferred longitude.
-/
noncomputable section
namespace KnotGeometry.RectilinearFrames
open PolygonCycle PolygonRealization MiterTube
open GraphMeridian Figure2Realizations

def direction (P : Polygon) (i : Edge P.n) : Int × Int :=
  let v := P.at i
  let w := P.at (next i)
  (Int.sign (w.x-v.x),Int.sign (w.y-v.y))

def normal (P : Polygon) (i : Edge P.n) : Int × Int :=
  (-(direction P i).2,(direction P i).1)

def vertexNormal (P : Polygon) (i : Edge P.n) : Int × Int :=
  let a := normal P (prev i)
  let b := normal P i
  if a=b then b else (a.1+b.1,a.2+b.2)

structure Raw where
  dx : Int
  dy : Int
  L : Int
  a : Int
  b : Int

def raw (P : Polygon) (i : Edge P.n) : Raw :=
  let d := direction P i
  let u := vertexNormal P i
  let v := vertexNormal P (next i)
  let x := P.at i
  let y := P.at (next i)
  ⟨d.1,d.2,|y.x-x.x|+|y.y-x.y|,d.1*u.1+d.2*u.2,d.1*v.1+d.2*v.2⟩

def goodEdge (P : Polygon) (i : Edge P.n) : Prop :=
  let r := raw P i
  let p := P.at i
  let q := P.at (next i)
  r.dx^2+r.dy^2=1 ∧ 4≤r.L ∧ |r.a|≤1 ∧ |r.b|≤1 ∧
  p.x+r.L*r.dx=q.x ∧ p.y+r.L*r.dy=q.y

instance (P : Polygon) (i : Edge P.n) : Decidable (goodEdge P i) := by
  unfold goodEdge
  infer_instance

def goodJoin (P : Polygon) (i : Edge P.n) : Prop :=
  let r := raw P i
  let s := raw P (next i)
  r.b*r.dx-r.dy=s.a*s.dx-s.dy ∧
  r.b*r.dy+r.dx=s.a*s.dy+s.dx

instance (P : Polygon) (i : Edge P.n) : Decidable (goodJoin P i) := by
  unfold goodJoin
  infer_instance

def check (P : Polygon) : Bool :=
  (List.finRange (P.n+1)).all (fun i => decide (goodEdge P i ∧ goodJoin P i))

theorem check_sound (P : Polygon) (h : check P=true) (i : Edge P.n) :
    goodEdge P i ∧ goodJoin P i := by
  unfold check at h
  exact of_decide_eq_true (List.all_eq_true.mp h i (by simp))

def edgeData (P : Polygon) (h : check P=true) (i : Edge P.n) : MiterEdge.Data := by
  let r := raw P i
  have he := (check_sound P h i).1
  change r.dx^2+r.dy^2=1 ∧ 4≤r.L ∧ |r.a|≤1 ∧ |r.b|≤1 ∧ _ at he
  refine ⟨(P.at i).x,(P.at i).y,(P.at i).z,(P.at (next i)).z,
    r.dx,r.dy,r.L,r.a,r.b,?_,?_,?_,?_⟩
  · exact_mod_cast he.1
  · exact_mod_cast he.2.1
  · exact_mod_cast he.2.2.1
  · exact_mod_cast he.2.2.2.1

theorem edgeData_core (P : Polygon) (h : check P=true) (i : Edge P.n) (t : Time) :
    (edgeData P h i).forward (t.val,0,0)=segment (P.at i) (P.at (next i)) t := by
  let r := raw P i
  have he := (check_sound P h i).1
  change _ ∧ _ ∧ _ ∧ _ ∧ (P.at i).x+r.L*r.dx=(P.at (next i)).x ∧
      (P.at i).y+r.L*r.dy=(P.at (next i)).y at he
  have hx : ((P.at i).x:ℝ)+(r.L:ℝ)*r.dx=(P.at (next i)).x := by exact_mod_cast he.2.2.2.2.1
  have hy : ((P.at i).y:ℝ)+(r.L:ℝ)*r.dy=(P.at (next i)).y := by exact_mod_cast he.2.2.2.2.2
  apply Prod.ext
  · change ((P.at i).x:ℝ)+(r.dx:ℝ)*((r.L:ℝ)*t.val+0*((r.a:ℝ)+((r.b:ℝ)-r.a)*t.val))-(r.dy:ℝ)*0 =
      lerp (P.at i).x (P.at (next i)).x t.val
    unfold lerp
    linear_combination -t.val*hx
  · apply Prod.ext
    · change ((P.at i).y:ℝ)+(r.dy:ℝ)*((r.L:ℝ)*t.val+0*((r.a:ℝ)+((r.b:ℝ)-r.a)*t.val))+(r.dx:ℝ)*0 =
        lerp (P.at i).y (P.at (next i)).y t.val
      unfold lerp
      linear_combination -t.val*hy
    · change ((P.at i).z:ℝ)+((P.at (next i)).z-(P.at i).z:ℝ)*t.val+0 =
        lerp (P.at i).z (P.at (next i)).z t.val
      unfold lerp
      ring

theorem edgeData_join (P : Polygon) (h : check P=true) (i : Edge P.n) :
    MiterEdge.Data.Join (edgeData P h i) (edgeData P h (next i)) := by
  have he := (check_sound P h i).1
  have hj := (check_sound P h i).2
  constructor
  · change ((P.at i).x:ℝ)+((raw P i).L:ℝ)*(raw P i).dx=(P.at (next i)).x
    exact_mod_cast he.2.2.2.2.1
  · change ((P.at i).y:ℝ)+((raw P i).L:ℝ)*(raw P i).dy=(P.at (next i)).y
    exact_mod_cast he.2.2.2.2.2
  · rfl
  · change ((raw P i).b:ℝ)*(raw P i).dx-(raw P i).dy =
      ((raw P (next i)).a:ℝ)*(raw P (next i)).dx-(raw P (next i)).dy
    exact_mod_cast hj.1
  · change ((raw P i).b:ℝ)*(raw P i).dy+(raw P i).dx =
      ((raw P (next i)).a:ℝ)*(raw P (next i)).dy+(raw P (next i)).dx
    exact_mod_cast hj.2

def frames (P : Polygon) (h : check P=true) : Frames P :=
  ⟨edgeData P h,edgeData_core P h,edgeData_join P h⟩

/-- Certificate for the actual surviving black component of panel C. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem black_check : check (panelC.get blackIndex)=true := by decide +kernel

def blackFrames : Frames (panelC.get blackIndex) :=
  frames _ black_check

theorem black_polygon_injective : Function.Injective (polygonMap (panelC.get blackIndex)) := by
  intro p q h
  have he := linkMap_injective panelC panelC_realized.good
    (show linkMap panelC ⟨blackIndex,p⟩=linkMap panelC ⟨blackIndex,q⟩ from h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem black_reference_tube :
    ∃ ρ : ℝ, 0<ρ ∧ ρ<1 ∧ ∀ r : ℝ, 0<r → r≤ρ →
      Function.Injective (tube blackFrames r) ∧ IsOpen (tube blackFrames r '' tubeInterior) :=
  framed_tube_exists blackFrames black_polygon_injective

#print axioms check_sound
#print axioms edgeData_core
#print axioms edgeData_join
#print axioms frames
#print axioms black_check
#print axioms blackFrames
#print axioms black_polygon_injective
#print axioms black_reference_tube
end KnotGeometry.RectilinearFrames
