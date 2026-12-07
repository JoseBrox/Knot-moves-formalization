import KnotGeometry.PolygonRealization

/-! A flat record checker equivalent to the dependent polygon checker.
The row keys retain both component and edge index, so flattening cannot
identify two different edges. The optimization concerns evaluation
cost only, with precisely the same geometric hypotheses. -/
namespace KnotGeometry.FlatPolygonCheck
open PolygonRealization

def key {L : Link} (e : E L) : Nat × Nat := (e.1.val,e.2.val)

@[simp] theorem key_eq {L : Link} (e f : E L) : key e=key f ↔ e=f := by
  constructor
  · intro h
    rcases e with ⟨i,j⟩
    rcases f with ⟨k,l⟩
    have he : i=k := Fin.ext (congrArg Prod.fst h)
    subst k
    have hf : j=l := Fin.ext (congrArg Prod.snd h)
    subst l
    rfl
  · rintro rfl
    rfl

structure Row where
  index : Nat × Nat
  a : V
  b : V
  c : V
  deriving DecidableEq

def flatten {L : Link} (r : Record L) : Row := ⟨key r.e,r.a,r.b,r.c⟩

def validRow (rs : List Row) (r : Row) : Bool :=
  (decide (singleEdge r.a r.b r.c) &&
    (r.a.visit == 0 || rs.any (fun s => s.a.visit == -r.a.visit))) &&
    rs.all (fun s => if r.index=s.index then true
      else decide (edgePair r.a r.b s.a s.b ∧ vertexPair r.a r.b s.a s.b))

def flatCheck (rs : List Row) : Bool := rs.all (validRow rs)

theorem check_flat (L : Link) : check L=flatCheck ((records L).map flatten) := by
  unfold check flatCheck validRow
  simp only [List.all_map,List.any_map,Function.comp_def,flatten,key_eq]

theorem flat_good (L : Link) (rs : List Row)
    (h : (records L).map flatten=rs) (hc : flatCheck rs=true) : Good L :=
  check_good L (by rw [check_flat,h,hc])

#print axioms key_eq
#print axioms check_flat
#print axioms flat_good
end KnotGeometry.FlatPolygonCheck
