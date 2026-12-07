import KnotGeometry.MarkedProjectionMatching

/-! Finite certificates of all marked vertex times induce the
marked parameter homeomorphisms used in graph comparison. -/
noncomputable section
namespace KnotGeometry.MarkedPolygonParameters
open Set PolygonCycle PolygonRealization MarkedCircleSubdivision MarkedProjectionMatching
open scoped Topology
set_option maxHeartbeats 1500000

structure Marking (P : Polygon) (k : ℕ) where
  t : ℕ → ℕ
  first : t 0=0
  last : t (k+1)=P.n+1
  strict : ∀ i j : Fin (k+2),i<j → t i.val<t j.val
  complete : ∀ j : Edge P.n,(P.at j).visit≠0 ↔ ∃ i : Edge k,t i.val=j.val

variable {P : Polygon} {k : ℕ} (C : Marking P k)

def times : Times k P.n where
  times i := C.t i
  zero := by exact_mod_cast C.first
  last := by unfold period; exact_mod_cast C.last
  strict := by
    intro a ha b hb hab
    change a≤k+1 at ha
    change b≤k+1 at hb
    have he := C.strict ⟨a,by omega⟩ ⟨b,by omega⟩ hab
    change C.t a<C.t b at he
    change (C.t a:ℝ)<(C.t b:ℝ)
    exact_mod_cast he

def marked (i : Edge k) : Edge P.n := ⟨C.t i.val,by
  rw [← C.last]
  exact C.strict ⟨i.val,by omega⟩ ⟨k+1,by omega⟩ i.isLt⟩

def label (i : Edge k) : ℤ := (P.at (marked C i)).visit

theorem marked_nonzero (i : Edge k) : label C i≠0 :=
  (C.complete (marked C i)).mpr ⟨i,rfl⟩

def curve : Domain k ≃ₜ Domain P.n := reparam (times C)

theorem curve_vertex (i : Edge k) : curve C (vertex i)=vertex (marked C i) :=
  reparam_vertex (times C) i (marked C i) rfl

theorem marked_complete (j : Edge P.n) (hj : (P.at j).visit≠0) : ∃ i : Edge k,marked C i=j := by
  obtain ⟨i,hi⟩ := (C.complete j).mp hj
  exact ⟨i,Fin.ext hi⟩

variable (L : Link) (K : Component L → ℕ) (D : ∀ c : Component L,Marking (L.get c) (K c))
abbrev Params := Σ c : Component L,Domain (K c)

def param : Params L K ≃ₜ Parameter L where
  toFun x := ⟨x.1,curve (D x.1) x.2⟩
  invFun x := ⟨x.1,(curve (D x.1)).symm x.2⟩
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp
  continuous_toFun := continuous_sigma (fun i => continuous_sigmaMk.comp (curve (D i)).continuous)
  continuous_invFun := continuous_sigma (fun i => continuous_sigmaMk.comp (curve (D i)).symm.continuous)

theorem visit_iff (c : Component L) (x : Domain (K c)) (v : ℤ) :
    Visit L (param L K D ⟨c,x⟩) v ↔ ∃ i : Edge (K c),x=vertex i ∧ label (D c) i=v := by
  constructor
  · rintro ⟨⟨j,e⟩,he,hv,hn⟩
    have hc : c=j := congrArg Sigma.fst he
    subst j
    have hv' : ((L.get c).at e).visit ≠ 0 := by change (start L ⟨c,e⟩).visit≠0; rw [hv]; exact hn
    obtain ⟨i,rfl⟩ := marked_complete (D c) e hv'
    have hq : curve (D c) x=vertex (marked (D c) i) := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    rw [← curve_vertex] at hq
    exact ⟨i,(curve (D c)).injective hq,hv⟩
  · rintro ⟨i,rfl,hl⟩
    refine ⟨⟨c,marked (D c) i⟩,?_,hl,?_⟩
    · change (⟨c,curve (D c) (vertex i)⟩ : Parameter L)=⟨c,vertex (marked (D c) i)⟩
      rw [curve_vertex]
    · exact hl ▸ marked_nonzero (D c) i

#print axioms curve_vertex
#print axioms marked_complete
#print axioms param
#print axioms visit_iff
end KnotGeometry.MarkedPolygonParameters
