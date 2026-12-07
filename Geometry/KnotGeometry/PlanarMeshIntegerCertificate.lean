import KnotGeometry.PlanarMeshInteger

/-! From a checked integer-scaled hierarchy and a labelled edge-balance
certificate to an actual rational mesh embedding. Labels are retained
throughout; no equality test on real coordinates is used. -/
namespace KnotGeometry.PlanarMeshIntegerCertificate
open PlanarMeshGluing PlanarMeshInteger Set
open scoped BigOperators
set_option maxHeartbeats 2000000

variable {V : Type*} [Fintype V] [DecidableEq V]

def labelEdges (f : Face V) : List (V × V) := [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]
def labelMeshEdges (fs : List (Face V)) : List (V × V) := fs.flatMap labelEdges
def corners (a b c d : V) : List (V × V) := [(a,b),(b,c),(c,d),(d,a)]
def reverseLabel (e : V × V) := (e.2,e.1)
def edgeMap (p : V → PlanarMeshCover.Point) (e : V × V) : PlanarMeshCover.Edge := (p e.1,p e.2)

theorem meshEdges_map (p : V → PlanarMeshCover.Point) (fs : List (Face V)) :
    PlanarMeshCover.meshEdges (fs.map (physicalTriangle p))=(labelMeshEdges fs).map (edgeMap p) := by
  rw [PlanarMeshCover.meshEdges,List.flatMap_map,labelMeshEdges,List.map_flatMap]
  rfl

/-- Edge balance is preserved by any label-to-point map. -/
theorem balance_of_labels (p : V → PlanarMeshCover.Point) (fs : List (Face V)) (boundary : List (V × V))
    (h : (labelMeshEdges fs ++ boundary.map reverseLabel).Perm ((labelMeshEdges fs).map reverseLabel ++ boundary)) :
    PlanarMeshCover.balanced (fs.map (physicalTriangle p)) (boundary.map (edgeMap p)) := by
  unfold PlanarMeshCover.balanced
  rw [meshEdges_map]
  have he := h.map (edgeMap p)
  simp only [List.map_append,List.map_map] at he ⊢
  exact he

/-- Sorting is merely a finite permutation certificate. No property
of the comparator, or assertion from the mesh generator, is needed. -/
theorem perm_of_sorted_eq {α : Type*} (le : α → α → Bool) (a b : List α) (h : a.mergeSort le=b.mergeSort le) : a.Perm b := by
  exact (List.mergeSort_perm a le).symm.trans (h ▸ List.mergeSort_perm b le)

def actualPoint (d : ℤ) (p : V → ZPoint) : V → PlanarMeshRational.QPoint := unscale d ∘ p

theorem det_unscale (d : ℤ) (hd : d≠0) (a b c : ZPoint) :
    PlanarMeshRational.determinant (unscale d a) (unscale d b) (unscale d c)=
      (PlanarMeshRational.determinant a b c : ℤ)/(d:ℚ)^2 := by
  have h : (d:ℚ)≠0 := by exact_mod_cast hd
  unfold PlanarMeshRational.determinant unscale
  push_cast
  field_simp [h] <;> ring <;> simp

/-- The hierarchy may reorder triangles. The permutation certificate
ensures that every pair in the original labelled mesh is covered. -/
theorem separation_of_tree (d : ℤ) (hd : d≠0) (p : V → ZPoint) (fs : List (Face V)) (t : PlanarMeshInteger.Tree V)
    (hperm : t.faces.Perm fs) (hsep : Separated p t) :
    ∀ f∈fs,∀ g∈fs,f≠g → ∃ l, PlanarMeshRational.Valid (actualPoint d p) (vertices f) (vertices g) l := by
  intro f hf g hg hn
  obtain ⟨l,hl⟩ := hsep f (hperm.mem_iff.mpr hf) g (hperm.mem_iff.mpr hg) hn
  exact ⟨unscaleLine d l,unscale_valid d hd p _ _ l hl⟩

/-- All four geometric hypotheses are verified using the exact
integer-scaled data and a permutation of labelled boundary edges. -/
theorem certificate (L d : ℤ) (hd : 0<d) (p : V → ZPoint) (fs : List (Face V)) (t : PlanarMeshInteger.Tree V)
    (hperm : t.faces.Perm fs) (hsep : Separated p t)
    (hdet : ∀ f∈fs, PlanarMeshRational.determinant (p f.1) (p f.2.1) (p f.2.2)≠0)
    (hbound : ∀ v, 0≤(p v).1 ∧ (p v).1≤L*d ∧ 0≤(p v).2 ∧ (p v).2≤L*d)
    (a b c e : V)
    (hcorn : p a=(0,0) ∧ p b=(L*d,0) ∧ p c=(L*d,L*d) ∧ p e=(0,L*d))
    (hbal : (labelMeshEdges fs ++ (corners a b c e).map reverseLabel).Perm
      ((labelMeshEdges fs).map reverseLabel ++ corners a b c e)) :
    PlanarMeshRational.Certificate (L:ℚ) fs (actualPoint d p) := by
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  refine ⟨?_,separation_of_tree d hd.ne' p fs t hperm hsep,?_,?_⟩
  · intro f hf
    change PlanarMeshRational.determinant (unscale d (p f.1)) (unscale d (p f.2.1)) (unscale d (p f.2.2))≠0
    rw [det_unscale d hd.ne']
    exact div_ne_zero (by exact_mod_cast hdet f hf) (pow_ne_zero _ hdq.ne')
  · intro v
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hbound v
    change 0≤((p v).1:ℚ)/(d:ℚ) ∧ ((p v).1:ℚ)/(d:ℚ)≤(L:ℚ) ∧
      0≤((p v).2:ℚ)/(d:ℚ) ∧ ((p v).2:ℚ)/(d:ℚ)≤(L:ℚ)
    refine ⟨div_nonneg (by exact_mod_cast h₁) hdq.le,(div_le_iff₀ hdq).mpr (by exact_mod_cast h₂),
      div_nonneg (by exact_mod_cast h₃) hdq.le,(div_le_iff₀ hdq).mpr (by exact_mod_cast h₄)⟩
  · let P := PlanarMeshRational.realPoint ∘ actualPoint d p
    have hb := balance_of_labels P fs (corners a b c e) hbal
    have hpa : P a=(0,0) := by simp [P,actualPoint,unscale,PlanarMeshRational.realPoint,hcorn.1]
    have hpb : P b=((L:ℝ),0) := by
      simp [P,actualPoint,unscale,PlanarMeshRational.realPoint,hcorn.2.1,hdq.ne',hdR]
    have hpc : P c=((L:ℝ),(L:ℝ)) := by
      simp [P,actualPoint,unscale,PlanarMeshRational.realPoint,hcorn.2.2.1,hdq.ne',hdR]
    have hpe : P e=(0,(L:ℝ)) := by
      simp [P,actualPoint,unscale,PlanarMeshRational.realPoint,hcorn.2.2.2,hdq.ne',hdR]
    have he : (corners a b c e).map (edgeMap P)=PlanarMeshSquare.boundary (L:ℝ) := by
      simp [corners,edgeMap,PlanarMeshSquare.boundary,hpa,hpb,hpc,hpe]
    rw [he] at hb
    simpa [P] using hb

/-- The hierarchy's determinant checks can be performed on the
three local integer coordinates, with no global array reduction. -/
def rowDetCheck (r : Row V) : Bool := decide
  (PlanarMeshRational.determinant r.points.1 r.points.2.1 r.points.2.2≠0)

theorem det_from_rows (p : V → ZPoint) (t : PlanarMeshInteger.Tree V)
    (hw : t.WellFormed p) (h : t.rows.all rowDetCheck=true) :
    ∀ f∈t.faces, PlanarMeshRational.determinant (p f.1) (p f.2.1) (p f.2.2)≠0 := by
  intro f hf
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  have he := (hw r hr).1
  have h₁ : r.points.1=p r.face.1 := he (r.face.1,r.points.1) (by simp [Row.entries])
  have h₂ : r.points.2.1=p r.face.2.1 := he (r.face.2.1,r.points.2.1) (by simp [Row.entries])
  have h₃ : r.points.2.2=p r.face.2.2 := he (r.face.2.2,r.points.2.2) (by simp [Row.entries])
  have hh : PlanarMeshRational.determinant r.points.1 r.points.2.1 r.points.2.2≠0 :=
    of_decide_eq_true (List.all_eq_true.mp h r hr)
  rwa [← h₁,← h₂,← h₃]

theorem tree_branch_check (p : V → ZPoint) (b : Box) (l r : PlanarMeshInteger.Tree V)
    (h : SubBox l.box b ∧ SubBox r.box b) (hl : checkTree p l=true) (hr : checkTree p r=true) :
    checkTree p (.branch b l r)=true := by simp [checkTree,h,hl,hr]

theorem rowDet_branch (b : Box) (l r : PlanarMeshInteger.Tree V)
    (hl : l.rows.all rowDetCheck=true) (hr : r.rows.all rowDetCheck=true) :
    (PlanarMeshInteger.Tree.branch b l r).rows.all rowDetCheck=true := by
  simp [PlanarMeshInteger.Tree.rows,List.all_append,hl,hr]

/-- A structural radix permutation check, using only kernel-reducible
list filtering and Nat bit tests. The equality of the resulting lists,
not the numerical ordering, is the certificate. -/
def radix {α : Type*} (key : α → Nat) : Nat → List α → List α
  | 0,l => l
  | n+1,[] => []
  | n+1,l@(_::_) => radix key n (l.filter (fun x => !(key x).testBit n)) ++
      radix key n (l.filter (fun x => (key x).testBit n))

theorem filter_partition {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a
    · simpa [List.filter_cons,h] using List.Perm.cons a ih
    · simp [List.filter_cons,h]
      exact List.perm_middle.trans (List.Perm.cons a ih)

theorem radix_perm {α : Type*} (key : α → Nat) (n : Nat) (l : List α) : (radix key n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => exact ((ih _).append (ih _)).trans (filter_partition (fun x => (key x).testBit n) (a::l))

theorem perm_of_radix_eq {α : Type*} (key : α → Nat) (n : Nat) (a b : List α)
    (h : radix key n a=radix key n b) : a.Perm b :=
  (radix_perm key n a).symm.trans (h ▸ radix_perm key n b)

/-- The oriented residual boundary of a mesh chunk. It may contain
any number of components: no assumption that a chunk is a disk. -/
def EdgeBalance (es bs : List (V×V)) : Prop :=
  (es ++ bs.map reverseLabel).Perm (es.map reverseLabel ++ bs)

theorem edgeBalance_merge (a b c d e : List (V×V))
    (ha : EdgeBalance a c) (hb : EdgeBalance b d) (hc : EdgeBalance (c++d) e) :
    EdgeBalance (a++b) e := by
  apply List.perm_iff_count.mpr
  intro x
  have h₁ := ha.count_eq x
  have h₂ := hb.count_eq x
  have h₃ := hc.count_eq x
  simp only [List.map_append,List.count_append] at h₁ h₂ h₃ ⊢
  omega

theorem meshBalance_merge (a b : List (Face V)) (c d e : List (V×V))
    (ha : EdgeBalance (labelMeshEdges a) c) (hb : EdgeBalance (labelMeshEdges b) d)
    (hc : EdgeBalance (c++d) e) : EdgeBalance (labelMeshEdges (a++b)) e := by
  rw [labelMeshEdges,List.flatMap_append]
  exact edgeBalance_merge _ _ _ _ _ ha hb hc

#print axioms edgeBalance_merge
#print axioms meshBalance_merge
#print axioms radix_perm
#print axioms perm_of_radix_eq
#print axioms det_from_rows
#print axioms tree_branch_check
#print axioms rowDet_branch
#print axioms balance_of_labels
#print axioms perm_of_sorted_eq
#print axioms det_unscale
#print axioms separation_of_tree
#print axioms certificate
end KnotGeometry.PlanarMeshIntegerCertificate
