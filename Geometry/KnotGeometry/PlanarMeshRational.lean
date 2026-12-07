import KnotGeometry.PlanarMeshGluing

/-! Rational certificates for the affine geometry of a labelled
triangle mesh. The tests concern finite rational numbers; their
soundness is over the real plane. -/
noncomputable section
namespace KnotGeometry.PlanarMeshRational
open Set PlanarMeshCover PlanarMeshSquare PlanarMeshGluing
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

abbrev QPoint := ℚ × ℚ
def realPoint (p : QPoint) : Point := (p.1,p.2)
def determinant {K : Type*} [Ring K] (a b c : K × K) : K :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem determinant_cast (a b c : QPoint) : determinant (realPoint a) (realPoint b) (realPoint c)=(determinant a b c:ℚ) := by
  unfold determinant realPoint
  push_cast
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The nonzero 2×2 determinant proves affine independence of the
three labelled vertices, including distinctness of the labels. -/
theorem independent_det (p : V → Point) (f : Face V) (h : determinant (p f.1) (p f.2.1) (p f.2.2)≠0) :
    AffineIndependent ℝ (fun v : vertices f => p v.val) := by
  rcases f with ⟨a,b,c⟩
  have hab : a≠b := by intro e; subst b; exact h (by simp [determinant])
  have hac : a≠c := by intro e; subst c; exact h (by simp [determinant])
  have hbc : b≠c := by intro e; subst c; exact h (by unfold determinant; ring)
  let s := vertices (a,b,c)
  have ha : a∈s := by simp [s,vertices]
  have hb : b∈s := by simp [s,vertices]
  have hc : c∈s := by simp [s,vertices]
  rw [affineIndependent_iff_of_fintype]
  intro w hsum he i
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at he
  let wa := w ⟨a,ha⟩
  let wb := w ⟨b,hb⟩
  let wc := w ⟨c,hc⟩
  have sum_three (f : s → ℝ) : ∑ v : s,f v=f ⟨a,ha⟩+f ⟨b,hb⟩+f ⟨c,hc⟩ := by
    have he : (Finset.univ : Finset s)={⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩} := by
      ext v
      rcases v with ⟨v,hv⟩
      have hv' : v=a ∨ v=b ∨ v=c := by simpa [s,vertices] using hv
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      rcases hv' with rfl|rfl|rfl <;> simp
    rw [he,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
    · ring
    · intro hn; exact hbc (congrArg Subtype.val (Finset.mem_singleton.mp hn))
    · intro hn; rcases Finset.mem_insert.mp hn with hn|hn
      · exact hab (congrArg Subtype.val hn)
      · exact hac (congrArg Subtype.val (Finset.mem_singleton.mp hn))
  have hsum' : wa+wb+wc=0 := by rw [sum_three] at hsum; exact hsum
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at hx hy
  rw [sum_three] at hx hy
  change wa*(p a).1+wb*(p b).1+wc*(p c).1=0 at hx
  change wa*(p a).2+wb*(p b).2+wc*(p c).2=0 at hy
  have hx' : wb*((p b).1-(p a).1)+wc*((p c).1-(p a).1)=0 := by linear_combination hx-(p a).1*hsum'
  have hy' : wb*((p b).2-(p a).2)+wc*((p c).2-(p a).2)=0 := by linear_combination hy-(p a).2*hsum'
  have hb' : wb*determinant (p a) (p b) (p c)=0 := by unfold determinant; linear_combination ((p c).2-(p a).2)*hx'-((p c).1-(p a).1)*hy'
  have hc' : wc*determinant (p a) (p b) (p c)=0 := by unfold determinant; linear_combination ((p b).1-(p a).1)*hy'-((p b).2-(p a).2)*hx'
  have hwB : wb=0 := (mul_eq_zero.mp hb').resolve_right h
  have hwC : wc=0 := (mul_eq_zero.mp hc').resolve_right h
  have hwA : wa=0 := by linarith
  rcases i with ⟨i,hi⟩
  have hi' : i=a ∨ i=b ∨ i=c := by simpa [s,vertices] using hi
  rcases hi' with rfl|rfl|rfl
  · exact hwA
  · exact hwB
  · exact hwC

structure Line where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq, Repr

def value (l : Line) (p : QPoint) : ℚ := l.a*p.1+l.b*p.2+l.c

def Valid (p : V → QPoint) (s t : Finset V) (l : Line) : Prop :=
  (∀ v∈s,0≤value l (p v)) ∧ (∀ v∈t,value l (p v)≤0) ∧
  (∀ v∈s,v∉t → 0<value l (p v)) ∧ (∀ v∈t,v∉s → value l (p v)<0)

instance (p : V → QPoint) (s t : Finset V) (l : Line) : Decidable (Valid p s t l) := by
  unfold Valid
  infer_instance

theorem separator_of_valid (p : V → QPoint) (s t : Finset V) (l : Line) (h : Valid p s t l) :
    Nonempty (Separator (realPoint ∘ p) s t) := by
  refine ⟨⟨l.a,l.b,l.c,?_,?_,?_,?_⟩⟩
  · intro v hv
    have he := h.1 v hv
    unfold value at he
    change 0≤(l.a:ℝ)*(p v).1+(l.b:ℝ)*(p v).2+l.c
    exact_mod_cast he
  · intro v hv
    have he := h.2.1 v hv
    unfold value at he
    change (l.a:ℝ)*(p v).1+(l.b:ℝ)*(p v).2+l.c≤0
    exact_mod_cast he
  · intro v hv hn
    have he := h.2.2.1 v hv hn
    unfold value at he
    change 0<(l.a:ℝ)*(p v).1+(l.b:ℝ)*(p v).2+l.c
    exact_mod_cast he
  · intro v hv hn
    have he := h.2.2.2 v hv hn
    unfold value at he
    change (l.a:ℝ)*(p v).1+(l.b:ℝ)*(p v).2+l.c<0
    exact_mod_cast he

/-- The usual rational geometry certificate, including the fixed outer
square and exact directed boundary balance, suffices for the real
square embedding. Pair tests can be supplied by a spatial hierarchy. -/
structure Certificate (L : ℚ) (fs : List (Face V)) (p : V → QPoint) : Prop where
  det_ne : ∀ f∈fs, determinant (p f.1) (p f.2.1) (p f.2.2)≠0
  separate : ∀ f∈fs,∀ g∈fs,f≠g → ∃ l,Valid p (vertices f) (vertices g) l
  bounds : ∀ v,0≤(p v).1 ∧ (p v).1≤L ∧ 0≤(p v).2 ∧ (p v).2≤L
  balanced : PlanarMeshCover.balanced (fs.map (physicalTriangle (realPoint ∘ p))) (boundary L)

theorem certificate_sound (L : ℚ) (fs : List (Face V)) (p : V → QPoint) (C : Certificate L fs p) :
    SquareEmbedding L fs (realPoint ∘ p) := by
  refine ⟨⟨?_,?_⟩,?_,C.balanced⟩
  · intro f hf
    apply independent_det
    change determinant (realPoint (p f.1)) (realPoint (p f.2.1)) (realPoint (p f.2.2))≠0
    rw [determinant_cast]
    exact_mod_cast C.det_ne f hf
  · intro f hf g hg hne
    obtain ⟨l,hl⟩ := C.separate f hf g hg hne
    exact separator_of_valid _ _ _ l hl
  · intro v
    obtain ⟨h₁,h₂,h₃,h₄⟩ := C.bounds v
    change (0≤((p v).1:ℝ) ∧ ((p v).1:ℝ)≤(L:ℝ)) ∧ (0≤((p v).2:ℝ) ∧ ((p v).2:ℝ)≤(L:ℝ))
    exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩⟩

#print axioms determinant_cast
#print axioms independent_det
#print axioms separator_of_valid
#print axioms certificate_sound
end KnotGeometry.PlanarMeshRational
