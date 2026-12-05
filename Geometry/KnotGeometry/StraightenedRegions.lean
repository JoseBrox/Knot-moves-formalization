import KnotGeometry.CollarStraightening

/-! Exact relative decomposition of the realized A and C links.  The
source sets are defined from the full parameterized links, not a
selected collection of edges.  Thus the other arcs are retained
under the ambient coordinate change. -/
noncomputable section
namespace KnotGeometry.StraightenedRegions
open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations
open MarkedDiskCollars SourcePassages CollarStraightening

def other (L : Link) (c : Nat) : Set R3 :=
  {p | ∃ q : Parameter L, q.1.val ≠ c ∧ linkMap L q = p}

def sourceBox (g : Rectangle) : Set R3 := {p | InSlab g width p}
def box (g : Rectangle) : Set R3 :=
  {p | g.insideR p ∧ -(width : ℝ) ≤ p.2.2 ∧ p.2.2 ≤ (width : ℝ)}

def vertical (x y : ℝ) : Set R3 :=
  {p | ∃ s : ℝ, -(1/10 : ℝ) ≤ s ∧ s ≤ 1/10 ∧ p = (x,y,s)}

def chartA : R3 ≃ₜ R3 := (flatten gridA).trans straightA
def chartC : R3 ≃ₜ R3 := (flatten gridC).trans straightC

def markedA : Set R3 := vertical 30 200 ∪ vertical 30 (2200/23)
def markedC : Set R3 := vertical 40 108 ∪ vertical 55 110 ∪ vertical (220/3) 110

theorem eq_edge {L : Link} (e f : E L) (h : e.1.val = f.1.val)
    (h' : e.2.val = f.2.val) : e = f := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨i',j'⟩
  have hh : i=i' := Fin.ext h
  subst i'
  have hj : j=j' := Fin.ext h'
  subst j'
  rfl

theorem preserve_of_fixed_outside (F : R3 ≃ₜ R3) (P : R3 → Prop)
    (hf : ∀ p, ¬ P p → F p = p) (p : R3) : P (F p) ↔ P p := by
  constructor
  · intro h
    by_contra hn
    rw [hf p hn] at h
    exact hn h
  · intro h
    by_contra hn
    have he : F p = p := F.injective (hf (F p) hn)
    rw [he] at hn
    exact hn h

theorem A_inside (p : R3) : gridA.insideR (straightA p) ↔ gridA.insideR p := by
  apply preserve_of_fixed_outside
  rintro ⟨x,y,z⟩ h
  apply A_lateral
  by_contra hn
  push_neg at hn
  apply h
  norm_num [Rectangle.insideR,gridA]
  exact ⟨hn.1.le,hn.2.1.le,hn.2.2.1.le,hn.2.2.2.le⟩

theorem C_inside (p : R3) : gridC.insideR (straightC p) ↔ gridC.insideR p := by
  apply preserve_of_fixed_outside
  rintro ⟨x,y,z⟩ h
  apply C_lateral
  by_contra hn
  push_neg at hn
  apply h
  norm_num [Rectangle.insideR,gridC]
  exact ⟨hn.1.le,hn.2.1.le,hn.2.2.1.le,hn.2.2.2.le⟩

theorem chartA_box (p : R3) : chartA p ∈ box gridA ↔ p ∈ sourceBox gridA := by
  change (gridA.insideR (straightA (flatten gridA p)) ∧
    -(width : ℝ) ≤ (straightA (flatten gridA p)).2.2 ∧
    (straightA (flatten gridA p)).2.2 ≤ (width : ℝ)) ↔ _
  rw [A_inside,A_height]
  rfl

theorem chartC_box (p : R3) : chartC p ∈ box gridC ↔ p ∈ sourceBox gridC := by
  change (gridC.insideR (straightC (flatten gridC p)) ∧
    -(width : ℝ) ≤ (straightC (flatten gridC p)).2.2 ∧
    (straightC (flatten gridC p)).2.2 ≤ (width : ℝ)) ↔ _
  rw [C_inside,C_height]
  rfl

theorem A_marked_edge (e : E panelA) (I : ℚ × ℚ)
    (hI : I ∈ expectedBandA e.1.val e.2.val) :
    e = edgeA0 ∨ e = edgeA1 := by
  by_cases h0 : e.1.val = 0 ∧ e.2.val = 44
  · left; exact eq_edge e edgeA0 h0.1 h0.2
  by_cases h1 : e.1.val = 1 ∧ e.2.val = 69
  · right; exact eq_edge e edgeA1 h1.1 h1.2
  simp [expectedBandA,beq_iff_eq,Bool.and_eq_true,h0,h1] at hI

theorem A0_image (t : Time)
    (h : InSlab gridA width (linkMap panelA (sampleLink panelA edgeA0 t))) :
    chartA (linkMap panelA (sampleLink panelA edgeA0 t)) ∈ vertical 30 200 := by
  obtain ⟨s,hs,ht,he⟩ := (trimA0 t).mp h
  refine ⟨s,hs,ht,?_⟩
  change straightA (flatten gridA (atR (start panelA edgeA0) (finish panelA edgeA0) t.val)) = _
  rw [he]
  exact A0_straight s hs ht

theorem A0_surject (p : R3) (h : p ∈ vertical 30 200) :
    p ∈ chartA '' (other panelA 2 ∩ sourceBox gridA) := by
  obtain ⟨s,hs,ht,rfl⟩ := h
  let t : Time := ⟨paramA0 s,by
    constructor <;> unfold paramA0 <;> linarith⟩
  refine ⟨linkMap panelA (sampleLink panelA edgeA0 t),⟨?_,?_⟩,?_⟩
  · exact ⟨sampleLink panelA edgeA0 t,by change edgeA0.1.val ≠ 2; decide,rfl⟩
  · exact (trimA0 t).mpr ⟨s,hs,ht,rfl⟩
  · exact A0_straight s hs ht

theorem A1_image (t : Time)
    (h : InSlab gridA width (linkMap panelA (sampleLink panelA edgeA1 t))) :
    chartA (linkMap panelA (sampleLink panelA edgeA1 t)) ∈ vertical 30 (2200/23) := by
  obtain ⟨s,hs,ht,he⟩ := (trimA1 t).mp h
  refine ⟨s,hs,ht,?_⟩
  change straightA (flatten gridA (atR (start panelA edgeA1) (finish panelA edgeA1) t.val)) = _
  rw [he]
  exact A1_straight s hs ht

theorem A1_surject (p : R3) (h : p ∈ vertical 30 (2200/23)) :
    p ∈ chartA '' (other panelA 2 ∩ sourceBox gridA) := by
  obtain ⟨s,hs,ht,rfl⟩ := h
  let t : Time := ⟨paramA1 s,by
    constructor <;> unfold paramA1 <;> linarith⟩
  refine ⟨linkMap panelA (sampleLink panelA edgeA1 t),⟨?_,?_⟩,?_⟩
  · exact ⟨sampleLink panelA edgeA1 t,by change edgeA1.1.val ≠ 2; decide,rfl⟩
  · exact (trimA1 t).mpr ⟨s,hs,ht,rfl⟩
  · exact A1_straight s hs ht

/-- The entire surviving link in the source collar is carried onto
    exactly the marked vertical segments, with no additional points. -/
theorem A_complete_image :
    chartA '' (other panelA 2 ∩ sourceBox gridA) = markedA := by
  ext p
  constructor
  · rintro ⟨x,⟨⟨q,hq,rfl⟩,hx⟩,rfl⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink panelA q
    obtain ⟨I,hI,_,_⟩ := (panelA_collar e hq t).mp hx
    rcases A_marked_edge e I hI with rfl | rfl
    · exact (Or.inl) (A0_image t hx)
    · exact (Or.inr) (A1_image t hx)
  · intro hp
    rcases hp with h | h
    · exact A0_surject p h
    · exact A1_surject p h

def transportedA : Set R3 := chartA '' other panelA 2

theorem A_exact_region : transportedA ∩ box gridA = markedA := by
  rw [← A_complete_image]
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,(chartA_box x).mp hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(chartA_box x).mpr hs⟩

theorem C_marked_edge (e : E panelC) (I : ℚ × ℚ)
    (hI : I ∈ expectedBandC e.1.val e.2.val) :
    e = edgeC0 ∨ e = edgeC1 ∨ e = edgeC2 := by
  by_cases h0 : e.1.val = 0 ∧ e.2.val = 58
  · left; exact eq_edge e edgeC0 h0.1 h0.2
  by_cases h1 : e.1.val = 0 ∧ e.2.val = 33
  · right; left; exact eq_edge e edgeC1 h1.1 h1.2
  by_cases h2 : e.1.val = 0 ∧ e.2.val = 67
  · right; right; exact eq_edge e edgeC2 h2.1 h2.2
  simp [expectedBandC,beq_iff_eq,Bool.and_eq_true,h0,h1,h2] at hI

theorem C0_image (t : Time)
    (h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC0 t))) :
    chartC (linkMap panelC (sampleLink panelC edgeC0 t)) ∈ vertical 40 108 := by
  obtain ⟨s,hs,ht,he⟩ := (trimC0 t).mp h
  refine ⟨s,hs,ht,?_⟩
  change straightC (flatten gridC (atR (start panelC edgeC0) (finish panelC edgeC0) t.val)) = _
  rw [he]
  exact C0_straight s hs ht

theorem C0_surject (p : R3) (h : p ∈ vertical 40 108) :
    p ∈ chartC '' (other panelC 1 ∩ sourceBox gridC) := by
  obtain ⟨s,hs,ht,rfl⟩ := h
  let t : Time := ⟨paramC0 s,by
    constructor <;> unfold paramC0 <;> linarith⟩
  refine ⟨linkMap panelC (sampleLink panelC edgeC0 t),⟨?_,?_⟩,?_⟩
  · exact ⟨sampleLink panelC edgeC0 t,by change edgeC0.1.val ≠ 1; decide,rfl⟩
  · exact (trimC0 t).mpr ⟨s,hs,ht,rfl⟩
  · exact C0_straight s hs ht

theorem C1_image (t : Time)
    (h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC1 t))) :
    chartC (linkMap panelC (sampleLink panelC edgeC1 t)) ∈ vertical 55 110 := by
  obtain ⟨s,hs,ht,he⟩ := (trimC1 t).mp h
  refine ⟨s,hs,ht,?_⟩
  change straightC (flatten gridC (atR (start panelC edgeC1) (finish panelC edgeC1) t.val)) = _
  rw [he]
  exact C1_straight s hs ht

theorem C1_surject (p : R3) (h : p ∈ vertical 55 110) :
    p ∈ chartC '' (other panelC 1 ∩ sourceBox gridC) := by
  obtain ⟨s,hs,ht,rfl⟩ := h
  let t : Time := ⟨paramC1 s,by
    constructor <;> unfold paramC1 <;> linarith⟩
  refine ⟨linkMap panelC (sampleLink panelC edgeC1 t),⟨?_,?_⟩,?_⟩
  · exact ⟨sampleLink panelC edgeC1 t,by change edgeC1.1.val ≠ 1; decide,rfl⟩
  · exact (trimC1 t).mpr ⟨s,hs,ht,rfl⟩
  · exact C1_straight s hs ht

theorem C2_image (t : Time)
    (h : InSlab gridC width (linkMap panelC (sampleLink panelC edgeC2 t))) :
    chartC (linkMap panelC (sampleLink panelC edgeC2 t)) ∈ vertical (220/3) 110 := by
  obtain ⟨s,hs,ht,he⟩ := (trimC2 t).mp h
  refine ⟨s,hs,ht,?_⟩
  change straightC (flatten gridC (atR (start panelC edgeC2) (finish panelC edgeC2) t.val)) = _
  rw [he]
  exact C2_straight s hs ht

theorem C2_surject (p : R3) (h : p ∈ vertical (220/3) 110) :
    p ∈ chartC '' (other panelC 1 ∩ sourceBox gridC) := by
  obtain ⟨s,hs,ht,rfl⟩ := h
  let t : Time := ⟨paramC2 s,by
    constructor <;> unfold paramC2 <;> linarith⟩
  refine ⟨linkMap panelC (sampleLink panelC edgeC2 t),⟨?_,?_⟩,?_⟩
  · exact ⟨sampleLink panelC edgeC2 t,by change edgeC2.1.val ≠ 1; decide,rfl⟩
  · exact (trimC2 t).mpr ⟨s,hs,ht,rfl⟩
  · exact C2_straight s hs ht

/-- The entire surviving link in the source collar is carried onto
    exactly the marked vertical segments, with no additional points. -/
theorem C_complete_image :
    chartC '' (other panelC 1 ∩ sourceBox gridC) = markedC := by
  ext p
  constructor
  · rintro ⟨x,⟨⟨q,hq,rfl⟩,hx⟩,rfl⟩
    obtain ⟨e,t,_,rfl⟩ := halfOpenLink panelC q
    obtain ⟨I,hI,_,_⟩ := (panelC_collar e hq t).mp hx
    rcases C_marked_edge e I hI with rfl | rfl | rfl
    · exact (fun h => Or.inl (Or.inl h)) (C0_image t hx)
    · exact (fun h => Or.inl (Or.inr h)) (C1_image t hx)
    · exact (Or.inr) (C2_image t hx)
  · intro hp
    rcases hp with (h | h) | h
    · exact C0_surject p h
    · exact C1_surject p h
    · exact C2_surject p h

def transportedC : Set R3 := chartC '' other panelC 1

theorem C_exact_region : transportedC ∩ box gridC = markedC := by
  rw [← C_complete_image]
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,(chartC_box x).mp hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(chartC_box x).mpr hs⟩

/-- Keep the complementary piece including the face endpoints. -/
def remainder (X : Set R3) (g : Rectangle) : Set R3 :=
  X \ {p | g.insideR p ∧ -(width : ℝ) < p.2.2 ∧ p.2.2 < (width : ℝ)}

def faces : Set R3 := {p | p.2.2 = -(width : ℝ) ∨ p.2.2 = (width : ℝ)}

theorem exact_decomposition (X M : Set R3) (g : Rectangle)
    (h : X ∩ box g = M) :
    X = M ∪ remainder X g ∧ M ∩ remainder X g = M ∩ faces := by
  subst M
  constructor
  · ext p
    constructor
    · intro hp
      by_cases hb : p ∈ box g
      · exact Or.inl ⟨hp,hb⟩
      · right
        refine ⟨hp,?_⟩
        intro hh
        exact hb ⟨hh.1,hh.2.1.le,hh.2.2.le⟩
    · rintro (⟨hp,_⟩ | ⟨hp,_⟩) <;> exact hp
  · ext p
    constructor
    · rintro ⟨⟨hp,hb⟩,_,hr⟩
      refine ⟨⟨hp,hb⟩,?_⟩
      change p.2.2 = -(width : ℝ) ∨ p.2.2 = (width : ℝ)
      have hl := hb.2.1
      have hu := hb.2.2
      by_contra hn
      push_neg at hn
      exact hr ⟨hb.1,lt_of_le_of_ne hl hn.1.symm,lt_of_le_of_ne hu hn.2⟩
    · rintro ⟨⟨hp,hb⟩,hf⟩
      refine ⟨⟨hp,hb⟩,hp,?_⟩
      intro hi
      rcases hf with he | he
      · exact (ne_of_lt hi.2.1) he.symm
      · exact (ne_of_lt hi.2.2) he

theorem A_relative :
    transportedA = markedA ∪ remainder transportedA gridA ∧
    markedA ∩ remainder transportedA gridA = markedA ∩ faces :=
  exact_decomposition _ _ _ A_exact_region

theorem C_relative :
    transportedC = markedC ∪ remainder transportedC gridC ∧
    markedC ∩ remainder transportedC gridC = markedC ∩ faces :=
  exact_decomposition _ _ _ C_exact_region

#print axioms A_inside
#print axioms C_inside
#print axioms chartA_box
#print axioms chartC_box
#print axioms A_complete_image
#print axioms C_complete_image
#print axioms A_exact_region
#print axioms C_exact_region
#print axioms exact_decomposition
#print axioms A_relative
#print axioms C_relative
end KnotGeometry.StraightenedRegions
