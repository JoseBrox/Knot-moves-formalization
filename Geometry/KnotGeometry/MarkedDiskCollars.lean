import KnotGeometry.PanelDiskData

/-!
A fixed-width marked bicollar around each realized disk. The rational
checker trims the actual polygon edges to its two faces, excludes every
other piece, and the proof applies to every real edge parameter.
The result is a topological bicollar of the disk, not yet a comparison
with the solid-torus coordinates or a smooth ambient surgery theorem.
-/

noncomputable section
namespace KnotGeometry.MarkedDiskCollars

open Set PolygonRealization GraphDisks PanelDisks Figure2Realizations

def InSlab (g : Rectangle) (d : ℝ) (x : R3) : Prop :=
  g.insideR x ∧ -d ≤ g.diffR x ∧ g.diffR x ≤ d

abbrev Slab (g : Rectangle) (d : ℝ) := {x : R3 // InSlab g d x}

/-- An explicit closed product bicollar with the graph as its zero section. -/
def bicollar (g : Rectangle) (d : ℝ) :
    DiskDomain g × ↥(Icc (-d) d) ≃ₜ Slab g d where
  toFun := fun p => ⟨(p.1.val.1,p.1.val.2,
    p.2.val + heightR g.terms p.1.val),by
      refine ⟨p.1.property,?_⟩
      change -d ≤ p.2.val + heightR g.terms p.1.val - heightR g.terms p.1.val ∧
        p.2.val + heightR g.terms p.1.val - heightR g.terms p.1.val ≤ d
      simpa only [add_sub_cancel_right] using (show -d ≤ p.2.val ∧ p.2.val ≤ d from p.2.property)⟩
  invFun := fun x => (⟨projection x.val,x.property.1⟩,⟨g.diffR x.val,x.property.2⟩)
  left_inv := by
    intro p
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [Rectangle.diffR,projection]
  right_inv := by
    intro x
    apply Subtype.ext
    change (x.val.1,x.val.2.1,x.val.2.2-heightR g.terms (projection x.val)+
      heightR g.terms (projection x.val))=x.val
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hp : Continuous (fun p : DiskDomain g × ↥(Icc (-d) d) => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hs : Continuous (fun p : DiskDomain g × ↥(Icc (-d) d) => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact hp.fst.prodMk (hp.snd.prodMk (hs.add ((height_continuous g.terms).comp hp)))
  continuous_invFun := by
    have hx : Continuous (fun x : Slab g d => x.val) := continuous_subtype_val
    have hp : Continuous (fun x : Slab g d => projection x.val) := hx.fst.prodMk hx.snd.fst
    exact (hp.subtype_mk _).prodMk ((hx.snd.snd.sub ((height_continuous g.terms).comp hp)).subtype_mk _)

theorem bicollar_zero (g : Rectangle) (d : ℝ) (hd : 0 ≤ d) (p : DiskDomain g) :
    (bicollar g d (p,⟨0,by constructor <;> linarith⟩)).val = graph g p := by
  simp [bicollar,graph]

def inSlabQ (g : Rectangle) (d : ℚ) (x : Q3) : Prop :=
  g.insideQ x ∧ -d ≤ g.diffQ x ∧ g.diffQ x ≤ d
instance (g : Rectangle) (d : ℚ) (x : Q3) : Decidable (inSlabQ g d x) := by
  unfold inSlabQ; infer_instance

theorem slab_cast (g : Rectangle) (d : ℚ) (x : Q3) :
    InSlab g d (castP x) ↔ inSlabQ g d x := by
  unfold InSlab inSlabQ
  rw [inside_cast,← diff_cast]
  norm_cast

def slopeQ (g : Rectangle) (a b : V) (p : GraphDisks.Piece) : ℚ :=
  (g.diffQ (atQ a b p.hi)-g.diffQ (atQ a b p.lo))/(p.hi-p.lo)

def band (g : Rectangle) (d : ℚ) (a b : V) (p : GraphDisks.Piece) : ℚ × ℚ :=
  match p.claim with
  | .hit r _ => (r-d/|slopeQ g a b p|,r+d/|slopeQ g a b p|)
  | _ => (0,0)

def marks (g : Rectangle) (d : ℚ) (a b : V) (p : GraphDisks.Piece) : List (ℚ × ℚ) :=
  match p.claim with
  | .hit _ _ => [band g d a b p]
  | _ => []

def collarOK (g : Rectangle) (d : ℚ) (a b : V) (p : GraphDisks.Piece) : Prop :=
  let u := atQ a b p.lo
  let v := atQ a b p.hi
  match p.claim with
  | .outside => ¬inSlabQ g d u ∧ ¬inSlabQ g d v
  | .noHit => (d < g.diffQ u ∧ d < g.diffQ v) ∨ (g.diffQ u < -d ∧ g.diffQ v < -d)
  | .hit _ up =>
    let (l,h) := band g d a b p
    g.insideQ u ∧ g.insideQ v ∧ p.lo ≤ l ∧ l ≤ h ∧ h ≤ p.hi ∧
    (if up then g.diffQ (atQ a b l) = -d ∧ g.diffQ (atQ a b h) = d
           else g.diffQ (atQ a b l) = d ∧ g.diffQ (atQ a b h) = -d)
instance (g : Rectangle) (d : ℚ) (a b : V) (p : GraphDisks.Piece) :
    Decidable (collarOK g d a b p) := by
  unfold collarOK; cases p.claim <;> infer_instance

theorem linear_diff (g : Rectangle) (a b : V) (p : GraphDisks.Piece) (h : p.ok g a b)
    (t : ℝ) (ht : (p.lo : ℝ) ≤ t) (ht' : t ≤ (p.hi : ℝ)) :
    g.diffR (atR a b t) =
      (g.diffQ (atQ a b p.lo) : ℝ) + (slopeQ g a b p : ℝ)*(t-(p.lo : ℝ)) := by
  have huv : (p.lo : ℝ) < p.hi := by exact_mod_cast h.1
  obtain ⟨s,hs,hs',he⟩ := mix_parameter huv ht ht'
  rw [he,piece_affine _ _ _ _ h _ hs hs']
  simp only [slopeQ,Rat.cast_div,Rat.cast_sub]
  unfold mix
  field_simp [(sub_pos.mpr huv).ne']
  <;> ring

theorem between_mono (f : ℝ → ℝ) (u v l h t d : ℝ)
    (hu : u ≤ l) (hv : h ≤ v) (hlh : l ≤ h) (ht : u ≤ t) (ht' : t ≤ v)
    (hf : StrictMonoOn f (Icc u v)) (hlo : f l = -d) (hhi : f h = d) :
    (-d ≤ f t ∧ f t ≤ d) ↔ l ≤ t ∧ t ≤ h := by
  have hl : l ∈ Icc u v := ⟨hu,hlh.trans hv⟩
  have hh : h ∈ Icc u v := ⟨hu.trans hlh,hv⟩
  have hx : t ∈ Icc u v := ⟨ht,ht'⟩
  constructor
  · intro hn
    constructor
    · by_contra hc
      have hh' := hf hx hl (lt_of_not_ge hc)
      rw [hlo] at hh'
      exact (not_lt_of_ge hn.1) hh'
    · by_contra hc
      have hh' := hf hh hx (lt_of_not_ge hc)
      rw [hhi] at hh'
      exact (not_lt_of_ge hn.2) hh'
  · intro hn
    have h1 := hf.monotoneOn hl hx hn.1
    have h2 := hf.monotoneOn hx hh hn.2
    rw [hlo] at h1
    rw [hhi] at h2
    exact ⟨h1,h2⟩

theorem piece_slab (g : Rectangle) (d : ℚ) (a b : V) (p : GraphDisks.Piece)
    (h : p.ok g a b) (hc : collarOK g d a b p)
    (t : ℝ) (ht : (p.lo : ℝ) ≤ t) (ht' : t ≤ (p.hi : ℝ)) :
    InSlab g d (atR a b t) ↔
      ∃ I ∈ marks g d a b p, (I.1 : ℝ) ≤ t ∧ t ≤ (I.2 : ℝ) := by
  have huv : (p.lo : ℝ) < p.hi := by exact_mod_cast h.1
  obtain ⟨s,hs,hs',he⟩ := mix_parameter huv ht ht'
  have hf := piece_affine g a b p h s hs hs'
  rw [← he] at hf
  cases hcl : p.claim with
  | outside =>
    have hh := h.2.2
    rw [hcl] at hh
    simp only [collarOK,hcl] at hc
    simp only [marks,hcl,List.not_mem_nil,false_and,exists_false]
    refine ⟨?_,False.elim⟩
    intro hz
    rcases eq_or_lt_of_le hs with e | e
    · have hu : t = (p.lo : ℝ) := by rw [he,← e]; simp [mix]
      rw [hu,← at_cast,slab_cast] at hz
      exact hc.1 hz
    rcases lt_or_eq_of_le hs' with ee | ee
    · rw [he,at_affine] at hz
      exact outside_sound _ _ _ hh.1 s e ee hz.1
    · have hv : t = (p.hi : ℝ) := by rw [he,ee]; simp [mix]
      rw [hv,← at_cast,slab_cast] at hz
      exact hc.2 hz
  | noHit =>
    simp only [collarOK,hcl] at hc
    simp only [marks,hcl,List.not_mem_nil,false_and,exists_false]
    refine ⟨?_,False.elim⟩
    intro hz
    rcases hc with hc | hc
    · have h1 : (d : ℝ) < g.diffQ (atQ a b p.lo) := by exact_mod_cast hc.1
      have h2 : (d : ℝ) < g.diffQ (atQ a b p.hi) := by exact_mod_cast hc.2
      have hm := mix_ge (min_le_left (g.diffQ (atQ a b p.lo) : ℝ) (g.diffQ (atQ a b p.hi) : ℝ))
        (min_le_right _ _) hs hs'
      have hn := lt_min h1 h2
      linarith [hz.2.2]
    · have h1 : (g.diffQ (atQ a b p.lo) : ℝ) < -(d : ℝ) := by exact_mod_cast hc.1
      have h2 : (g.diffQ (atQ a b p.hi) : ℝ) < -(d : ℝ) := by exact_mod_cast hc.2
      have hm := mix_le (le_max_left (g.diffQ (atQ a b p.lo) : ℝ) (g.diffQ (atQ a b p.hi) : ℝ))
        (le_max_right _ _) hs hs'
      have hn := max_lt h1 h2
      linarith [hz.2.1]
  | hit r up =>
    let I := band g d a b p
    have hh := h.2.2
    rw [hcl] at hh
    have hc' : g.insideQ (atQ a b p.lo) ∧ g.insideQ (atQ a b p.hi) ∧
        p.lo ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ p.hi ∧
        (if up then g.diffQ (atQ a b I.1) = -d ∧ g.diffQ (atQ a b I.2) = d
        else g.diffQ (atQ a b I.1) = d ∧ g.diffQ (atQ a b I.2) = -d) := by
      simpa only [collarOK,hcl,I] using hc
    have h1 : (p.lo : ℝ) ≤ I.1 := by exact_mod_cast hc'.2.2.1
    have h2 : (I.1 : ℝ) ≤ I.2 := by exact_mod_cast hc'.2.2.2.1
    have h3 : (I.2 : ℝ) ≤ p.hi := by exact_mod_cast hc'.2.2.2.2.1
    have hin : g.insideR (atR a b t) := by
      rw [he,at_affine]
      exact mix_inside _ _ _ hc'.1 hc'.2.1 _ hs hs'
    simp only [marks,hcl,List.mem_singleton,exists_eq_left]
    change InSlab g d (atR a b t) ↔ (I.1 : ℝ) ≤ t ∧ t ≤ (I.2 : ℝ)
    have hlin := linear_diff g a b p h
    let f : ℝ → ℝ := fun t => g.diffR (atR a b t)
    have hl := hc'.2.2.2.2.2
    have hd := hh.2.2.2.2
    cases up
    · simp only [Bool.false_eq_true,if_false] at hl hd
      have hk : (slopeQ g a b p : ℝ) < 0 := by
        exact_mod_cast (div_neg_of_neg_of_pos (sub_neg.mpr (hd.2.trans hd.1)) (sub_pos.mpr h.1) :
          slopeQ g a b p < 0)
      have hm : StrictMonoOn (fun t => -f t) (Icc (p.lo : ℝ) p.hi) := by
        intro x hx y hy hxy
        change -g.diffR (atR a b x) < -g.diffR (atR a b y)
        rw [hlin x hx.1 hx.2,hlin y hy.1 hy.2]
        nlinarith [mul_neg_of_neg_of_pos hk (sub_pos.mpr hxy)]
      have hlow : -f (I.1 : ℝ) = -(d : ℝ) := by
        change -g.diffR (atR a b (I.1 : ℝ)) = _
        rw [← at_cast,← diff_cast,hl.1]
      have hhigh : -f (I.2 : ℝ) = (d : ℝ) := by
        change -g.diffR (atR a b (I.2 : ℝ)) = _
        rw [← at_cast,← diff_cast,hl.2,Rat.cast_neg,neg_neg]
      have hb := between_mono _ _ _ _ _ _ _ h1 h3 h2 ht ht' hm hlow hhigh
      exact ⟨fun hz => hb.mp ⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩,
        fun hz => ⟨hin,by have he := hb.mpr hz; change -d ≤ f t ∧ f t ≤ d; constructor <;> linarith [he.1,he.2]⟩⟩
    · simp only [if_true] at hl hd
      have hk : 0 < (slopeQ g a b p : ℝ) := by
        exact_mod_cast (div_pos (sub_pos.mpr (hd.1.trans hd.2)) (sub_pos.mpr h.1) :
          0 < slopeQ g a b p)
      have hm : StrictMonoOn f (Icc (p.lo : ℝ) p.hi) := by
        intro x hx y hy hxy
        change g.diffR (atR a b x) < g.diffR (atR a b y)
        rw [hlin x hx.1 hx.2,hlin y hy.1 hy.2]
        nlinarith [mul_pos hk (sub_pos.mpr hxy)]
      have hlow : f (I.1 : ℝ) = -(d : ℝ) := by
        change g.diffR (atR a b (I.1 : ℝ)) = _
        rw [← at_cast,← diff_cast,hl.1,Rat.cast_neg]
      have hhigh : f (I.2 : ℝ) = (d : ℝ) := by
        change g.diffR (atR a b (I.2 : ℝ)) = _
        rw [← at_cast,← diff_cast,hl.2]
      have hb := between_mono _ _ _ _ _ _ _ h1 h3 h2 ht ht' hm hlow hhigh
      exact ⟨fun hz => hb.mp hz.2, fun hz => ⟨hin,hb.mpr hz⟩⟩

def slabCheck (L : Link) (g : Rectangle) (d : ℚ) (disk : Nat) (ds : Data) : Bool :=
  (edgeList L).all fun e => if e.1.val == disk then true else
    (forEdge ds e.1.val e.2.val).all (fun p => decide (collarOK g d (start L e) (finish L e) p))

theorem slab_intersections (L : Link) (g : Rectangle) (d : ℚ) (disk : Nat) (ds : Data)
    (expected : Nat → Nat → List ℚ) (h : checkPanel L g disk ds expected = true)
    (hc : slabCheck L g d disk ds = true)
    (e : E L) (hn : e.1.val ≠ disk) (t : Time) :
    InSlab g d (linkMap L (sampleLink L e t)) ↔
      ∃ I ∈ (forEdge ds e.1.val e.2.val).flatMap (marks g d (start L e) (finish L e)),
        (I.1 : ℝ) ≤ t.val ∧ t.val ≤ (I.2 : ℝ) := by
  unfold checkPanel at h
  have he := List.all_eq_true.mp h e (edgeList_complete L e)
  simp only [beq_iff_eq,hn,if_false,Bool.and_eq_true,decide_eq_true_eq] at he
  unfold slabCheck at hc
  have hce := List.all_eq_true.mp hc e (edgeList_complete L e)
  simp only [beq_iff_eq,hn,if_false] at hce
  rw [sample_value]
  change InSlab g d (atR (start L e) (finish L e) t.val) ↔ _
  constructor
  · intro hh
    obtain ⟨p,hp,hl,hu⟩ := cover_point 0 1 _ he.1.1 t.val
      (by simpa using t.property.1) (by simpa using t.property.2) (by norm_num)
    have hp' := of_decide_eq_true (List.all_eq_true.mp he.1.2 p hp)
    have hc' := of_decide_eq_true (List.all_eq_true.mp hce p hp)
    obtain ⟨I,hI,hIt,hIt'⟩ := (piece_slab _ _ _ _ _ hp' hc' _ hl hu).mp hh
    exact ⟨I,List.mem_flatMap.mpr ⟨p,hp,hI⟩,hIt,hIt'⟩
  · rintro ⟨I,hI,hIt,hIt'⟩
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hI
    have hp' := of_decide_eq_true (List.all_eq_true.mp he.1.2 p hp)
    have hc' := of_decide_eq_true (List.all_eq_true.mp hce p hp)
    cases hcl : p.claim with
    | outside => simp [marks,hcl] at hm
    | noHit => simp [marks,hcl] at hm
    | hit r up =>
      have heq : I=band g d (start L e) (finish L e) p := by simpa [marks,hcl] using hm
      subst I
      simp only [collarOK,hcl] at hc'
      have hl : (p.lo : ℝ) ≤ (band g d (start L e) (finish L e) p).1 := by exact_mod_cast hc'.2.2.1
      have hu : ((band g d (start L e) (finish L e) p).2 : ℝ) ≤ p.hi := by exact_mod_cast hc'.2.2.2.2.1
      exact (piece_slab _ _ _ _ _ hp' (of_decide_eq_true (List.all_eq_true.mp hce p hp)) _
        (hl.trans hIt) (hIt'.trans hu)).mpr ⟨_,hm,hIt,hIt'⟩

def width : ℚ := 1/10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelA_slab_check : slabCheck panelA gridA width 2 partsA = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelC_slab_check : slabCheck panelC gridC width 1 partsC = true := by decide +kernel

def expectedBandA (c e : Nat) : List (ℚ × ℚ) :=
  if c==0 && e==44 then [(19/40,21/40)] else
  if c==1 && e==69 then [(38/115,62/115)] else []

def expectedBandC (c e : Nat) : List (ℚ × ℚ) :=
  if c==0 && e==33 then [(9/20,11/20)] else
  if c==0 && e==58 then [(19/50,21/50)] else
  if c==0 && e==67 then [(3/10,11/30)] else []

def marksCheck (L : Link) (g : Rectangle) (disk : Nat) (ds : Data)
    (expected : Nat → Nat → List (ℚ × ℚ)) : Bool :=
  (edgeList L).all fun e => if e.1.val==disk then true else
    (forEdge ds e.1.val e.2.val).flatMap (marks g width (start L e) (finish L e)) ==
      expected e.1.val e.2.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem marksA_check : marksCheck panelA gridA 2 partsA expectedBandA = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem marksC_check : marksCheck panelC gridC 1 partsC expectedBandC = true := by decide +kernel

theorem panelA_collar (e : E panelA) (hn : e.1.val ≠ 2) (t : Time) :
    InSlab gridA width (linkMap panelA (sampleLink panelA e t)) ↔
      ∃ I ∈ expectedBandA e.1.val e.2.val, (I.1 : ℝ) ≤ t.val ∧ t.val ≤ (I.2 : ℝ) := by
  have h := List.all_eq_true.mp marksA_check e (edgeList_complete panelA e)
  simp only [beq_iff_eq,hn,if_false] at h
  rw [← h]
  exact slab_intersections _ _ _ _ _ _ panelA_disk_check panelA_slab_check e hn t

theorem panelC_collar (e : E panelC) (hn : e.1.val ≠ 1) (t : Time) :
    InSlab gridC width (linkMap panelC (sampleLink panelC e t)) ↔
      ∃ I ∈ expectedBandC e.1.val e.2.val, (I.1 : ℝ) ≤ t.val ∧ t.val ≤ (I.2 : ℝ) := by
  have h := List.all_eq_true.mp marksC_check e (edgeList_complete panelC e)
  simp only [beq_iff_eq,hn,if_false] at h
  rw [← h]
  exact slab_intersections _ _ _ _ _ _ panelC_disk_check panelC_slab_check e hn t

#print axioms bicollar
#print axioms bicollar_zero
#print axioms piece_slab
#print axioms slab_intersections
#print axioms panelA_slab_check
#print axioms panelC_slab_check
#print axioms marksA_check
#print axioms marksC_check
#print axioms panelA_collar
#print axioms panelC_collar

end KnotGeometry.MarkedDiskCollars
