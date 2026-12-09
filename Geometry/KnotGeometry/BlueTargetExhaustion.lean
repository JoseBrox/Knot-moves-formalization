import KnotGeometry.BlueSourceExhaustion

/-! Exhaust the complete independently defined half-height splice by
its local mesh arcs and unchanged exterior edges. The split at y=190
on the left vertical edge is accounted for at every real parameter. -/
noncomputable section
namespace KnotGeometry.BlueTargetExhaustion
open Set PolygonCycle PolygonRealization
open BlueLocalArcPaths BlueExteriorEdges BlueSpliceData BlueSourceExhaustion
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def pairs : List Pair := [((20,200,-2),(25,200,-1)),((25,200,-1),(25,94,0)),
  ((25,200,-1),(25,94,0)),((25,94,0),(30,94,0)),((30,94,0),(30,90,0)),
  ((35,200,1),(40,200,2)),((35,190,1),(35,200,1)),((28,190,0),(35,190,1)),
  ((28,96,0),(28,190,0)),((30,96,0),(28,96,0)),((30,100,0),(30,96,0)),((40,100,2),(30,100,0))]
def localPair (i : J) : Pair := pairs.getD i.val (0,0)
def lo (i : J) : ℝ := if i.val=2 then 5/53 else if i.val≥5 then 1 else 0
def hi (i : J) : ℝ := if i.val=1 then 5/53 else if i.val≥5 then 0 else 1

theorem bounds (i : J) : lo i∈Icc (0:ℝ) 1 ∧ hi i∈Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [lo,hi]

def param (i : J) (t : Time) : Time := ⟨lerp (lo i) (hi i) t.val,
  (le_min (bounds i).1.1 (bounds i).2.1).trans (lerp_bounds _ _ t).1,
  (lerp_bounds _ _ t).2.trans (max_le (bounds i).1.2 (bounds i).2.2)⟩

/-- The finite pair list is read from the independently defined splice,
not asserted to be its list of local arcs by definition. -/
def localSel (c i : ℕ) : Bool := c==0 && !targetBlack c i

theorem pairs_cert : pairs.toFinset=(rows splice 1 localSel).toFinset := by decide +kernel

theorem localPair_mem (i : J) : localPair i∈pairs := (show ∀ i : J,localPair i∈pairs from by decide +kernel) i

theorem target_arc (i : J) (t : Time) : targetArc i t=arc (localPair i) (param i t) := by
  unfold targetArc lift xy z
  rw [target_point,target_point]
  fin_cases i
  · change (lerp (20:ℝ) (25:ℝ) t.val,lerp (200:ℝ) (200:ℝ) t.val,lerp (-1:ℝ) (-1/2:ℝ) t.val)=(lerp ((20:ℤ):ℝ) ((25:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp ((200:ℤ):ℝ) ((200:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp (((-2:ℤ):ℝ)/2) (((-1:ℤ):ℝ)/2) (lerp (0:ℝ) (1:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (25:ℝ) (25:ℝ) t.val,lerp (200:ℝ) (190:ℝ) t.val,lerp (-1/2:ℝ) (-24/53:ℝ) t.val)=(lerp ((25:ℤ):ℝ) ((25:ℤ):ℝ) (lerp (0:ℝ) (5/53:ℝ) t.val),lerp ((200:ℤ):ℝ) ((94:ℤ):ℝ) (lerp (0:ℝ) (5/53:ℝ) t.val),lerp (((-1:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (0:ℝ) (5/53:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (25:ℝ) (25:ℝ) t.val,lerp (190:ℝ) (94:ℝ) t.val,lerp (-24/53:ℝ) (0:ℝ) t.val)=(lerp ((25:ℤ):ℝ) ((25:ℤ):ℝ) (lerp (5/53:ℝ) (1:ℝ) t.val),lerp ((200:ℤ):ℝ) ((94:ℤ):ℝ) (lerp (5/53:ℝ) (1:ℝ) t.val),lerp (((-1:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (5/53:ℝ) (1:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (25:ℝ) (30:ℝ) t.val,lerp (94:ℝ) (94:ℝ) t.val,lerp (0:ℝ) (0:ℝ) t.val)=(lerp ((25:ℤ):ℝ) ((30:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp ((94:ℤ):ℝ) ((94:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (0:ℝ) (1:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (30:ℝ) (30:ℝ) t.val,lerp (94:ℝ) (90:ℝ) t.val,lerp (0:ℝ) (0:ℝ) t.val)=(lerp ((30:ℤ):ℝ) ((30:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp ((94:ℤ):ℝ) ((90:ℤ):ℝ) (lerp (0:ℝ) (1:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (0:ℝ) (1:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (40:ℝ) (35:ℝ) t.val,lerp (200:ℝ) (200:ℝ) t.val,lerp (1:ℝ) (1/2:ℝ) t.val)=(lerp ((35:ℤ):ℝ) ((40:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((200:ℤ):ℝ) ((200:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((1:ℤ):ℝ)/2) (((2:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (35:ℝ) (35:ℝ) t.val,lerp (200:ℝ) (190:ℝ) t.val,lerp (1/2:ℝ) (1/2:ℝ) t.val)=(lerp ((35:ℤ):ℝ) ((35:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((190:ℤ):ℝ) ((200:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((1:ℤ):ℝ)/2) (((1:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (35:ℝ) (28:ℝ) t.val,lerp (190:ℝ) (190:ℝ) t.val,lerp (1/2:ℝ) (0:ℝ) t.val)=(lerp ((28:ℤ):ℝ) ((35:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((190:ℤ):ℝ) ((190:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((1:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (28:ℝ) (28:ℝ) t.val,lerp (190:ℝ) (96:ℝ) t.val,lerp (0:ℝ) (0:ℝ) t.val)=(lerp ((28:ℤ):ℝ) ((28:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((96:ℤ):ℝ) ((190:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (28:ℝ) (30:ℝ) t.val,lerp (96:ℝ) (96:ℝ) t.val,lerp (0:ℝ) (0:ℝ) t.val)=(lerp ((30:ℤ):ℝ) ((28:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((96:ℤ):ℝ) ((96:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (30:ℝ) (30:ℝ) t.val,lerp (96:ℝ) (100:ℝ) t.val,lerp (0:ℝ) (0:ℝ) t.val)=(lerp ((30:ℤ):ℝ) ((30:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((100:ℤ):ℝ) ((96:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((0:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring
  · change (lerp (30:ℝ) (40:ℝ) t.val,lerp (100:ℝ) (100:ℝ) t.val,lerp (0:ℝ) (1:ℝ) t.val)=(lerp ((40:ℤ):ℝ) ((30:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp ((100:ℤ):ℝ) ((100:ℤ):ℝ) (lerp (1:ℝ) (0:ℝ) t.val),lerp (((2:ℤ):ℝ)/2) (((0:ℤ):ℝ)/2) (lerp (1:ℝ) (0:ℝ) t.val))
    apply Prod.ext
    · norm_num [lerp] <;> ring
    · apply Prod.ext <;> norm_num [lerp] <;> ring

theorem path_coverage (e : Pair) (he : e∈pairs) (t : Time) :
    ∃ i : J,∃ v : Time,e=localPair i ∧ param i v=t := by
  have h : ∃ i : J,localPair i=e := by
    have h' : pairs.all (fun e => decide (∃ i : J,localPair i=e))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h' e he)
  obtain ⟨i,rfl⟩ := h
  by_cases h1 : i.val=1 ∨ i.val=2
  · have heq : localPair i=localPair 1 := by
      rcases h1 with h|h
      · have : i=1 := Fin.ext h
        rw [this]
      · have : i=2 := Fin.ext h
        rw [this]
        rfl
    by_cases ht : t.val≤5/53
    · refine ⟨1,⟨t.val/(5/53),div_nonneg t.property.1 (by norm_num),(div_le_one (by norm_num)).mpr ht⟩,heq,?_⟩
      apply Subtype.ext
      change lerp 0 (5/53) (t.val/(5/53))=t.val
      unfold lerp
      ring
    · refine ⟨2,⟨(t.val-5/53)/(48/53),div_nonneg (by linarith [lt_of_not_ge ht]) (by norm_num),(div_le_one (by norm_num)).mpr (by linarith [t.property.2])⟩,heq,?_⟩
      apply Subtype.ext
      change lerp (5/53) 1 ((t.val-5/53)/(48/53))=t.val
      unfold lerp
      ring
  · by_cases hi' : i.val≥5
    · refine ⟨i,⟨1-t.val,by linarith [t.property.2],by linarith [t.property.1]⟩,rfl,?_⟩
      apply Subtype.ext
      change lerp (lo i) (hi i) (1-t.val)=t.val
      have hn : i.val≠2 := fun h => h1 (Or.inr h)
      have hn' : i.val≠1 := fun h => h1 (Or.inl h)
      simp [lo,hi,hn,hn',hi',lerp]
    · refine ⟨i,t,rfl,?_⟩
      apply Subtype.ext
      change lerp (lo i) (hi i) t.val=t.val
      have hn : i.val≠2 := fun h => h1 (Or.inr h)
      have hn' : i.val≠1 := fun h => h1 (Or.inl h)
      simp [lo,hi,hn,hn',hi',lerp]

theorem target_local : targetLocal=geom pairs := by
  ext p
  constructor
  · rintro ⟨⟨i,t⟩,rfl⟩
    exact ⟨localPair i,localPair_mem i,param i t,(target_arc i t).symm⟩
  · rintro ⟨e,he,t,rfl⟩
    obtain ⟨i,v,rfl,h⟩ := path_coverage e he t
    exact ⟨(i,v),by change targetArc i v=arc (localPair i) t; rw [target_arc,h]⟩

theorem half_component_edges (L : Link) (c : Component L) (p : R3) : p∈half '' component L c ↔
    ∃ e : E L,e.1=c ∧ ∃ t : Time,arc (pair L 1 e) t=p := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨e,he,t,rfl⟩ := (component_iff L c q).mp hq
    exact ⟨e,he,t,arc_target _ _ _⟩
  · rintro ⟨e,he,t,rfl⟩
    exact ⟨_,(component_iff L c _).mpr ⟨e,he,t,rfl⟩,(arc_target _ _ _).symm⟩

/-- The half-height black splice is exactly the full local mesh arcs
and the unchanged black exterior. -/
theorem target_black : half '' component splice ⟨0,by decide +kernel⟩=geom blackOuter ∪ targetLocal := by
  rw [black_geom,target_local,geom_congr _ _ pairs_cert]
  ext p
  rw [half_component_edges]
  constructor
  · rintro ⟨e,hc,t,rfl⟩
    have hc' : e.1.val=0 := congrArg Fin.val hc
    by_cases h : targetBlack e.1.val e.2.val=true
    · exact Or.inl ⟨_,(mem_rows _ _ _ _).mpr ⟨e,h,rfl⟩,t,rfl⟩
    · apply Or.inr
      have hl : localSel e.1.val e.2.val=true := by have hn : targetBlack e.1.val e.2.val=false := Bool.eq_false_iff.mpr h; rw [hc'] at hn; simp [localSel,hc',hn]
      exact ⟨_,(mem_rows _ _ _ _).mpr ⟨e,hl,rfl⟩,t,rfl⟩
  · rintro (h|h)
    · obtain ⟨e,he,t,rfl⟩ := h
      obtain ⟨f,hf,rfl⟩ := (mem_rows _ _ _ _).mp he
      have hc : f.1.val=0 := (of_decide_eq_true hf).1
      exact ⟨f,Fin.ext hc,t,rfl⟩
    · obtain ⟨e,he,t,rfl⟩ := h
      obtain ⟨f,hf,rfl⟩ := (mem_rows _ _ _ _).mp he
      have hc : f.1.val=0 := by simp [localSel] at hf; exact hf.1
      exact ⟨f,Fin.ext hc,t,rfl⟩

theorem target_red : half '' component splice ⟨1,by decide +kernel⟩=geom redOuter := by
  rw [red_geom]
  ext p
  rw [half_component_edges]
  constructor
  · rintro ⟨e,hc,t,rfl⟩
    have hc' : e.1.val=1 := congrArg Fin.val hc
    exact ⟨_,(mem_rows _ _ _ _).mpr ⟨e,by simp [targetRed,hc'],rfl⟩,t,rfl⟩
  · rintro ⟨e,he,t,rfl⟩
    obtain ⟨f,hf,rfl⟩ := (mem_rows _ _ _ _).mp he
    have hc : f.1.val=1 := by simpa [targetRed] using hf
    exact ⟨f,Fin.ext hc,t,rfl⟩

#print axioms pairs_cert
#print axioms target_arc
#print axioms path_coverage
#print axioms target_local
#print axioms half_component_edges
#print axioms target_black
#print axioms target_red
end KnotGeometry.BlueTargetExhaustion
