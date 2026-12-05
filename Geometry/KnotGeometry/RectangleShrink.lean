import KnotGeometry.PerimeterHomotopy
import KnotGeometry.GraphDisks

/-! Shrinking a punctured rectangle to a centered small square without
crossing its puncture. The four edges form actual jointly continuous
homotopies with equal corner paths. The size of the square can be
chosen inside any prescribed open neighborhood of the puncture. -/
noncomputable section
namespace KnotGeometry.RectangleShrink
open Set BoundaryDegree PerimeterHomotopy GraphDisks
open PolygonRealization (R2)

structure Cell where
  xl : ℝ
  xr : ℝ
  yb : ℝ
  yt : ℝ
  center : R2
  xl_lt : xl<center.1
  xr_gt : center.1<xr
  yb_lt : yb<center.2
  yt_gt : center.2<yt

def inside (C : Cell) (p : R2) : Prop :=
  C.xl≤p.1 ∧ p.1≤C.xr ∧ C.yb≤p.2 ∧ p.2≤C.yt

abbrev Punctured (C : Cell) := {p : R2 // inside C p ∧ p≠C.center}

structure Size (C : Cell) where
  δ : ℝ
  pos : 0<δ
  left : C.xl≤C.center.1-δ
  right : C.center.1+δ≤C.xr
  bottom : C.yb≤C.center.2-δ
  top : C.center.2+δ≤C.yt

def smallSquare (C : Cell) (S : Size C) : Set R2 :=
  {p | C.center.1-S.δ≤p.1 ∧ p.1≤C.center.1+S.δ ∧
       C.center.2-S.δ≤p.2 ∧ p.2≤C.center.2+S.δ}

theorem size_exists (C : Cell) (U : Set R2) (hU : IsOpen U) (hc : C.center∈U) :
    ∃ S : Size C, smallSquare C S⊆U := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU C.center hc
  let δ := min (r/2) (min (C.center.1-C.xl)
    (min (C.xr-C.center.1) (min (C.center.2-C.yb) (C.yt-C.center.2))))
  have hδ : 0<δ := lt_min (by positivity)
    (lt_min (sub_pos.mpr C.xl_lt) (lt_min (sub_pos.mpr C.xr_gt)
      (lt_min (sub_pos.mpr C.yb_lt) (sub_pos.mpr C.yt_gt))))
  have hl : δ≤C.center.1-C.xl := (min_le_right _ _).trans (min_le_left _ _)
  have hright : δ≤C.xr-C.center.1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb : δ≤C.center.2-C.yb :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht : δ≤C.yt-C.center.2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlt : δ<r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨⟨δ,hδ,by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  intro p hp
  apply hball
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  change C.center.1-δ≤p.1 ∧ p.1≤C.center.1+δ ∧
       C.center.2-δ≤p.2 ∧ p.2≤C.center.2+δ at hp
  exact ⟨abs_lt.mpr ⟨by linarith [hp.1],by linarith [hp.2.1]⟩,
    abs_lt.mpr ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩⟩

variable (C : Cell) (S : Size C)
def xleft (s : Interval) := mix C.xl (C.center.1-S.δ) s.val
def xright (s : Interval) := mix C.xr (C.center.1+S.δ) s.val
def ybottom (s : Interval) := mix C.yb (C.center.2-S.δ) s.val
def ytop (s : Interval) := mix C.yt (C.center.2+S.δ) s.val

theorem xleft_bounds (s : Interval) : C.xl≤xleft C S s ∧ xleft C S s<C.center.1 :=
  ⟨mix_ge le_rfl S.left s.property.1 s.property.2,
    by
      have h : xleft C S s≤C.center.1-S.δ :=
        mix_le S.left le_rfl s.property.1 s.property.2
      linarith [S.pos]⟩
theorem xright_bounds (s : Interval) : C.center.1<xright C S s ∧ xright C S s≤C.xr :=
  ⟨by
      have h : C.center.1+S.δ≤xright C S s :=
        mix_ge S.right le_rfl s.property.1 s.property.2
      linarith [S.pos],
    mix_le le_rfl S.right s.property.1 s.property.2⟩
theorem ybottom_bounds (s : Interval) : C.yb≤ybottom C S s ∧ ybottom C S s<C.center.2 :=
  ⟨mix_ge le_rfl S.bottom s.property.1 s.property.2,
    by
      have h : ybottom C S s≤C.center.2-S.δ :=
        mix_le S.bottom le_rfl s.property.1 s.property.2
      linarith [S.pos]⟩
theorem ytop_bounds (s : Interval) : C.center.2<ytop C S s ∧ ytop C S s≤C.yt :=
  ⟨by
      have h : C.center.2+S.δ≤ytop C S s :=
        mix_ge S.top le_rfl s.property.1 s.property.2
      linarith [S.pos],
    mix_le le_rfl S.top s.property.1 s.property.2⟩

def horizontal (s t : Interval) : ℝ := mix (xleft C S s) (xright C S s) t.val
def vertical (s t : Interval) : ℝ := mix (ybottom C S s) (ytop C S s) t.val

theorem horizontal_bounds (s t : Interval) : C.xl≤horizontal C S s t ∧ horizontal C S s t≤C.xr := by
  have hl := xleft_bounds C S s
  have hr := xright_bounds C S s
  exact ⟨mix_ge hl.1 (C.xl_lt.le.trans hr.1.le) t.property.1 t.property.2,
    mix_le (hl.2.le.trans C.xr_gt.le) hr.2 t.property.1 t.property.2⟩

theorem vertical_bounds (s t : Interval) : C.yb≤vertical C S s t ∧ vertical C S s t≤C.yt := by
  have hl := ybottom_bounds C S s
  have hr := ytop_bounds C S s
  exact ⟨mix_ge hl.1 (C.yb_lt.le.trans hr.1.le) t.property.1 t.property.2,
    mix_le (hl.2.le.trans C.yt_gt.le) hr.2 t.property.1 t.property.2⟩

def bottom (q : Interval × Interval) : Punctured C :=
  ⟨(horizontal C S q.1 q.2,ybottom C S q.1),by
    have hx := horizontal_bounds C S q.1 q.2
    have hy := ybottom_bounds C S q.1
    refine ⟨⟨hx.1,hx.2,hy.1,hy.2.le.trans C.yt_gt.le⟩,?_⟩
    exact fun h => hy.2.ne (congrArg Prod.snd h)⟩

def right (q : Interval × Interval) : Punctured C :=
  ⟨(xright C S q.1,vertical C S q.1 q.2),by
    have hx := xright_bounds C S q.1
    have hy := vertical_bounds C S q.1 q.2
    refine ⟨⟨C.xl_lt.le.trans hx.1.le,hx.2,hy.1,hy.2⟩,?_⟩
    exact fun h => hx.1.ne (congrArg Prod.fst h).symm⟩

def top (q : Interval × Interval) : Punctured C :=
  ⟨(horizontal C S q.1 q.2,ytop C S q.1),by
    have hx := horizontal_bounds C S q.1 q.2
    have hy := ytop_bounds C S q.1
    refine ⟨⟨hx.1,hx.2,C.yb_lt.le.trans hy.1.le,hy.2⟩,?_⟩
    exact fun h => hy.1.ne (congrArg Prod.snd h).symm⟩

def left (q : Interval × Interval) : Punctured C :=
  ⟨(xleft C S q.1,vertical C S q.1 q.2),by
    have hx := xleft_bounds C S q.1
    have hy := vertical_bounds C S q.1 q.2
    refine ⟨⟨hx.1,hx.2.le.trans C.xr_gt.le,hy.1,hy.2⟩,?_⟩
    exact fun h => hx.2.ne (congrArg Prod.fst h)⟩

theorem bottom_continuous : Continuous (bottom C S) := by
  apply Continuous.subtype_mk
  unfold horizontal xleft xright ybottom mix
  fun_prop
theorem right_continuous : Continuous (right C S) := by
  apply Continuous.subtype_mk
  unfold vertical ybottom ytop xright mix
  fun_prop
theorem top_continuous : Continuous (top C S) := by
  apply Continuous.subtype_mk
  unfold horizontal xleft xright ytop mix
  fun_prop
theorem left_continuous : Continuous (left C S) := by
  apply Continuous.subtype_mk
  unfold vertical ybottom ytop xleft mix
  fun_prop

theorem bottom_right (s : Interval) : bottom C S (s,hi)=right C S (s,lo) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [bottom,right,horizontal,vertical,mix,hi,lo]
theorem right_top (s : Interval) : right C S (s,hi)=top C S (s,hi) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [right,top,horizontal,vertical,mix,hi]
theorem top_left (s : Interval) : top C S (s,lo)=left C S (s,hi) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [top,left,horizontal,vertical,mix,hi,lo]
theorem left_bottom (s : Interval) : left C S (s,lo)=bottom C S (s,lo) := by
  apply Subtype.ext
  apply Prod.ext <;> simp [left,bottom,horizontal,vertical,mix,lo]

def homotopy (F : Punctured C → Circle) (hF : Continuous F) : Loop4Homotopy where
  bottom := ⟨F ∘ bottom C S,hF.comp (bottom_continuous C S)⟩
  right := ⟨F ∘ right C S,hF.comp (right_continuous C S)⟩
  top := ⟨F ∘ top C S,hF.comp (top_continuous C S)⟩
  left := ⟨F ∘ left C S,hF.comp (left_continuous C S)⟩
  br := fun s => congrArg F (bottom_right C S s)
  rt := fun s => congrArg F (right_top C S s)
  tl := fun s => congrArg F (top_left C S s)
  lb := fun s => congrArg F (left_bottom C S s)

theorem shrink_preserves_degree (F : Punctured C → Circle) (hF : Continuous F) :
    loopChange (loopAt (homotopy C S F hF) hi)=loopChange (loopAt (homotopy C S F hF) lo) :=
  loop_homotopy _

theorem bottom_initial (t : Interval) :
    (bottom C S (lo,t)).val=(mix C.xl C.xr t.val,C.yb) := by
  simp [bottom,horizontal,xleft,xright,ybottom,mix,lo]
theorem right_initial (t : Interval) :
    (right C S (lo,t)).val=(C.xr,mix C.yb C.yt t.val) := by
  simp [right,vertical,xright,ybottom,ytop,mix,lo]
theorem top_initial (t : Interval) :
    (top C S (lo,t)).val=(mix C.xl C.xr t.val,C.yt) := by
  simp [top,horizontal,xleft,xright,ytop,mix,lo]
theorem left_initial (t : Interval) :
    (left C S (lo,t)).val=(C.xl,mix C.yb C.yt t.val) := by
  simp [left,vertical,xleft,ybottom,ytop,mix,lo]

theorem bottom_final (t : Interval) :
    (bottom C S (hi,t)).val=(mix (C.center.1-S.δ) (C.center.1+S.δ) t.val,C.center.2-S.δ) := by
  simp [bottom,horizontal,xleft,xright,ybottom,mix,hi]
theorem right_final (t : Interval) :
    (right C S (hi,t)).val=(C.center.1+S.δ,mix (C.center.2-S.δ) (C.center.2+S.δ) t.val) := by
  simp [right,vertical,xright,ybottom,ytop,mix,hi]
theorem top_final (t : Interval) :
    (top C S (hi,t)).val=(mix (C.center.1-S.δ) (C.center.1+S.δ) t.val,C.center.2+S.δ) := by
  simp [top,horizontal,xleft,xright,ytop,mix,hi]
theorem left_final (t : Interval) :
    (left C S (hi,t)).val=(C.center.1-S.δ,mix (C.center.2-S.δ) (C.center.2+S.δ) t.val) := by
  simp [left,vertical,xleft,ybottom,ytop,mix,hi]

#print axioms size_exists
#print axioms bottom_continuous
#print axioms right_continuous
#print axioms top_continuous
#print axioms left_continuous
#print axioms homotopy
#print axioms shrink_preserves_degree
#print axioms bottom_initial
#print axioms right_initial
#print axioms top_initial
#print axioms left_initial
#print axioms bottom_final
#print axioms right_final
#print axioms top_final
#print axioms left_final
end KnotGeometry.RectangleShrink
