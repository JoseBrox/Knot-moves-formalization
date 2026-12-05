import KnotGeometry.QuaternionCharacter
import KnotGeometry.PuncturedGridDegree
import KnotGeometry.RectangleContext

/-! The three punctures of the actual red graph disk, and an exact
rectangular subdivision with one puncture in each cell. The circle map
on its entire one-skeleton is the independently defined quaternion
character of the actual surviving black polygon. The additive-degree
theorem then applies to those actual boundary paths. The local degrees
of the punctures are a separate step. -/
noncomputable section
namespace KnotGeometry.RedPunctureGrid
open Set PolygonCycle PolygonRealization GraphDisks PanelDisks Figure2Realizations
open GraphMeridian (blackIndex BlackDomain)
open QuaternionCharacter
open PuncturedGridDegree BoundaryDegree

abbrev P : Polygon := panelC.get blackIndex
def graphPoint (p : R2) : R3 := (p.1,p.2,heightR gridC.terms p)

theorem graphPoint_continuous : Continuous graphPoint :=
  continuous_fst.prodMk (continuous_snd.prodMk (height_continuous gridC.terms))

def puncture (i : Fin 3) : R2 :=
  ![(40,108),(55,110),(220/3,110)] i

def inRectangle (p : R2) : Prop :=
  30≤p.1 ∧ p.1≤80 ∧ 100≤p.2 ∧ p.2≤120

theorem graphPoint_onDisk (p : R2) (hp : inRectangle p) :
    onDisk gridC (graphPoint p) := by
  refine ⟨?_,?_⟩
  · rcases hp with ⟨ha,hb,hc,hd⟩
    change (gridC.xmin:ℝ)≤p.1 ∧ p.1≤(gridC.xmax:ℝ) ∧
      (gridC.ymin:ℝ)≤p.2 ∧ p.2≤(gridC.ymax:ℝ)
    norm_num [gridC]
    exact ⟨ha,hb,hc,hd⟩
  · change heightR gridC.terms p-heightR gridC.terms (p.1,p.2)=0
    simp

theorem graphPoint_project (p : R2) : projection (graphPoint p)=p := rfl

theorem root_parameters (i : Edge P.n) (t : Time)
    (h : onDisk gridC (polygonMap P (sample i t))) :
    (i.val=58 ∧ t.val=2/5) ∨ (i.val=33 ∧ t.val=1/2) ∨
      (i.val=67 ∧ t.val=1/3) := by
  have he := (panelC_intersections ⟨blackIndex,i⟩ (by change blackIndex.val ≠ 1; decide) t).mp h
  obtain ⟨a,ha,ht⟩ := he
  change a∈expectedC 0 i.val at ha
  by_cases h0 : i.val=33
  · have hh : a=(1/2:ℚ) := by simpa [expectedC,h0] using ha
    right; left
    rw [hh] at ht
    exact ⟨h0,by simpa using ht⟩
  by_cases h1 : i.val=58
  · have hh : a=(2/5:ℚ) := by simpa [expectedC,h0,h1] using ha
    left
    rw [hh] at ht
    exact ⟨h1,by simpa using ht⟩
  by_cases h2 : i.val=67
  · have hh : a=(1/3:ℚ) := by simpa [expectedC,h0,h1,h2] using ha
    right; right
    rw [hh] at ht
    exact ⟨h2,by simpa using ht⟩
  · simp [expectedC,h0,h1,h2] at ha

theorem disk_intersections (p : R2) (hp : inRectangle p)
    (h : graphPoint p∈range (polygonMap P)) :
    p=puncture 0 ∨ p=puncture 1 ∨ p=puncture 2 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨i,t,ht,rfl⟩ := halfOpen q
  have hon : onDisk gridC (polygonMap P (sample i t)) := by rw [hq]; exact graphPoint_onDisk p hp
  have hproj := congrArg projection hq
  change projection (PolygonRealization.segment (P.at i) (P.at (next i)) t)=p at hproj
  rcases root_parameters i t hon with ⟨hi,ht'⟩|⟨hi,ht'⟩|⟨hi,ht'⟩
  · have hi' : i=(⟨58,by decide⟩ : Edge P.n) := Fin.ext hi
    subst i
    rw [show P.at ⟨58,by decide⟩=(⟨40,100,1,24,false⟩ : V) from rfl,
      show P.at (next ⟨58,by decide⟩)=(⟨40,120,-1,-29,false⟩ : V) from rfl] at hproj
    left
    rw [← hproj]
    apply Prod.ext <;> norm_num [projection,PolygonRealization.segment,lerp,ht',puncture]
  · have hi' : i=(⟨33,by decide⟩ : Edge P.n) := Fin.ext hi
    subst i
    rw [show P.at ⟨33,by decide⟩=(⟨60,110,0,0,false⟩ : V) from rfl,
      show P.at (next ⟨33,by decide⟩)=(⟨50,110,0,0,false⟩ : V) from rfl] at hproj
    right; left
    rw [← hproj]
    apply Prod.ext <;> norm_num [projection,PolygonRealization.segment,lerp,ht',puncture]
  · have hi' : i=(⟨67,by decide⟩ : Edge P.n) := Fin.ext hi
    subst i
    rw [show P.at ⟨67,by decide⟩=(⟨70,110,0,0,false⟩ : V) from rfl,
      show P.at (next ⟨67,by decide⟩)=(⟨80,110,1,27,true⟩ : V) from rfl] at hproj
    right; right
    rw [← hproj]
    change projection (PolygonRealization.segment (P.at ⟨67,by decide⟩) (P.at (next ⟨67,by decide⟩)) t) = (220/3,110)
    rw [show P.at ⟨67,by decide⟩=(⟨70,110,0,0,false⟩ : V) from rfl, show P.at (next ⟨67,by decide⟩)=(⟨80,110,1,27,true⟩ : V) from rfl]
    apply Prod.ext <;> norm_num [projection,PolygonRealization.segment,lerp,ht']

def xCut (i : ℕ) : ℝ := if i=0 then 30 else if i=1 then 45 else if i=2 then 65 else 80
def yCut (j : ℕ) : ℝ := if j=0 then 100 else 120

theorem xCut_bounds (i : ℕ) : 30≤xCut i ∧ xCut i≤80 := by
  unfold xCut
  split_ifs <;> norm_num

theorem yCut_bounds (j : ℕ) : 100≤yCut j ∧ yCut j≤120 := by
  unfold yCut
  split_ifs <;> norm_num

theorem xCut_avoid (i : ℕ) (k : Fin 3) : xCut i≠(puncture k).1 := by
  fin_cases k <;> unfold xCut <;> split_ifs <;> norm_num [puncture]

theorem yCut_avoid (j : ℕ) (k : Fin 3) : yCut j≠(puncture k).2 := by
  fin_cases k <;> unfold yCut <;> split_ifs <;> norm_num [puncture]

def horizontalPoint (i j : ℕ) (t : Interval) : R2 :=
  (mix (xCut i) (xCut (i+1)) t.val,yCut j)

def verticalPoint (i j : ℕ) (t : Interval) : R2 :=
  (xCut i,mix (yCut j) (yCut (j+1)) t.val)

theorem horizontal_inside (i j : ℕ) (t : Interval) :
    inRectangle (horizontalPoint i j t) :=
  ⟨mix_ge (xCut_bounds i).1 (xCut_bounds (i+1)).1 t.property.1 t.property.2,
    mix_le (xCut_bounds i).2 (xCut_bounds (i+1)).2 t.property.1 t.property.2,
    (yCut_bounds j).1,(yCut_bounds j).2⟩

theorem vertical_inside (i j : ℕ) (t : Interval) :
    inRectangle (verticalPoint i j t) :=
  ⟨(xCut_bounds i).1,(xCut_bounds i).2,
    mix_ge (yCut_bounds j).1 (yCut_bounds (j+1)).1 t.property.1 t.property.2,
    mix_le (yCut_bounds j).2 (yCut_bounds (j+1)).2 t.property.1 t.property.2⟩

theorem horizontal_off (i j : ℕ) (t : Interval) :
    graphPoint (horizontalPoint i j t)∉range (polygonMap P) := by
  intro h
  rcases disk_intersections _ (horizontal_inside i j t) h with he|he|he
  · exact yCut_avoid j 0 (congrArg Prod.snd he)
  · exact yCut_avoid j 1 (congrArg Prod.snd he)
  · exact yCut_avoid j 2 (congrArg Prod.snd he)

theorem vertical_off (i j : ℕ) (t : Interval) :
    graphPoint (verticalPoint i j t)∉range (polygonMap P) := by
  intro h
  rcases disk_intersections _ (vertical_inside i j t) h with he|he|he
  · exact xCut_avoid i 0 (congrArg Prod.fst he)
  · exact xCut_avoid i 1 (congrArg Prod.fst he)
  · exact xCut_avoid i 2 (congrArg Prod.fst he)

def horizontalPath (i j : ℕ) (t : Interval) : Circle :=
  polygonCharacter P ⟨graphPoint (horizontalPoint i j t),horizontal_off i j t⟩
def verticalPath (i j : ℕ) (t : Interval) : Circle :=
  polygonCharacter P ⟨graphPoint (verticalPoint i j t),vertical_off i j t⟩

theorem horizontalPath_cont (i j : ℕ) : Continuous (horizontalPath i j) := by
  apply (polygonCharacter_continuous P).comp
  apply Continuous.subtype_mk
  apply graphPoint_continuous.comp
  unfold horizontalPoint mix
  fun_prop

theorem verticalPath_cont (i j : ℕ) : Continuous (verticalPath i j) := by
  apply (polygonCharacter_continuous P).comp
  apply Continuous.subtype_mk
  apply graphPoint_continuous.comp
  unfold verticalPoint mix
  fun_prop

def redGrid : Grid :=
  ⟨horizontalPath,verticalPath,horizontalPath_cont,verticalPath_cont⟩

def cellInside (i : Fin 3) (p : R2) : Prop :=
  xCut i.val≤p.1 ∧ p.1≤xCut (i.val+1) ∧ 100≤p.2 ∧ p.2≤120

theorem one_puncture (i k : Fin 3) : cellInside i (puncture k) ↔ i=k := by
  fin_cases i <;> fin_cases k <;> norm_num [cellInside,xCut,puncture]

theorem puncture_interior (i : Fin 3) :
    xCut i.val<(puncture i).1 ∧ (puncture i).1<xCut (i.val+1) ∧
      100<(puncture i).2 ∧ (puncture i).2<120 := by
  fin_cases i <;> norm_num [xCut,puncture]

theorem cell_no_other_punctures (i : Fin 3) (p : R2) (hp : cellInside i p)
    (hne : p≠puncture i) : graphPoint p∉range (polygonMap P) := by
  intro h
  have hb : inRectangle p :=
    ⟨(xCut_bounds i.val).1.trans hp.1,hp.2.1.trans (xCut_bounds (i.val+1)).2,
      hp.2.2.1,hp.2.2.2⟩
  rcases disk_intersections p hb h with h'|h'|h'
  · have hi : i=(0:Fin 3) := (one_puncture i 0).mp (by rw [← h']; exact hp)
    subst i
    exact hne h'
  · have hi : i=(1:Fin 3) := (one_puncture i 1).mp (by rw [← h']; exact hp)
    subst i
    exact hne h'
  · have hi : i=(2:Fin 3) := (one_puncture i 2).mp (by rw [← h']; exact hp)
    subst i
    exact hne h'

/-- The circulation along the genuine red graph perimeter is exactly
the sum of the three cell circulations, with each interior vertical
edge cancelled against the same path traversed in reverse. -/
theorem red_grid_sum :
    outerChange redGrid 3 1 =
      circulation redGrid 0 0+circulation redGrid 1 0+circulation redGrid 2 0 := by
  rw [← grid_stokes]
  simp [Finset.sum_range_succ]

#print axioms root_parameters
#print axioms disk_intersections
#print axioms horizontal_off
#print axioms vertical_off
#print axioms redGrid
#print axioms one_puncture
#print axioms puncture_interior
#print axioms cell_no_other_punctures
#print axioms red_grid_sum
end KnotGeometry.RedPunctureGrid
