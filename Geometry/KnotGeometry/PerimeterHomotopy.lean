import KnotGeometry.PuncturedGridDegree

/-! Homotopy invariance of the actual four-edge circulation.
A square lift gives the exact difference between the changes along
its two horizontal paths. For a homotopy of a rectangular perimeter,
the four endpoint terms cancel. No general degree or linking-number
axiom is needed. The character product and inversion rules also
follow directly from the real lifts. -/
noncomputable section
namespace KnotGeometry.PerimeterHomotopy
open Set BoundaryDegree GlobalFraming FramingWinding PuncturedGridDegree

theorem phaseChange_congr {f g : Interval → Circle} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t,f t=g t) :
    phaseChange f hf=phaseChange g hg := by
  have he : f=g := funext h
  subst g
  rfl

theorem phaseChange_const (w : Circle) :
    phaseChange (fun _ : Interval => w) continuous_const=0 := by
  rw [phaseChange_eq _ _ (fun _ => Complex.arg (w:ℂ)) continuous_const (fun _ => Circle.exp_arg _)]
  ring

theorem phaseChange_mul (f g : Interval → Circle) (hf : Continuous f) (hg : Continuous g) :
    phaseChange (fun t => f t*g t) (hf.mul hg)=phaseChange f hf+phaseChange g hg := by
  obtain ⟨a,ha,he⟩ := path_lift f hf
  obtain ⟨b,hb,hb'⟩ := path_lift g hg
  rw [phaseChange_eq _ _ (fun t => a t+b t) (ha.add hb)
    (fun t => by rw [unitExp_add,he,hb']),
    phaseChange_eq _ _ a ha he,phaseChange_eq _ _ b hb hb']
  ring

theorem phaseChange_inv (f : Interval → Circle) (hf : Continuous f) :
    phaseChange (fun t => (f t)⁻¹) hf.inv= -phaseChange f hf := by
  obtain ⟨a,ha,he⟩ := path_lift f hf
  have hi (t : Interval) : unitExp (-a t)=(f t)⁻¹ := by
    rw [show (-a t)=((-1:ℤ):ℝ)*a t by push_cast; ring,unitExp_zpow,zpow_neg_one,he]
  rw [phaseChange_eq _ _ (fun t => -a t) ha.neg hi,phaseChange_eq _ _ a ha he]
  ring

theorem phaseChange_exp (a : Interval → ℝ) (ha : Continuous a) :
    phaseChange (fun t => unitExp (a t)) (unitExp_continuous.comp ha)=a hi-a lo :=
  phaseChange_eq _ _ a ha (fun _ => rfl)

theorem phaseChange_zpow (f : Interval → Circle) (hf : Continuous f) (k : ℤ) :
    phaseChange (fun t => f t^k) (hf.zpow k)=(k:ℝ)*phaseChange f hf := by
  obtain ⟨a,ha,he⟩ := path_lift f hf
  rw [phaseChange_eq _ _ (fun t => (k:ℝ)*a t) (continuous_const.mul ha)
    (fun t => by rw [unitExp_zpow,he]),phaseChange_eq _ _ a ha he]
  ring

structure Square where
  map : Interval × Interval → Circle
  continuous_map : Continuous map

def atTime (F : Square) (s : Interval) (t : Interval) : Circle := F.map (s,t)
def atEnd (F : Square) (t : Interval) (s : Interval) : Circle := F.map (s,t)

theorem atTime_cont (F : Square) (s : Interval) : Continuous (atTime F s) :=
  F.continuous_map.comp (continuous_const.prodMk continuous_id)
theorem atEnd_cont (F : Square) (t : Interval) : Continuous (atEnd F t) :=
  F.continuous_map.comp (continuous_id.prodMk continuous_const)

def pathChange (F : Square) (s : Interval) : ℝ :=
  phaseChange (atTime F s) (atTime_cont F s)
def endChange (F : Square) (t : Interval) : ℝ :=
  phaseChange (atEnd F t) (atEnd_cont F t)

theorem square_change (F : Square) :
    pathChange F hi-pathChange F lo=endChange F hi-endChange F lo := by
  obtain ⟨a,ha,he⟩ := rectangle_lift F.map F.continuous_map
  have hPath (s : Interval) : pathChange F s=a (s,hi)-a (s,lo) :=
    phaseChange_eq _ _ (fun t => a (s,t))
      (ha.comp (continuous_const.prodMk continuous_id)) (fun t => he (s,t))
  have hEnd (t : Interval) : endChange F t=a (hi,t)-a (lo,t) :=
    phaseChange_eq _ _ (fun s => a (s,t))
      (ha.comp (continuous_id.prodMk continuous_const)) (fun s => he (s,t))
  rw [hPath,hPath,hEnd,hEnd]
  ring

structure Loop4 where
  bottom : Interval → Circle
  right : Interval → Circle
  top : Interval → Circle
  left : Interval → Circle
  bottom_cont : Continuous bottom
  right_cont : Continuous right
  top_cont : Continuous top
  left_cont : Continuous left
  br : bottom hi=right lo
  rt : right hi=top hi
  tl : top lo=left hi
  lb : left lo=bottom lo

def loopChange (L : Loop4) : ℝ :=
  phaseChange L.bottom L.bottom_cont+phaseChange L.right L.right_cont-
    phaseChange L.top L.top_cont-phaseChange L.left L.left_cont

/-- All four side homotopies use the same corner paths. The top and
left are parametrized in increasing coordinate order, so enter the
counterclockwise circulation with a minus sign. -/
structure Loop4Homotopy where
  bottom : Square
  right : Square
  top : Square
  left : Square
  br : ∀ s, bottom.map (s,hi)=right.map (s,lo)
  rt : ∀ s, right.map (s,hi)=top.map (s,hi)
  tl : ∀ s, top.map (s,lo)=left.map (s,hi)
  lb : ∀ s, left.map (s,lo)=bottom.map (s,lo)

def loopAt (H : Loop4Homotopy) (s : Interval) : Loop4 where
  bottom := atTime H.bottom s
  right := atTime H.right s
  top := atTime H.top s
  left := atTime H.left s
  bottom_cont := atTime_cont H.bottom s
  right_cont := atTime_cont H.right s
  top_cont := atTime_cont H.top s
  left_cont := atTime_cont H.left s
  br := H.br s
  rt := H.rt s
  tl := H.tl s
  lb := H.lb s

theorem loop_homotopy (H : Loop4Homotopy) : loopChange (loopAt H hi)=loopChange (loopAt H lo) := by
  have hB := square_change H.bottom
  have hR := square_change H.right
  have hT := square_change H.top
  have hL := square_change H.left
  have br : endChange H.bottom hi=endChange H.right lo :=
    phaseChange_congr _ _ H.br
  have rt : endChange H.right hi=endChange H.top hi :=
    phaseChange_congr _ _ H.rt
  have tl : endChange H.top lo=endChange H.left hi :=
    phaseChange_congr _ _ H.tl
  have lb : endChange H.left lo=endChange H.bottom lo :=
    phaseChange_congr _ _ H.lb
  change pathChange H.bottom hi+pathChange H.right hi-pathChange H.top hi-pathChange H.left hi=
    pathChange H.bottom lo+pathChange H.right lo-pathChange H.top lo-pathChange H.left lo
  linarith

theorem exp_loop_zero (a b c d : Interval → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hbr : a hi=b lo) (hrt : b hi=c hi) (htl : c lo=d hi) (hlb : d lo=a lo) :
    phaseChange (fun t => unitExp (a t)) (unitExp_continuous.comp ha)+
    phaseChange (fun t => unitExp (b t)) (unitExp_continuous.comp hb)-
    phaseChange (fun t => unitExp (c t)) (unitExp_continuous.comp hc)-
    phaseChange (fun t => unitExp (d t)) (unitExp_continuous.comp hd)=0 := by
  rw [phaseChange_exp a ha,phaseChange_exp b hb,phaseChange_exp c hc,phaseChange_exp d hd]
  linarith

#print axioms phaseChange_congr
#print axioms phaseChange_const
#print axioms phaseChange_mul
#print axioms phaseChange_inv
#print axioms phaseChange_exp
#print axioms phaseChange_zpow
#print axioms square_change
#print axioms loop_homotopy
#print axioms exp_loop_zero
end KnotGeometry.PerimeterHomotopy
