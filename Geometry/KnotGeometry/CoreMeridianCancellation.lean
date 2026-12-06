import KnotGeometry.CoreMeridianTube
import KnotGeometry.CutRestore
import KnotGeometry.DisjointPairFilling

/-! Actual simultaneous surgery on a core and the meridian tube
pulled back through its exterior exchange. The first filling
restores the original core while carrying the other tube to the
given parallel tube. The resulting second filling is identified
relative to the full outer boundary, not just as an abstract
homeomorphism type. -/
noncomputable section
namespace KnotGeometry.CoreMeridianCancellation
open Set FramedTubes CoreTubeFilling CoreMeridianTube
open SequentialGluing DisjointPairFilling

variable (r : ℝ) (hr : 0<r) (hr' : r<1)
variable (P : FramedTubes Torus Unit)
variable (hP : ∀ x : Torus,r<‖(P.tube () x).1.val‖)

local notation "L" => coreTube r hr hr'
local notation "M" => meridianTube r hr hr' P hP
local notation "hd" => core_disjoint_meridian r hr hr' P hP
local notation "F" => exchangeHomeo r hr hr'

def toE (U : Set Torus) (x : Cut ((L).removed∪U)) : E r hr hr' :=
  ⟨x.val,fun hp => x.property (Or.inl hp)⟩

def nested (U : Set Torus) :
    Cut ((L).removed∪U) ≃ₜ Cut ((Subtype.val : E r hr hr' → Torus) ⁻¹' U) where
  toFun x := ⟨toE r hr hr' U x,fun hp => x.property (Or.inr hp)⟩
  invFun x := ⟨x.val.val,fun hp => hp.elim x.val.property x.property⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem moved_parallel :
    movedSet F ((Subtype.val : E r hr hr' → Torus) ⁻¹' (M).removed) =
      (Subtype.val : E r hr hr' → Torus) ⁻¹' P.removed := by
  ext x
  constructor
  · intro hx
    change (angularExchange r hr hr' x).val∈(M).removed at hx
    obtain ⟨i,t,ht,he⟩ := (mem_removed M _).mp hx
    cases i
    have hh : meridianE r hr hr' P hP t=angularExchange r hr hr' x := Subtype.ext he
    have hh' := congrArg (angularExchange r hr hr') hh
    rw [exchange_meridian,exchange_involutive] at hh'
    exact (mem_removed P x.val).mpr ⟨(),t,ht,congrArg Subtype.val hh'⟩
  · intro hx
    change x.val∈P.removed at hx
    obtain ⟨i,t,ht,he⟩ := (mem_removed P _).mp hx
    cases i
    have hh : parallelE r hr hr' P hP t=x := Subtype.ext he
    change (angularExchange r hr hr' x).val∈(M).removed
    rw [← hh,exchange_parallel]
    exact (mem_removed M _).mpr ⟨(),t,ht,rfl⟩

def commonSwap : CommonExterior L M ≃ₜ CommonExterior L P :=
  (nested r hr hr' (M).removed).trans
    ((cutHomeo F ((Subtype.val : E r hr hr' → Torus) ⁻¹' (M).removed)).trans
      ((cutEq (moved_parallel r hr hr' P hP)).trans (nested r hr hr' P.removed).symm))

theorem commonSwap_value (x : CommonExterior L M) :
    (commonSwap r hr hr' P hP x).val=
      (angularExchange r hr hr' (toE r hr hr' (M).removed x)).val := by
  change ((cutEq (moved_parallel r hr hr' P hP)
    (cutHomeo F ((Subtype.val : E r hr hr' → Torus) ⁻¹' (M).removed)
      (nested r hr hr' (M).removed x))).val).val=_
  rw [cutEq_val]
  rfl

include hP in
theorem old_avoids (i : Unit) (x : Torus) : (L).tube i x∉P.removed := by
  cases i
  exact left_off L P (core_disjoint_parallel r hr hr' P hP) x

theorem first_seam (b : Port Unit) :
    commonSwap r hr hr' P hP (leftAttach L M hd b)=
      CutRestore.original L P.removed (old_avoids r hr hr' P hP) b := by
  apply Subtype.ext
  rw [commonSwap_value]
  exact congrArg Subtype.val (exchange_seam r hr hr' b)

def firstFilling :
    Glued (leftAttach L M hd) pieceInclusion ≃ₜ Exterior P :=
  (changeGluingBetween _ _ _ (commonSwap r hr hr' P hP) (first_seam r hr hr' P hP)).trans
    (CutRestore.restoreCut L P.removed (old_avoids r hr hr' P hP) P.removed_open)

theorem first_exterior_value (x : CommonExterior L M) :
    (firstFilling r hr hr' P hP (Quot.mk _ (.inl x))).val=
      (angularExchange r hr hr' (toE r hr hr' (M).removed x)).val :=
  commonSwap_value r hr hr' P hP x

theorem second_seam (b : Port Unit) :
    firstFilling r hr hr' P hP
      (afterAttach (leftAttach L M hd) pieceInclusion (rightAttach L M hd) b)=
      P.surgeryAttach b := by
  apply Subtype.ext
  change (firstFilling r hr hr' P hP (Quot.mk _ (.inl (rightAttach L M hd b)))).val=_
  rw [first_exterior_value]
  rcases b with ⟨⟨⟩,v,u⟩
  exact congrArg Subtype.val (exchange_meridian r hr hr' P hP (fillingInclusion (u,v)))

def cancelToParallel :
    Filled (pair L M hd) ≃ₜ Filled P :=
  (stagedFilling L M hd).trans
    (changeGluingBetween _ _ _ (firstFilling r hr hr' P hP) (second_seam r hr hr' P hP))

theorem cancel_exterior (x : Exterior (pair L M hd)) :
    ∃ p : Exterior P,
      p.val=(angularExchange r hr hr' (toE r hr hr' (M).removed (exterior L M hd x))).val ∧
      cancelToParallel r hr hr' P hP (Quot.mk _ (.inl x))=Quot.mk _ (.inl p) := by
  let p := firstFilling r hr hr' P hP (Quot.mk _ (.inl (exterior L M hd x)))
  exact ⟨p,first_exterior_value r hr hr' P hP _,rfl⟩

theorem exchange_outer (x : E r hr hr') (b : Boundary) (hx : x.val=fillingInclusion b) :
    (angularExchange r hr hr' x).val=fillingInclusion (swap b) := by
  have he : x=outerBoundary r hr hr' b := Subtype.ext hx
  rw [he]
  exact coreFilled_outer r hr hr' b

variable (hInside : ∀ x : Torus,‖(P.tube () x).1.val‖<1)

def outerSource (b : Boundary) : Exterior (pair L M hd) := by
  refine ⟨fillingInclusion b,?_⟩
  rw [pair_removed]
  intro hx
  rcases hx with hx|hx
  · have hh := (core_removed r hr hr' _).mp hx
    change ‖b.1.val‖<r at hh
    rw [circleNorm] at hh
    linarith
  · obtain ⟨i,x,_,he⟩ := (mem_removed M _).mp hx
    cases i
    have hh := meridian_radius r hr hr' P hP x
    rw [he] at hh
    change ‖b.1.val‖=‖(P.tube () x).1.val‖ at hh
    rw [circleNorm] at hh
    linarith [hInside x]

theorem cancel_outer_point (b : Boundary) :
    ∃ p : Exterior P,p.val=fillingInclusion (swap b) ∧
      cancelToParallel r hr hr' P hP (Quot.mk _ (.inl (outerSource r hr hr' P hP hInside b)))=
        Quot.mk _ (.inl p) := by
  obtain ⟨p,hp,he⟩ := cancel_exterior r hr hr' P hP (outerSource r hr hr' P hP hInside b)
  refine ⟨p,?_,he⟩
  rw [hp]
  apply exchange_outer
  change (exterior L M hd (outerSource r hr hr' P hP hInside b)).val=fillingInclusion b
  rw [exterior_val]
  rfl

section Parallel
variable (s : ℝ) (hs : 0<s) (hs' : s<1)
variable (H : Disk ≃ₜ Disk)
variable (hH : ∀ w : Circle,H (asDisk w)=asDisk w)
variable (hOut : ∀ x : Torus,r<‖((parallelTube s hs hs' H).tube () x).1.val‖)
variable (hIn : ∀ x : Torus,‖((parallelTube s hs hs' H).tube () x).1.val‖<1)

local notation "P'" => parallelTube s hs hs' H
local notation "M'" => meridianTube r hr hr' P' hOut
local notation "hd'" => core_disjoint_meridian r hr hr' P' hOut

/-- Two simultaneously embedded tubes, a core and the geometric
meridian, cancel relative to the full outer boundary. -/
def relativeCancel : Filled (pair L M' hd') ≃ₜ Torus :=
  (cancelToParallel r hr hr' P' hOut).trans (parallelFilled s hs hs' H)

include hH in
theorem relativeCancel_outer (b : Boundary) :
    relativeCancel r hr hr' s hs hs' H hOut
      (Quot.mk _ (.inl (outerSource r hr hr' P' hOut hIn b)))=fillingInclusion b := by
  obtain ⟨p,hp,he⟩ := cancel_outer_point r hr hr' P' hOut hIn b
  obtain ⟨z,hz,hclass⟩ := parallelOuter_point s hs hs' H hH (swap b)
  have heq : p=z := Subtype.ext (hp.trans hz.symm)
  rw [relativeCancel,Homeomorph.trans_apply,he,heq,← hclass,parallelFilled_outer]
  rfl
end Parallel

#print axioms nested
#print axioms moved_parallel
#print axioms commonSwap
#print axioms commonSwap_value
#print axioms first_seam
#print axioms firstFilling
#print axioms first_exterior_value
#print axioms second_seam
#print axioms cancelToParallel
#print axioms cancel_exterior
#print axioms outerSource
#print axioms cancel_outer_point
#print axioms relativeCancel
#print axioms relativeCancel_outer
end KnotGeometry.CoreMeridianCancellation
