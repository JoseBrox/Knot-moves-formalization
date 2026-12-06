import KnotGeometry.SequentialGluing

/-! Associativity for nested, rather than simultaneous, gluing.
A region Y is glued to an exterior X along e,j; further pieces Z
attach to Y along f,k. Regrouping as X joined to the filled region
preserves the original representative maps. -/
noncomputable section
namespace KnotGeometry.NestedGluing

variable {X Y Z B C : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (e : B → X) (j : B → Y) (f : C → Y) (k : C → Z)

def afterInner (c : C) : Glued e j := Quot.mk _ (.inr (f c))
def afterOuter (b : B) : Glued f k := Quot.mk _ (.inl (j b))

abbrev Left := Glued (afterInner e j f) k
abbrev Right := Glued e (afterOuter j f k)

def rightX (x : X) : Right e j f k := Quot.mk _ (.inl x)
def rightY (y : Y) : Right e j f k := Quot.mk _ (.inr (Quot.mk _ (.inl y)))
def rightZ (z : Z) : Right e j f k := Quot.mk _ (.inr (Quot.mk _ (.inr z)))

def fromXY : Glued e j → Right e j f k :=
  Quot.lift (Sum.elim (rightX e j f k) (rightY e j f k))
    (by intro x y he; cases he with | join b => exact Quot.sound (Seam.join b))

theorem fromXY_continuous : Continuous (fromXY e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp continuous_inl,
      continuous_quot_mk.comp (continuous_inr.comp (continuous_quot_mk.comp continuous_inl))⟩)

def toRight : Left e j f k → Right e j f k :=
  Quot.lift (Sum.elim (fromXY e j f k) (rightZ e j f k))
    (by
      intro x y he
      cases he with
      | join c =>
        exact congrArg (fun q : Glued f k =>
          Quot.mk (Seam e (afterOuter j f k)) (.inr q)) (Quot.sound (Seam.join c)))

theorem toRight_continuous : Continuous (toRight e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨fromXY_continuous e j f k,
      continuous_quot_mk.comp (continuous_inr.comp (continuous_quot_mk.comp continuous_inr))⟩)

def leftX (x : X) : Left e j f k := Quot.mk _ (.inl (Quot.mk _ (.inl x)))
def leftY (y : Y) : Left e j f k := Quot.mk _ (.inl (Quot.mk _ (.inr y)))
def leftZ (z : Z) : Left e j f k := Quot.mk _ (.inr z)

def fromYZ : Glued f k → Left e j f k :=
  Quot.lift (Sum.elim (leftY e j f k) (leftZ e j f k))
    (by intro x y he; cases he with | join c => exact Quot.sound (Seam.join c))

theorem fromYZ_continuous : Continuous (fromYZ e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp (continuous_inl.comp (continuous_quot_mk.comp continuous_inr)),
      continuous_quot_mk.comp continuous_inr⟩)

def toLeft : Right e j f k → Left e j f k :=
  Quot.lift (Sum.elim (leftX e j f k) (fromYZ e j f k))
    (by
      intro x y he
      cases he with
      | join b =>
        exact congrArg (fun q : Glued e j =>
          Quot.mk (Seam (afterInner e j f) k) (.inl q)) (Quot.sound (Seam.join b)))

theorem toLeft_continuous : Continuous (toLeft e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp (continuous_inl.comp (continuous_quot_mk.comp continuous_inl)),
      fromYZ_continuous e j f k⟩)

theorem toLeft_toRight (x : Left e j f k) :
    toLeft e j f k (toRight e j f k x)=x := by
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl a => refine Quot.inductionOn a ?_; intro b; cases b <;> rfl
  | inr z => rfl

theorem toRight_toLeft (x : Right e j f k) :
    toRight e j f k (toLeft e j f k x)=x := by
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl a => rfl
  | inr a => refine Quot.inductionOn a ?_; intro b; cases b <;> rfl

def assoc : Left e j f k ≃ₜ Right e j f k where
  toFun := toRight e j f k
  invFun := toLeft e j f k
  left_inv := toLeft_toRight e j f k
  right_inv := toRight_toLeft e j f k
  continuous_toFun := toRight_continuous e j f k
  continuous_invFun := toLeft_continuous e j f k

theorem assoc_x (x : X) : assoc e j f k (leftX e j f k x)=rightX e j f k x := rfl
theorem assoc_y (y : Y) : assoc e j f k (leftY e j f k y)=rightY e j f k y := rfl
theorem assoc_z (z : Z) : assoc e j f k (leftZ e j f k z)=rightZ e j f k z := rfl

#print axioms fromXY_continuous
#print axioms toRight_continuous
#print axioms fromYZ_continuous
#print axioms toLeft_continuous
#print axioms toLeft_toRight
#print axioms toRight_toLeft
#print axioms assoc
#print axioms assoc_x
#print axioms assoc_y
#print axioms assoc_z
end KnotGeometry.NestedGluing
