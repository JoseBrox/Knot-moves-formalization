import KnotGeometry.LinkFilling

/-! Gluing several disjoint filling pieces can be performed in stages.
The result is a homeomorphism of the two independently defined quotient
topologies. Both maps are built on representatives, preserve the
specified exterior and filling-piece maps, and are inverse. This is
useful for relative surgery calculations and does not depend on the
particular attaching maps or on a diagram presentation. -/
noncomputable section
namespace KnotGeometry.SequentialGluing

variable {E V W A B : Type*}
  [TopologicalSpace E] [TopologicalSpace V] [TopologicalSpace W]
variable (e : A → E) (j : A → V) (f : B → E) (k : B → W)

abbrev Simultaneous :=
  Glued (Sum.elim e f) (Sum.elim (fun a => Sum.inl (j a)) (fun b => Sum.inr (k b)))
def afterAttach (b : B) : Glued e j := Quot.mk _ (.inl (f b))
abbrev Sequential := Glued (afterAttach e j f) k

def inExterior (x : E) : Simultaneous e j f k := Quot.mk _ (.inl x)
def inFirst (x : V) : Simultaneous e j f k := Quot.mk _ (.inr (.inl x))
def inSecond (x : W) : Simultaneous e j f k := Quot.mk _ (.inr (.inr x))

def firstToSim : Glued e j → Simultaneous e j f k :=
  Quot.lift (Sum.elim (inExterior e j f k) (inFirst e j f k)) (by
    intro x y h
    cases h with
    | join a => exact Quot.sound (Seam.join (Sum.inl a)))

theorem firstToSim_continuous : Continuous (firstToSim e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp continuous_inl,
      continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩)

def toSim : Sequential e j f k → Simultaneous e j f k :=
  Quot.lift (Sum.elim (firstToSim e j f k) (inSecond e j f k)) (by
    intro x y h
    cases h with
    | join a => exact Quot.sound (Seam.join (Sum.inr a)))

theorem toSim_continuous : Continuous (toSim e j f k) :=
  continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨firstToSim_continuous e j f k,
      continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩)

def seqExterior (x : E) : Sequential e j f k := Quot.mk _ (.inl (Quot.mk _ (.inl x)))
def seqFirst (x : V) : Sequential e j f k := Quot.mk _ (.inl (Quot.mk _ (.inr x)))
def seqSecond (x : W) : Sequential e j f k := Quot.mk _ (.inr x)

def toSeq : Simultaneous e j f k → Sequential e j f k :=
  Quot.lift (Sum.elim (seqExterior e j f k)
    (Sum.elim (seqFirst e j f k) (seqSecond e j f k))) (by
    intro x y h
    cases h with
    | join a =>
      cases a with
      | inl a =>
        exact congrArg (fun q : Glued e j => Quot.mk (Seam (afterAttach e j f) k) (.inl q))
          (Quot.sound (Seam.join a))
      | inr b => exact Quot.sound (Seam.join b))

theorem toSeq_continuous : Continuous (toSeq e j f k) := by
  apply continuous_quot_lift
  apply continuous_sum_dom.mpr
  refine ⟨continuous_quot_mk.comp (continuous_inl.comp (continuous_quot_mk.comp continuous_inl)),?_⟩
  apply continuous_sum_dom.mpr
  exact ⟨continuous_quot_mk.comp (continuous_inl.comp (continuous_quot_mk.comp continuous_inr)),
    continuous_quot_mk.comp continuous_inr⟩

theorem toSim_toSeq (x : Simultaneous e j f k) :
    toSim e j f k (toSeq e j f k x)=x := by
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl a => rfl
  | inr a => cases a <;> rfl

theorem toSeq_toSim (x : Sequential e j f k) :
    toSeq e j f k (toSim e j f k x)=x := by
  refine Quot.inductionOn x ?_
  intro y
  cases y with
  | inl a =>
    refine Quot.inductionOn a ?_
    intro z
    cases z <;> rfl
  | inr a => rfl

def stagedHomeo : Simultaneous e j f k ≃ₜ Sequential e j f k where
  toFun := toSeq e j f k
  invFun := toSim e j f k
  left_inv := toSim_toSeq e j f k
  right_inv := toSeq_toSim e j f k
  continuous_toFun := toSeq_continuous e j f k
  continuous_invFun := toSim_continuous e j f k

theorem staged_exterior (x : E) :
    stagedHomeo e j f k (inExterior e j f k x)=seqExterior e j f k x := rfl
theorem staged_first (x : V) :
    stagedHomeo e j f k (inFirst e j f k x)=seqFirst e j f k x := rfl
theorem staged_second (x : W) :
    stagedHomeo e j f k (inSecond e j f k x)=seqSecond e j f k x := rfl

#print axioms firstToSim_continuous
#print axioms toSim_continuous
#print axioms toSeq_continuous
#print axioms toSim_toSeq
#print axioms toSeq_toSim
#print axioms stagedHomeo
#print axioms staged_exterior
#print axioms staged_first
#print axioms staged_second
end KnotGeometry.SequentialGluing
