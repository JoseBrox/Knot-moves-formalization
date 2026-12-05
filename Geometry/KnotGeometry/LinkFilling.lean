import KnotGeometry.Surgery

/-!
Topological blow-down with other filling attachments present. Delete
an arbitrary specified set from the solid-torus exterior, transport the
deleted set and the other attaching maps through the actual disk twist,
and use the meridional attachment on the distinguished boundary.

This proves a quotient-space homeomorphism. It does not assert that a
Gauss diagram determines the deleted set or that transported framings
have a particular integer coefficient.
-/

noncomputable section

namespace KnotGeometry

section Between

variable {E E' V B : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace V]

def changeSumBetween (F : E ≃ₜ E') : E ⊕ V → E' ⊕ V :=
  Sum.elim (fun x => .inl (F x)) Sum.inr

theorem continuous_changeSumBetween (F : E ≃ₜ E') :
    Continuous (changeSumBetween (V := V) F) := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_inl.comp F.continuous,continuous_inr⟩

def changeMapBetween (e : B → E) (e' : B → E') (j : B → V)
    (F : E ≃ₜ E') (h : ∀ b, F (e b) = e' b) :
    Glued e j → Glued e' j :=
  Quot.lift (fun x => Quot.mk _ (changeSumBetween F x)) (by
    intro x y he
    cases he with
    | join b =>
      change Quot.mk (Seam e' j) (.inl (F (e b))) =
        Quot.mk (Seam e' j) (.inr (j b))
      rw [h]
      exact Quot.sound (Seam.join b))

theorem continuous_changeMapBetween (e : B → E) (e' : B → E')
    (j : B → V) (F : E ≃ₜ E') (h : ∀ b, F (e b) = e' b) :
    Continuous (changeMapBetween e e' j F h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_changeSumBetween F))

/-- The exterior need not have the same underlying type after transport. -/
def changeGluingBetween (e : B → E) (e' : B → E') (j : B → V)
    (F : E ≃ₜ E') (h : ∀ b, F (e b) = e' b) :
    Glued e j ≃ₜ Glued e' j := by
  have hi : ∀ b, F.symm (e' b) = e b := by
    intro b
    rw [← h]
    exact F.symm_apply_apply _
  refine ⟨⟨changeMapBetween e e' j F h,changeMapBetween e' e j F.symm hi,?_,?_⟩,
    continuous_changeMapBetween e e' j F h,
    continuous_changeMapBetween e' e j F.symm hi⟩
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [changeMapBetween,changeSumBetween]
  · intro q
    refine Quot.inductionOn q ?_
    intro x
    cases x <;> simp [changeMapBetween,changeSumBetween]

end Between

/-- The actual subspace remaining after deletion of a set. -/
abbrev Cut {X : Type*} (U : Set X) := {x : X // x ∉ U}

def movedSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (U : Set X) : Set Y := F.symm ⁻¹' U

theorem movedSet_eq_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (U : Set X) : movedSet F U = F '' U := by
  ext y
  constructor
  · intro hy
    exact ⟨F.symm y,hy,F.apply_symm_apply y⟩
  · rintro ⟨x,hx,rfl⟩
    change F.symm (F x) ∈ U
    rwa [F.symm_apply_apply]

/-- Restrict an actual homeomorphism to a complement, with the deleted
set transported to its actual image. -/
def cutHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X ≃ₜ Y) (U : Set X) : Cut U ≃ₜ Cut (movedSet F U) := by
  let f : Cut U → Cut (movedSet F U) := fun x =>
    ⟨F x,by
      change F.symm (F x) ∉ U
      rw [F.symm_apply_apply]
      exact x.property⟩
  let g : Cut (movedSet F U) → Cut U := fun y => ⟨F.symm y,y.property⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    exact F.symm_apply_apply _
  · intro y
    apply Subtype.ext
    exact F.apply_symm_apply _
  · exact (F.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (F.symm.continuous.comp continuous_subtype_val).subtype_mk _

def plusCut (U : Set Torus) (h : ∀ b, plusOne b ∉ U) (b : Boundary) :
    Cut U := ⟨plusOne b,h b⟩

def meridionalCut (U : Set Torus) (h : ∀ b, plusOne b ∉ U) (b : Boundary) :
    Cut (movedSet twist U) :=
  ⟨meridional b,by
    change twist.symm (meridional b) ∉ U
    exact h b⟩

theorem twist_plusCut (U : Set Torus) (h : ∀ b, plusOne b ∉ U) (b : Boundary) :
    cutHomeo twist U (plusCut U h b) = meridionalCut U h b := by
  apply Subtype.ext
  exact twist.apply_symm_apply (meridional b)

/-- A distinguished filling torus and any other collection of filling
pieces, represented by a topological sum. -/
def bothInclusions {B V : Type*} (j : B → V) : Boundary ⊕ B → Torus ⊕ V :=
  Sum.elim (fun b => .inl (fillingInclusion b)) (fun b => .inr (j b))

/-- Actual +1 blow-down filling equivalence with other attachments
present. The other attaching maps are transported by the complement
homeomorphism; their numerical surgery slopes require a separate
framing-change proof. U may represent interiors of disjoint link
neighborhoods in the exterior. No such geometric identification is
asserted for an arbitrary set U. -/
def plusOneWithOthers {B V : Type*} [TopologicalSpace V]
    (U : Set Torus) (h : ∀ b, plusOne b ∉ U)
    (e : B → Cut U) (j : B → V) :
    Glued (Sum.elim (plusCut U h) e) (bothInclusions j) ≃ₜ
    Glued (Sum.elim (meridionalCut U h) (fun b => cutHomeo twist U (e b)))
      (bothInclusions j) := by
  apply changeGluingBetween _ _ _ (cutHomeo twist U)
  intro b
  cases b with
  | inl b => exact twist_plusCut U h b
  | inr b => rfl

#print axioms changeGluingBetween
#print axioms movedSet_eq_image
#print axioms cutHomeo
#print axioms plusOneWithOthers

end KnotGeometry
