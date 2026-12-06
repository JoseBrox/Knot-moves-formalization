import KnotGeometry.RectilinearFrames

/-! Actual simultaneous reference tubes for a finite collection of components
of a checked polygonal link. Compactness is used for the entire solid tori,
not just for their core curves. The radius can additionally be chosen inside
any prescribed open neighborhood of the selected cores. These are reference
parametrizations; their numerical preferred-longitude coefficients are not
inferred from the combinatorial diagram. -/
noncomputable section
namespace KnotGeometry.LinkReferenceTubes
open Set PolygonCycle PolygonRealization FramedTubes FramingCoordinates
open MiterTube
open scoped Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem finite_radius {I : Type*} [Fintype I] (f : I → ℝ)
    (hp : ∀ i, 0<f i) : ∃ ε : ℝ, 0<ε ∧ ∀ i, ε≤f i := by
  classical
  have H (s : Finset I) : ∃ ε : ℝ, 0<ε ∧ ∀ i ∈ s, ε≤f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨e,he,h⟩ := ih
      refine ⟨min e (f a),lt_min he (hp a),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨e,he,h⟩ := H Finset.univ
  exact ⟨e,he,fun i => h i (Finset.mem_univ _)⟩

/-- Compact pair separation for arbitrary continuous families. Keeping the
functions abstract prevents unfolding the dependent polygon charts during
topological elaboration. -/
theorem compact_pair_bound {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] [T2Space Y] (F G : ℝ × K → Y)
    (hF : Continuous F) (hG : Continuous G)
    (h0 : ∀ t u : K, F (0,t)≠G (0,u)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, 0<ρ → ρ≤ε → ∀ t u : K, F (ρ,t)≠G (ρ,u) := by
  let B : Set (ℝ × (K × K)) :=
    {x | F (x.1,x.2.1)=G (x.1,x.2.2)}
  have hB : IsClosed B := isClosed_eq
    (hF.comp (continuous_fst.prodMk continuous_snd.fst))
    (hG.comp (continuous_fst.prodMk continuous_snd.snd))
  have hz (x : K × K) : (0,x)∉B := h0 x.1 x.2
  obtain ⟨e,he,h⟩ := small_parameter B hB hz
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr t u huv
  have hρ : |ρ|<e := by rw [abs_of_pos hp]; linarith
  exact h ρ hρ (t,u) huv

variable {L : Link} {I : Type*} [Fintype I]
variable (idx : I → Component L) (hi : Function.Injective idx)
variable (good : Good L)
variable (hc : ∀ i, RectilinearFrames.check (L.get (idx i))=true)

def eval (i : I) (ρ : ℝ) (t : Torus) : R3 :=
  tube (RectilinearFrames.frames _ (hc i)) ρ t

def core (i : I) (w : Circle) : R3 :=
  linkMap L ⟨idx i,(domainHomeo (L.get (idx i)).n).symm w⟩

theorem eval_joint (i : I) :
    Continuous (fun x : ℝ × Torus => eval idx hc i x.1 x.2) :=
  tube_joint _

theorem eval_zero (i : I) (t : Torus) : eval idx hc i 0 t=core idx i t.2 :=
  spatial_zero _ _ _

theorem eval_core (i : I) (ρ : ℝ) (w : Circle) :
    eval idx hc i ρ (zeroDisk,w)=core idx i w :=
  tube_core _ _ _

include good in
theorem polygon_injective (i : I) :
    Function.Injective (polygonMap (L.get (idx i))) := by
  intro p q h
  have he := linkMap_injective L good
    (show linkMap L ⟨idx i,p⟩=linkMap L ⟨idx i,q⟩ from h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

include hi good in
theorem core_distinct (i j : I) (w v : Circle)
    (h : core idx i w=core idx j v) : i=j :=
  hi (congrArg Sigma.fst (linkMap_injective L good h))

include good in
theorem component_bound (i : I) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, 0<ρ → ρ≤ε →
      Function.Injective (eval idx hc i ρ) ∧ IsOpen (eval idx hc i ρ '' tubeInterior) := by
  obtain ⟨e,he,_,h⟩ := framed_tube_exists (RectilinearFrames.frames _ (hc i))
    (polygon_injective idx good i)
  exact ⟨e,he,h⟩

include hi good in
theorem pair_bound (i j : I) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, 0<ρ → ρ≤ε → ∀ t u : Torus,
      eval idx hc i ρ t=eval idx hc j ρ u → i=j := by
  classical
  by_cases heq : i=j
  · exact ⟨1,by norm_num,fun _ _ _ _ _ _ => heq⟩
  let F : ℝ × Torus → R3 := fun x => eval idx hc i x.1 x.2
  let G : ℝ × Torus → R3 := fun x => eval idx hc j x.1 x.2
  have hz (t u : Torus) : F (0,t)≠G (0,u) := by
    intro h
    change eval idx hc i 0 t=eval idx hc j 0 u at h
    rw [eval_zero idx hc i t,eval_zero idx hc j u] at h
    exact heq (core_distinct idx hi good i j t.2 u.2 h)
  obtain ⟨ε,hε,h⟩ := compact_pair_bound F G (eval_joint idx hc i) (eval_joint idx hc j) hz
  exact ⟨ε,hε,fun ρ hp hr t u huv => (h ρ hp hr t u huv).elim⟩

include hi good in
theorem system_radius :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, 0<ρ → ρ≤ε →
      (∀ i, Function.Injective (eval idx hc i ρ) ∧
        IsOpen (eval idx hc i ρ '' tubeInterior)) ∧
      (∀ i j t u, eval idx hc i ρ t=eval idx hc j ρ u → i=j) := by
  classical
  choose d hd hsmall using component_bound idx good hc
  choose e he hpair using pair_bound idx hi good hc
  obtain ⟨a,ha,haa⟩ := finite_radius d hd
  obtain ⟨b,hb,hbb⟩ := finite_radius (fun p : I × I => e p.1 p.2)
    (fun p => he p.1 p.2)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro ρ hp hr
  exact ⟨fun i => hsmall i ρ hp (hr.trans ((min_le_left _ _).trans (haa i))),
    fun i j t u h => hpair i j ρ hp
      (hr.trans ((min_le_right _ _).trans (hbb (i,j)))) t u h⟩

theorem open_bound (O : Set R3) (ho : IsOpen O)
    (hcore : ∀ i w, core idx i w ∈ O) (i : I) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ρ : ℝ, 0<ρ → ρ≤ε → ∀ t : Torus,
      eval idx hc i ρ t ∈ O := by
  let B : Set (ℝ × Torus) := {x | eval idx hc i x.1 x.2 ∉ O}
  have hB : IsClosed B := ho.isClosed_compl.preimage (eval_joint idx hc i)
  have h0 (x : Torus) : (0,x)∉B := by
    intro h
    change eval idx hc i 0 x∉O at h
    rw [eval_zero] at h
    exact h (hcore i x.2)
  obtain ⟨e,he,h⟩ := small_parameter B hB h0
  refine ⟨e/2,by positivity,?_⟩
  intro ρ hp hr t
  have hρ : |ρ|<e := by rw [abs_of_pos hp]; linarith
  by_contra ht
  exact h ρ hρ t ht

include hi good in
/-- All the selected reference tubes can simultaneously be fitted inside an
open region containing their cores. In particular every other component
of the link may be excluded by choosing the region appropriately. -/
theorem reference_system (O : Set R3) (ho : IsOpen O)
    (hcore : ∀ i w, core idx i w ∈ O) :
    ∃ (ρ : ℝ) (Q : FramedTubes R3 I), 0<ρ ∧
      (∀ i t, Q.tube i t=eval idx hc i ρ t) ∧
      (∀ i w, Q.tube i (zeroDisk,w)=core idx i w) ∧
      (∀ i t, Q.tube i t∈O) := by
  classical
  obtain ⟨e,he,hs⟩ := system_radius idx hi good hc
  choose f hf hfit using open_bound idx hc O ho hcore
  obtain ⟨a,ha,haa⟩ := finite_radius f hf
  let ρ := min a e
  have hp : 0<ρ := lt_min ha he
  obtain ⟨hindividual,hpair⟩ := hs ρ hp (min_le_right _ _)
  let Q : FramedTubes R3 I :=
    { tube := fun i => eval idx hc i ρ
      continuous_tube := fun i => tube_continuous _ _
      injective_tube := fun i => (hindividual i).1
      component_of_eq := fun {i j t u} h => hpair i j t u h
      interior_open := fun i => (hindividual i).2 }
  exact ⟨ρ,Q,hp,fun _ _ => rfl,fun i w => eval_core idx hc i ρ w,
    fun i t => hfit i ρ hp ((min_le_left _ _).trans (haa i)) t⟩

end KnotGeometry.LinkReferenceTubes

namespace KnotGeometry.Figure2ReferenceTubes
open PolygonRealization Figure2Realizations FramedTubes FramingCoordinates
open LinkReferenceTubes
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem framesA : ∀ i : Component panelA, RectilinearFrames.check (panelA.get i)=true := by
  decide +kernel
theorem framesB : ∀ i : Component panelB, RectilinearFrames.check (panelB.get i)=true := by
  decide +kernel
theorem framesC : ∀ i : Component panelC, RectilinearFrames.check (panelC.get i)=true := by
  decide +kernel
theorem framesD : ∀ i : Component panelD, RectilinearFrames.check (panelD.get i)=true := by
  decide +kernel
theorem framesTwistedC : ∀ i : Component twistedC, RectilinearFrames.check (twistedC.get i)=true := by
  decide +kernel
theorem framesCommonBC : ∀ i : Component commonBC, RectilinearFrames.check (commonBC.get i)=true := by
  decide +kernel

theorem full_link_reference {L : Link} (h : Good L)
    (hc : ∀ i : Component L, RectilinearFrames.check (L.get i)=true) :
    ∃ Q : FramedTubes R3 (Component L), ∀ i w, Q.tube i (zeroDisk,w)=core id i w := by
  obtain ⟨_,Q,_,_,hQ,_⟩ := reference_system (fun i : Component L => i)
    Function.injective_id h hc Set.univ isOpen_univ (fun _ _ => Set.mem_univ _)
  exact ⟨Q,hQ⟩

theorem panelA_reference :
    ∃ Q : FramedTubes R3 (Component panelA), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference panelA_realized.good framesA
theorem panelB_reference :
    ∃ Q : FramedTubes R3 (Component panelB), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference panelB_realized.good framesB
theorem panelC_reference :
    ∃ Q : FramedTubes R3 (Component panelC), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference panelC_realized.good framesC
theorem panelD_reference :
    ∃ Q : FramedTubes R3 (Component panelD), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference panelD_realized.good framesD
theorem twistedC_reference :
    ∃ Q : FramedTubes R3 (Component twistedC), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference twistedC_realized.good framesTwistedC
theorem commonBC_reference :
    ∃ Q : FramedTubes R3 (Component commonBC), ∀ i w, Q.tube i (zeroDisk,w)=core id i w :=
  full_link_reference commonBC_realized.good framesCommonBC

end KnotGeometry.Figure2ReferenceTubes

#print axioms KnotGeometry.LinkReferenceTubes.finite_radius
#print axioms KnotGeometry.LinkReferenceTubes.eval_joint
#print axioms KnotGeometry.LinkReferenceTubes.eval_zero
#print axioms KnotGeometry.LinkReferenceTubes.eval_core
#print axioms KnotGeometry.LinkReferenceTubes.polygon_injective
#print axioms KnotGeometry.LinkReferenceTubes.core_distinct
#print axioms KnotGeometry.LinkReferenceTubes.component_bound
#print axioms KnotGeometry.LinkReferenceTubes.pair_bound
#print axioms KnotGeometry.LinkReferenceTubes.system_radius
#print axioms KnotGeometry.LinkReferenceTubes.open_bound
#print axioms KnotGeometry.LinkReferenceTubes.reference_system
#print axioms KnotGeometry.Figure2ReferenceTubes.framesA
#print axioms KnotGeometry.Figure2ReferenceTubes.framesB
#print axioms KnotGeometry.Figure2ReferenceTubes.framesC
#print axioms KnotGeometry.Figure2ReferenceTubes.framesD
#print axioms KnotGeometry.Figure2ReferenceTubes.framesTwistedC
#print axioms KnotGeometry.Figure2ReferenceTubes.framesCommonBC
#print axioms KnotGeometry.Figure2ReferenceTubes.full_link_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.panelA_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.panelB_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.panelC_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.panelD_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.twistedC_reference
#print axioms KnotGeometry.Figure2ReferenceTubes.commonBC_reference
