import KnotGeometry.StagedTubeSystem
import KnotGeometry.CoreTubeFilling
import KnotGeometry.MiterTube

/-! Pull back an actual parametrized retained tube from the strict exterior
of the attached solid torus, including its whole framing. A compact core
in the strict exterior admits a uniform radial restriction of its existing
tube in that exterior. No independent normal framing is substituted. -/
noncomputable section
namespace KnotGeometry.ExteriorTubePullback
open Set FramedTubes CoreTubeFilling FramingCoordinates
open scoped Topology
set_option maxHeartbeats 6000000

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (L : FramedTubes X Unit)

def filler (v : Piece Unit) : Filled L := Quot.mk _ (.inr v)

def free : Set X := (range (L.tube ()))ᶜ

def safe : Set (Filled L) := (range (filler L))ᶜ

theorem free_open : IsOpen (free L) :=
  (isCompact_range (L.continuous_tube ())).isClosed.isOpen_compl

theorem filler_continuous : Continuous (filler L) :=
  continuous_quot_mk.comp continuous_inr

theorem safe_open : IsOpen (safe L) := by
  letI : T2Space (Filled L) := ClosedSeam.filling_hausdorff L
  exact (isCompact_range (filler_continuous L)).isClosed.isOpen_compl

abbrev Free := ↥(free L)
abbrev Safe := ↥(safe L)

def extPoint (x : Free L) : Exterior L :=
  ⟨x.val,by
    intro h
    obtain ⟨i,t,_,he⟩ := (mem_removed L _).mp h
    cases i
    exact x.property ⟨t,he⟩⟩

def enter (x : Free L) : Filled L := Quot.mk _ (.inl (extPoint L x))

theorem enter_continuous : Continuous (enter L) :=
  continuous_quot_mk.comp (continuous_inl.comp (continuous_subtype_val.subtype_mk _))

theorem enter_injective : Function.Injective (enter L) := by
  intro x y he
  have h := StagedTubeSystem.outside_injective L he
  exact Subtype.ext (congrArg (fun x : Exterior L => x.val) h)

theorem enter_safe (x : Free L) : enter L x∈safe L := by
  rintro ⟨v,hv⟩
  have he : enter L x=filler L v := hv.symm
  obtain ⟨b,hb,_⟩ := DetourDisk.cross_exact L.surgeryAttach pieceInclusion
    (DetourDisk.attach_injective L) DetourDisk.piece_injective he
  rcases b with ⟨⟨⟩,b⟩
  exact x.property ⟨fillingInclusion (b.2,b.1),congrArg (fun y : Exterior L => y.val) hb⟩

theorem safe_range : range (enter L)=safe L := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact enter_safe L x
  · intro y hy
    revert hy
    refine Quot.inductionOn y ?_
    intro q hq
    cases q with
    | inr v => exact (hq ⟨v,rfl⟩).elim
    | inl x =>
      have hx : x.val∈free L := by
        rintro ⟨t,ht⟩
        have hn : ‖t.1.val‖=1 := le_antisymm (diskNorm t.1)
          (le_of_not_gt (fun hl => x.property ((mem_removed L _).mpr ⟨(),t,hl,ht⟩)))
        let b : Port Unit := ((),t.2,circleOf t.1.val hn)
        have he : L.surgeryAttach b=x := by
          apply Subtype.ext
          change L.tube () (fillingInclusion (b.2.2,b.2.1))=x.val
          have hh : fillingInclusion (b.2.2,b.2.1)=t := Prod.ext (Subtype.ext rfl) rfl
          rw [hh]
          exact ht
        apply hq
        refine ⟨pieceInclusion b,?_⟩
        change Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inr (pieceInclusion b))=
          Quot.mk _ (.inl x)
        rw [← he]
        exact (Quot.sound (Seam.join b)).symm
      exact ⟨⟨x.val,hx⟩,congrArg (fun z : Exterior L => Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inl z)) (Subtype.ext rfl)⟩

theorem enter_preimage (S : Set (Free L)) :
    (Quot.mk (Seam L.surgeryAttach pieceInclusion)) ⁻¹' (enter L '' S)=
      Sum.inl '' (Subtype.val ⁻¹' ((Subtype.val : Free L → X) '' S) : Set (Exterior L)) := by
  ext q
  cases q with
  | inl x =>
    constructor
    · rintro ⟨p,hp,he⟩
      have hh := StagedTubeSystem.outside_injective L he
      exact ⟨x,⟨p,hp,congrArg (fun z : Exterior L => z.val) hh⟩,rfl⟩
    · rintro ⟨x',⟨p,hp,he⟩,hx⟩
      have hh := Sum.inl.inj hx
      subst x'
      exact ⟨p,hp,congrArg (fun z : Exterior L => Quot.mk (Seam L.surgeryAttach pieceInclusion) (.inl z)) (Subtype.ext he)⟩
  | inr v =>
    constructor
    · rintro ⟨p,_,he⟩
      exact (enter_safe L p ⟨v,he.symm⟩).elim
    · rintro ⟨x,_,he⟩
      cases he

theorem enter_open : IsOpenMap (enter L) := by
  intro S hS
  apply (isQuotientMap_quot_mk : Topology.IsQuotientMap
    (Quot.mk (Seam L.surgeryAttach pieceInclusion))).isOpen_preimage.mp
  rw [enter_preimage]
  exact (Topology.IsOpenEmbedding.inl : Topology.IsOpenEmbedding
    (Sum.inl : Exterior L → Exterior L ⊕ Piece Unit)).isOpenMap _
      (((free_open L).isOpenMap_subtype_val _ hS).preimage continuous_subtype_val)

def enterSafe (x : Free L) : Safe L := ⟨enter L x,enter_safe L x⟩

theorem enterSafe_bijective : Function.Bijective (enterSafe L) := by
  constructor
  · intro x y h
    exact enter_injective L (congrArg (fun q : Safe L => q.val) h)
  · intro y
    have hy : y.val∈range (enter L) := by rw [safe_range]; exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩

def exteriorHomeo : Free L ≃ₜ Safe L :=
  (Equiv.ofBijective (enterSafe L) (enterSafe_bijective L)).toHomeomorphOfContinuousOpen
    ((enter_continuous L).subtype_mk _) (by
      intro S hS
      have he : enterSafe L '' S=Subtype.val ⁻¹' (enter L '' S) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x,hx,rfl⟩
        · rintro ⟨x,hx,he⟩
          exact ⟨x,hx,Subtype.ext he⟩
      change IsOpen (enterSafe L '' S)
      rw [he]
      exact ((enter_open L) _ hS).preimage continuous_subtype_val)

theorem enter_homeo (x : Free L) : (exteriorHomeo L x).val=enter L x := rfl

variable (M : FramedTubes (Filled L) I)
variable (hM : ∀ i t,M.tube i t∈safe L)

def pullPoint (i : I) (t : Torus) : Free L :=
  (exteriorHomeo L).symm ⟨M.tube i t,hM i t⟩

theorem pullPoint_continuous (i : I) : Continuous (pullPoint L M hM i) :=
  (exteriorHomeo L).symm.continuous.comp ((M.continuous_tube i).subtype_mk _)

theorem pullPoint_value (i : I) (t : Torus) : enter L (pullPoint L M hM i t)=M.tube i t :=
  congrArg (fun x : Safe L => x.val) ((exteriorHomeo L).apply_symm_apply _)

def pulled : FramedTubes X I where
  tube := fun i t => (pullPoint L M hM i t).val
  continuous_tube := fun i => continuous_subtype_val.comp (pullPoint_continuous L M hM i)
  injective_tube := by
    intro i t u h
    apply M.injective_tube i
    rw [← pullPoint_value L M hM i t,← pullPoint_value L M hM i u]
    exact congrArg (enter L) (Subtype.ext h)
  component_of_eq := by
    intro i j t u h
    apply M.component_of_eq (a := t) (b := u)
    rw [← pullPoint_value L M hM i t,← pullPoint_value L M hM j u]
    exact congrArg (enter L) (Subtype.ext h)
  interior_open := by
    intro i
    have he : (fun t => (pullPoint L M hM i t).val) '' tubeInterior=
        Subtype.val '' ((enter L) ⁻¹' (M.tube i '' tubeInterior)) := by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨pullPoint L M hM i t,⟨t,ht,(pullPoint_value L M hM i t).symm⟩,rfl⟩
      · rintro ⟨p,⟨t,ht,he⟩,rfl⟩
        have hh := enter_injective L ((pullPoint_value L M hM i t).trans he)
        exact ⟨t,ht,congrArg Subtype.val hh⟩
    rw [he]
    exact (free_open L).isOpenMap_subtype_val _ ((M.interior_open i).preimage (enter_continuous L))

theorem pulled_disjoint (i : I) (t u : Torus) : L.tube () t≠(pulled L M hM).tube i u :=
  fun h => (pullPoint L M hM i u).property ⟨t,h⟩

theorem retained_pull (i : I) (t : Torus) :
    (StagedTubeSystem.retained L (pulled L M hM) (pulled_disjoint L M hM)).tube i t=M.tube i t :=
  pullPoint_value L M hM i t

theorem retained_eq : StagedTubeSystem.retained L (pulled L M hM) (pulled_disjoint L M hM)=M := by
  have he : (StagedTubeSystem.retained L (pulled L M hM) (pulled_disjoint L M hM)).tube=M.tube := by
    funext i t
    exact retained_pull L M hM i t
  -- the remaining fields are proofs
  generalize StagedTubeSystem.retained L (pulled L M hM) (pulled_disjoint L M hM)=N at he ⊢
  cases N
  cases M
  cases he
  rfl

private def fillingEq {Y J : Type*} [TopologicalSpace Y] {P Q : FramedTubes Y J}
    (h : P=Q) : Filled P ≃ₜ Filled Q := by
  subst Q
  exact Homeomorph.refl _

def pullFilling : Filled (StagedTubeSystem.pair L (pulled L M hM) (pulled_disjoint L M hM)) ≃ₜ Filled M := by
  refine (StagedTubeSystem.actualStaged L (pulled L M hM) (pulled_disjoint L M hM)).trans ?_
  exact fillingEq (retained_eq L M hM)

/-- Compactness of the core gives a common small radius for the
original parametrized tube to avoid any prescribed closed set. -/
theorem restrict_core {Y : Type*} [TopologicalSpace Y]
    (T : Torus → Y) (hT : Continuous T) (U : Set Y) (hU : IsOpen U)
    (hcore : ∀ w : Circle,T (zeroDisk,w)∈U) :
    ∃ (r : ℝ) (hr : 0<r) (hr' : r<1),∀ t : Torus,T (coreMap r hr hr' t)∈U := by
  -- Use an interval-valued radial cutoff, so the joint map is defined globally.
  let a : ℝ → ℝ := fun s => max 0 (min 1 s)
  have ha0 (s : ℝ) : 0≤a s := le_max_left _ _
  have ha1 (s : ℝ) : a s≤1 := max_le zero_le_one (min_le_left _ _)
  let D : ℝ × Torus → Torus := fun p =>
    (diskOf (a p.1 • p.2.1.val) (by
      rw [norm_smul,Real.norm_of_nonneg (ha0 _)]
      exact (mul_le_mul_of_nonneg_left (diskNorm _) (ha0 _)).trans (by simpa using ha1 p.1)),p.2.2)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hc : Continuous D := by
    apply Continuous.prodMk
    · exact (((ha.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd.fst))).subtype_mk _
    · exact continuous_snd.snd
  let B := (T ∘ D) ⁻¹' Uᶜ
  have hB : IsClosed B := hU.isClosed_compl.preimage (hT.comp hc)
  have h0 (t : Torus) : (0,t)∉B := by
    have he : D (0,t)=(zeroDisk,t.2) := by
      apply Prod.ext
      · apply Subtype.ext
        change a 0 • t.1.val=zeroDisk.val
        simp [a,zeroDisk,diskOf]
      · rfl
    intro h
    change T (D (0,t))∉U at h
    exact h (he ▸ hcore t.2)
  obtain ⟨d,hd,h⟩ := MiterTube.small_parameter B hB h0
  let r := min (d/2) (1/2)
  have hr : 0<r := lt_min (by positivity) (by norm_num)
  have hr' : r<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r,hr,hr',?_⟩
  intro t
  have hrd : |r|<d := by rw [abs_of_pos hr]; exact (min_le_left _ _).trans_lt (by linarith)
  have he : D (r,t)=coreMap r hr hr' t := by
    apply Prod.ext
    · apply Subtype.ext
      change a r • t.1.val=r • t.1.val
      have hh : a r=r := by dsimp [a]; rw [min_eq_right hr'.le,max_eq_right hr.le]
      rw [hh]
    · rfl
  have hh := h r hrd t
  change ¬ T (D (r,t))∉U at hh
  rw [he] at hh
  exact not_not.mp hh

#print axioms safe_range
#print axioms enter_open
#print axioms exteriorHomeo
#print axioms pulled
#print axioms retained_eq
#print axioms pullFilling
#print axioms restrict_core
end KnotGeometry.ExteriorTubePullback
