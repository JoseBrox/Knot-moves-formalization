import KnotGeometry.BlueLocalRetainedArcs

/-! Exhaust the complete separated survivor, not just its marked arcs.
The two removed lower endpoints are restored by the full band legs. -/
noncomputable section
namespace KnotGeometry.BlueSourceExhaustion
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueLocalArcPaths BlueLocalLegExhaustion BlueLocalRetainedArcs BlueSeparatedCore
open BlueExteriorEdges BlueReferenceSystem BlueLocalMeshAmbient SourcePassages
open BlueSeparatedLegs BlueSeparatedChart GraphDisks PanelDisks
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

/-- Component-specific exhaustion of a polygonal realization by closed edges. -/
def component (L : Link) (c : Component L) : Set R3 := range (fun q : Domain (L.get c).n => linkMap L ⟨c,q⟩)

theorem component_iff (L : Link) (c : Component L) (p : R3) : p∈component L c ↔
    ∃ e : E L,e.1=c ∧ ∃ t : Time,linkMap L (sampleLink L e t)=p := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨e,t,_,he⟩ := halfOpenLink L (⟨c,q⟩ : Parameter L)
    exact ⟨e,(congrArg Sigma.fst he).symm,t,congrArg (linkMap L) he.symm⟩
  · rintro ⟨⟨i,e⟩,h,t,rfl⟩
    change i=c at h
    subst i
    exact ⟨sample e t,rfl⟩

theorem original_component (i : Fin 3) : original i=component panelA (idx i) := by
  unfold original LinkReferenceTubes.core component
  ext p
  constructor
  · rintro ⟨w,rfl⟩; exact ⟨(domainHomeo (P i).n).symm w,rfl⟩
  · rintro ⟨q,rfl⟩; exact ⟨domainHomeo (P i).n q,by simp only [Homeomorph.symm_apply_apply]⟩

theorem edge_eq_indices {L : Link} (e f : E L) (hc : e.1.val=f.1.val) (he : e.2.val=f.2.val) : e=f := by
  rcases e with ⟨i,e⟩; rcases f with ⟨j,f⟩
  have hij : i=j := Fin.ext hc
  subst j
  congr 1
  exact Fin.ext he

theorem path_original (i : Fin 3) (e : E panelA) (hc : e.1=idx i) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : path e t∈original i := by
  rw [original_component,component_iff]
  exact ⟨e,hc,⟨t,ht⟩,(path_value e ⟨t,ht⟩).symm⟩

theorem upper_inside (p : R3) (hp : p∈upperCut) : projection p∈boxInterior := by
  rw [upper_cut] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  have he := flat_upper t (by linarith [ht.1]) (by linarith [ht.2])
  have hxy : projection (path edgeA0 t)=(20+20*t,200) := congrArg projection he
  rw [hxy]
  change (20<20+20*t ∧ 20+20*t<40) ∧ (90<(200:ℝ) ∧ (200:ℝ)<210)
  exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by norm_num,by norm_num⟩

theorem lower_inside (p : R3) (hp : p∈lowerCut) : projection p∈boxInterior := by
  rw [lower_cut] at hp
  obtain ⟨t,ht,rfl⟩ := hp
  have he := flat_lower t (by linarith [ht.1]) (by linarith [ht.2])
  have hxy : projection (path edgeA1 t)=(30,100-10*t) := congrArg projection he
  rw [hxy]
  change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<100-10*t ∧ 100-10*t<210)
  exact ⟨⟨by norm_num,by norm_num⟩,by linarith [ht.2],by linarith [ht.1]⟩

theorem upper_parameter_inj (t s : ℝ) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (h : path edgeA0 t=path edgeA0 s) : t=s := by
  have he := congrArg (fun p : R3 => (flatten gridA p).1) h
  change (flatten gridA (path edgeA0 t)).1=(flatten gridA (path edgeA0 s)).1 at he
  rw [flat_upper t ht.1 ht.2,flat_upper s hs.1 hs.2] at he
  dsimp only at he
  linarith

theorem lower_parameter_inj (t s : ℝ) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (h : path edgeA1 t=path edgeA1 s) : t=s := by
  have he := congrArg (fun p : R3 => (flatten gridA p).2.1) h
  change (flatten gridA (path edgeA1 t)).2.1=(flatten gridA (path edgeA1 s)).2.1 at he
  rw [flat_lower t ht.1 ht.2,flat_lower s hs.1 hs.2] at he
  dsimp only at he
  linarith

theorem sourceLocal_iff (p : R3) : p∈sourceLocal ↔ ∃ i : J,p∈arcRange i := by
  constructor
  · rintro ⟨⟨i,t⟩,rfl⟩; exact ⟨i,t,rfl⟩
  · rintro ⟨i,t,rfl⟩; exact ⟨(i,t),rfl⟩

theorem outer_mem (e : E panelA) (t : Time) (h : sourceBlack e.1.val e.2.val=true) :
    linkMap panelA (sampleLink panelA e t)∈geom blackOuter :=
  ⟨pair panelA 2 e,(mem_rows _ _ _ _).mpr ⟨e,h,rfl⟩,t,arc_source _ _ _⟩

theorem upper_exhaust (p : R3) (hp : p∈original 0 \ upperCut) : p∈geom blackOuter ∪ sourceLocal := by
  have hcut := hp.2
  have hm := hp.1
  rw [original_component,component_iff] at hm
  obtain ⟨e,hc,t,rfl⟩ := hm
  have hc' : e.1.val=0 := congrArg Fin.val hc
  by_cases he : e.2.val=44
  · have he' : e=edgeA0 := edge_eq_indices e edgeA0 hc' he
    subst e
    rw [← path_value] at hcut ⊢
    apply Or.inr
    rw [sourceLocal_iff]
    by_cases h : t.val≤39/80
    · exact ⟨0,upper_left ▸ (show path edgeA0 t.val∈path edgeA0 '' Icc 0 (39/80) from ⟨_,⟨t.property.1,h⟩,rfl⟩)⟩
    · have h' : (41/80:ℝ)≤t.val := by
        by_contra hn
        apply hcut
        rw [upper_cut]
        exact ⟨_,⟨lt_of_not_ge h,lt_of_not_ge hn⟩,rfl⟩
      exact ⟨5,upper_right ▸ (show path edgeA0 t.val∈path edgeA0 '' Icc (41/80) 1 from ⟨_,⟨h',t.property.2⟩,rfl⟩)⟩
  · exact Or.inl (outer_mem e t (by simp [sourceBlack,hc',he]))

theorem lower_exhaust (p : R3) (hp : p∈original 1 \ lowerCut) : p∈geom blackOuter ∪ sourceLocal := by
  have hcut := hp.2
  have hm := hp.1
  rw [original_component,component_iff] at hm
  obtain ⟨e,hc,t,rfl⟩ := hm
  have hc' : e.1.val=1 := congrArg Fin.val hc
  by_cases he : e.2.val=69
  · have he' : e=edgeA1 := edge_eq_indices e edgeA1 hc' he
    subst e
    rw [← path_value] at hcut ⊢
    apply Or.inr
    rw [sourceLocal_iff]
    by_cases h : t.val≤44/115
    · exact ⟨10,lower_right ▸ (show path edgeA1 t.val∈path edgeA1 '' Icc 0 (44/115) from ⟨_,⟨t.property.1,h⟩,rfl⟩)⟩
    · have h' : (56/115:ℝ)≤t.val := by
        by_contra hn
        apply hcut
        rw [lower_cut]
        exact ⟨_,⟨(lt_of_not_ge h).le,(lt_of_not_ge hn).le⟩,rfl⟩
      exact ⟨4,lower_left ▸ (show path edgeA1 t.val∈path edgeA1 '' Icc (56/115) 1 from ⟨_,⟨h',t.property.2⟩,rfl⟩)⟩
  · by_cases hh : e.2.val=68
    · have he' : e=horiz := edge_eq_indices e horiz hc' hh
      subst e
      apply Or.inr
      rw [sourceLocal_iff]
      refine ⟨11,?_⟩
      rw [lower_horiz,← path_value]
      exact ⟨_,t.property,rfl⟩
    · exact Or.inl (outer_mem e t (by simp [sourceBlack,hc',he,hh]))

theorem exterior_subset : geom blackOuter⊆physicalBlack := by
  intro p hp
  have hoff := black_off p hp
  obtain ⟨e,he,t,rfl⟩ := hp
  obtain ⟨f,hf,rfl⟩ := (mem_rows _ _ _ _).mp he
  rw [arc_source] at hoff ⊢
  have hs : f.1.val=0 ∨ f.1.val=1 := by
    simp [sourceBlack] at hf
    rcases hf with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1.1
  rcases hs with h|h
  · apply Or.inl ∘ Or.inl
    exact ⟨by rw [original_component,component_iff]; exact ⟨f,Fin.ext h,t,rfl⟩,fun h => hoff (upper_inside _ h)⟩
  · apply Or.inr
    exact ⟨by rw [original_component,component_iff]; exact ⟨f,Fin.ext h,t,rfl⟩,fun h => hoff (lower_inside _ h)⟩

theorem upper_piece_subset (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (h : t≤39/80 ∨ 41/80≤t) : path edgeA0 t∈physicalBlack := by
  apply Or.inl ∘ Or.inl
  refine ⟨path_original 0 edgeA0 rfl t ht,?_⟩
  rw [upper_cut]
  rintro ⟨s,hs,he⟩
  have he' := upper_parameter_inj s t ⟨by linarith [hs.1],by linarith [hs.2]⟩ ht he
  rcases h with h|h <;> linarith [hs.1,hs.2]

theorem lower_endpoint_left : path edgeA1 (56/115)∈leg zeroTime := by
  unfold leg
  have hs : BlueSourceBand.height zeroTime= -1/20 := by norm_num [BlueSourceBand.height,zeroTime]
  rw [hs]
  refine ⟨lowerY (-1/20),⟨le_rfl,by norm_num [lowerY]⟩,?_⟩
  apply (flatten gridA).injective
  unfold physicalLeg
  rw [Homeomorph.apply_symm_apply,flat_lower _ (by norm_num) (by norm_num)]
  norm_num [flatLeg,lowerY,ramp,bias]

theorem lower_endpoint_right : path edgeA1 (44/115)∈leg oneTime := by
  unfold leg
  have hs : BlueSourceBand.height oneTime=1/20 := by norm_num [BlueSourceBand.height,oneTime]
  rw [hs]
  refine ⟨lowerY (1/20),⟨le_rfl,by norm_num [lowerY]⟩,?_⟩
  apply (flatten gridA).injective
  unfold physicalLeg
  rw [Homeomorph.apply_symm_apply,flat_lower _ (by norm_num) (by norm_num)]
  norm_num [flatLeg,lowerY,ramp,bias]

theorem lower_piece_subset (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (h : t≤44/115 ∨ 56/115≤t) : path edgeA1 t∈physicalBlack := by
  by_cases h0 : t=44/115
  · rw [h0]; exact Or.inl (Or.inr (Or.inr lower_endpoint_right))
  by_cases h1 : t=56/115
  · rw [h1]; exact Or.inl (Or.inr (Or.inl lower_endpoint_left))
  apply Or.inr
  refine ⟨path_original 1 edgeA1 rfl t ht,?_⟩
  rw [lower_cut]
  rintro ⟨s,hs,he⟩
  have he' := lower_parameter_inj s t ⟨by linarith [hs.1],by linarith [hs.2]⟩ ht he
  rcases h with h|h
  · exact h0 (by linarith [hs.1])
  · exact h1 (by linarith [hs.2])

theorem horiz_subset (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : path horiz t∈physicalBlack := by
  apply Or.inr
  refine ⟨path_original 1 horiz rfl t ht,?_⟩
  rw [lower_cut]
  rintro ⟨s,hs,he⟩
  have h := congrArg (fun p : R3 => (flatten gridA p).2.1) he
  change (flatten gridA (path edgeA1 s)).2.1=(flatten gridA (path horiz t)).2.1 at h
  rw [flat_lower _ (by linarith [hs.1]) (by linarith [hs.2]),flat_horiz _ ht.1 ht.2] at h
  dsimp only at h
  linarith [hs.1]

theorem local_subset : sourceLocal⊆physicalBlack := by
  intro p hp
  obtain ⟨i,hi⟩ := (sourceLocal_iff p).mp hp
  fin_cases i
  · change p∈arcRange 0 at hi
    rw [upper_left] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact upper_piece_subset t ⟨ht.1,by linarith [ht.2]⟩ (Or.inl ht.2)
  · exact Or.inl (Or.inr (Or.inl (left_leg ▸ Or.inl (Or.inl hi))))
  · exact Or.inl (Or.inr (Or.inl (left_leg ▸ Or.inl (Or.inr hi))))
  · exact Or.inl (Or.inr (Or.inl (left_leg ▸ Or.inr hi)))
  · change p∈arcRange 4 at hi
    rw [lower_left] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact lower_piece_subset t ⟨by linarith [ht.1],ht.2⟩ (Or.inr ht.1)
  · change p∈arcRange 5 at hi
    rw [upper_right] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact upper_piece_subset t ⟨by linarith [ht.1],ht.2⟩ (Or.inr ht.1)
  · exact Or.inl (Or.inr (Or.inr (right_leg ▸ Or.inl (Or.inl (Or.inl hi)))))
  · exact Or.inl (Or.inr (Or.inr (right_leg ▸ Or.inl (Or.inl (Or.inr hi)))))
  · exact Or.inl (Or.inr (Or.inr (right_leg ▸ Or.inl (Or.inr hi))))
  · exact Or.inl (Or.inr (Or.inr (right_leg ▸ Or.inr hi)))
  · change p∈arcRange 10 at hi
    rw [lower_right] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact lower_piece_subset t ⟨ht.1,by linarith [ht.2]⟩ (Or.inl ht.2)
  · change p∈arcRange 11 at hi
    rw [lower_horiz] at hi
    obtain ⟨t,ht,rfl⟩ := hi
    exact horiz_subset t ht

/-- The actual separated black survivor is precisely the entire mesh
path union the unchanged exterior segments. -/
theorem black_exhaustion : physicalBlack=geom blackOuter ∪ sourceLocal := by
  ext p
  constructor
  · rintro ((hu|hl)|hd)
    · exact upper_exhaust p hu
    · apply Or.inr
      rw [sourceLocal_iff]
      rcases hl with h|h
      · rw [left_leg] at h
        rcases h with (h|h)|h
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
        · exact ⟨3,h⟩
      · rw [right_leg] at h
        rcases h with ((h|h)|h)|h
        · exact ⟨6,h⟩
        · exact ⟨7,h⟩
        · exact ⟨8,h⟩
        · exact ⟨9,h⟩
    · exact lower_exhaust p hd
  · rintro (h|h)
    · exact exterior_subset h
    · exact local_subset h

theorem red_exhaustion : original 2=geom redOuter := by
  ext p
  rw [original_component,component_iff]
  constructor
  · rintro ⟨e,hc,t,rfl⟩
    have hc' : e.1.val=3 := congrArg Fin.val hc
    exact ⟨pair panelA 2 e,(mem_rows _ _ _ _).mpr ⟨e,by simp [sourceRed,hc'],rfl⟩,t,arc_source _ _ _⟩
  · rintro ⟨e,he,t,rfl⟩
    obtain ⟨f,hf,rfl⟩ := (mem_rows _ _ _ _).mp he
    have hc' : f.1.val=3 := by simpa [sourceRed] using hf
    exact ⟨f,Fin.ext hc',t,(arc_source _ _ _).symm⟩

#print axioms component_iff
#print axioms original_component
#print axioms upper_inside
#print axioms lower_inside
#print axioms upper_exhaust
#print axioms lower_exhaust
#print axioms exterior_subset
#print axioms lower_endpoint_left
#print axioms lower_endpoint_right
#print axioms local_subset
#print axioms black_exhaustion
#print axioms red_exhaustion
end KnotGeometry.BlueSourceExhaustion
