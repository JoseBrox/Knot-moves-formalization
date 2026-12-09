import KnotGeometry.BlueLocalArcPaths

/-! Lift the local mesh comparison to a genuine spatial homeomorphism,
relative to the full complement of the comparison rectangle. The
source and target paths carry their continuous geometric heights,
with exact matching at all four boundary attachments. -/
noncomputable section
namespace KnotGeometry.BlueLocalArcAmbient
open Set PolygonCycle PolygonRealization
open BlueLocalMeshAmbient BlueLocalArcPaths
open GraphDisks PanelDisks
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

theorem interior (i : J) (t : Time) (ht : 0<t.val) (ht' : t.val<1) :
    xy sourcePoint i t∈boxInterior := by
  unfold xy
  rw [source_point,source_point]
  fin_cases i
  · change (20<(1-t.val)*(20)+t.val*(119/4) ∧ (1-t.val)*(20)+t.val*(119/4)<40) ∧ (90<(1-t.val)*(200)+t.val*(200) ∧ (1-t.val)*(200)+t.val*(200)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(119/4)+t.val*(115/4) ∧ (1-t.val)*(119/4)+t.val*(115/4)<40) ∧ (90<(1-t.val)*(200)+t.val*(190) ∧ (1-t.val)*(200)+t.val*(190)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(115/4)+t.val*(115/4) ∧ (1-t.val)*(115/4)+t.val*(115/4)<40) ∧ (90<(1-t.val)*(190)+t.val*(2234/23) ∧ (1-t.val)*(190)+t.val*(2234/23)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(115/4)+t.val*(30) ∧ (1-t.val)*(115/4)+t.val*(30)<40) ∧ (90<(1-t.val)*(2234/23)+t.val*(2188/23) ∧ (1-t.val)*(2234/23)+t.val*(2188/23)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(30)+t.val*(30) ∧ (1-t.val)*(30)+t.val*(30)<40) ∧ (90<(1-t.val)*(2188/23)+t.val*(90) ∧ (1-t.val)*(2188/23)+t.val*(90)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(40)+t.val*(121/4) ∧ (1-t.val)*(40)+t.val*(121/4)<40) ∧ (90<(1-t.val)*(200)+t.val*(200) ∧ (1-t.val)*(200)+t.val*(200)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(121/4)+t.val*(117/4) ∧ (1-t.val)*(121/4)+t.val*(117/4)<40) ∧ (90<(1-t.val)*(200)+t.val*(190) ∧ (1-t.val)*(200)+t.val*(190)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(117/4)+t.val*(117/4) ∧ (1-t.val)*(117/4)+t.val*(117/4)<40) ∧ (90<(1-t.val)*(190)+t.val*(150) ∧ (1-t.val)*(190)+t.val*(150)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(117/4)+t.val*(117/4) ∧ (1-t.val)*(117/4)+t.val*(117/4)<40) ∧ (90<(1-t.val)*(150)+t.val*(2258/23) ∧ (1-t.val)*(150)+t.val*(2258/23)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(117/4)+t.val*(30) ∧ (1-t.val)*(117/4)+t.val*(30)<40) ∧ (90<(1-t.val)*(2258/23)+t.val*(2212/23) ∧ (1-t.val)*(2258/23)+t.val*(2212/23)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(30)+t.val*(30) ∧ (1-t.val)*(30)+t.val*(30)<40) ∧ (90<(1-t.val)*(2212/23)+t.val*(100) ∧ (1-t.val)*(2212/23)+t.val*(100)<210)
    constructor <;> constructor <;> linarith
  · change (20<(1-t.val)*(30)+t.val*(40) ∧ (1-t.val)*(30)+t.val*(40)<40) ∧ (90<(1-t.val)*(100)+t.val*(100) ∧ (1-t.val)*(100)+t.val*(100)<210)
    constructor <;> constructor <;> linarith

theorem boundary_zero (i : J) (h : xy sourcePoint i zeroTime∉boxInterior) :
    sourceArc i zeroTime=targetArc i zeroTime := by
  have he : xy sourcePoint i zeroTime=sourcePoint (a i) := by simp [xy,PlanarMeshArcTransport.mix,zeroTime]
  rw [he,source_point] at h
  fin_cases i
  · unfold sourceArc targetArc lift xy z
    rw [source_point,source_point,target_point,target_point]
    simp only [zeroTime,Subtype.coe_mk,PlanarMeshArcTransport.mix,lerp,sub_zero,one_smul,zero_smul,add_zero,one_mul,zero_mul]
    change (20,200,(-2:ℝ)+heightR gridA.terms (20,200))=(20,200,(-1:ℝ))
    norm_num [heightR,gridA,Term.evalR,Ramp.evalR]
  · exfalso
    apply h
    change (20<(119/4:ℝ) ∧ (119/4:ℝ)<40) ∧ (90<(200:ℝ) ∧ (200:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(115/4:ℝ) ∧ (115/4:ℝ)<40) ∧ (90<(190:ℝ) ∧ (190:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(115/4:ℝ) ∧ (115/4:ℝ)<40) ∧ (90<(2234/23:ℝ) ∧ (2234/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(2188/23:ℝ) ∧ (2188/23:ℝ)<210)
    norm_num
  · unfold sourceArc targetArc lift xy z
    rw [source_point,source_point,target_point,target_point]
    simp only [zeroTime,Subtype.coe_mk,PlanarMeshArcTransport.mix,lerp,sub_zero,one_smul,zero_smul,add_zero,one_mul,zero_mul]
    change (40,200,(2:ℝ)+heightR gridA.terms (40,200))=(40,200,(1:ℝ))
    norm_num [heightR,gridA,Term.evalR,Ramp.evalR]
  · exfalso
    apply h
    change (20<(121/4:ℝ) ∧ (121/4:ℝ)<40) ∧ (90<(200:ℝ) ∧ (200:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(190:ℝ) ∧ (190:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(150:ℝ) ∧ (150:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(2258/23:ℝ) ∧ (2258/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(2212/23:ℝ) ∧ (2212/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(100:ℝ) ∧ (100:ℝ)<210)
    norm_num

theorem boundary_one (i : J) (h : xy sourcePoint i oneTime∉boxInterior) :
    sourceArc i oneTime=targetArc i oneTime := by
  have he : xy sourcePoint i oneTime=sourcePoint (b i) := by simp [xy,PlanarMeshArcTransport.mix,oneTime]
  rw [he,source_point] at h
  fin_cases i
  · exfalso
    apply h
    change (20<(119/4:ℝ) ∧ (119/4:ℝ)<40) ∧ (90<(200:ℝ) ∧ (200:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(115/4:ℝ) ∧ (115/4:ℝ)<40) ∧ (90<(190:ℝ) ∧ (190:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(115/4:ℝ) ∧ (115/4:ℝ)<40) ∧ (90<(2234/23:ℝ) ∧ (2234/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(2188/23:ℝ) ∧ (2188/23:ℝ)<210)
    norm_num
  · unfold sourceArc targetArc lift xy z
    rw [source_point,source_point,target_point,target_point]
    simp only [oneTime,Subtype.coe_mk,PlanarMeshArcTransport.mix,lerp,sub_self,zero_smul,one_smul,zero_add,zero_mul,one_mul]
    change (30,90,(-13/24:ℝ)+heightR gridA.terms (30,90))=(30,90,(0:ℝ))
    norm_num [heightR,gridA,Term.evalR,Ramp.evalR]
  · exfalso
    apply h
    change (20<(121/4:ℝ) ∧ (121/4:ℝ)<40) ∧ (90<(200:ℝ) ∧ (200:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(190:ℝ) ∧ (190:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(150:ℝ) ∧ (150:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(117/4:ℝ) ∧ (117/4:ℝ)<40) ∧ (90<(2258/23:ℝ) ∧ (2258/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(2212/23:ℝ) ∧ (2212/23:ℝ)<210)
    norm_num
  · exfalso
    apply h
    change (20<(30:ℝ) ∧ (30:ℝ)<40) ∧ (90<(100:ℝ) ∧ (100:ℝ)<210)
    norm_num
  · unfold sourceArc targetArc lift xy z
    rw [source_point,source_point,target_point,target_point]
    simp only [oneTime,Subtype.coe_mk,PlanarMeshArcTransport.mix,lerp,sub_self,zero_smul,one_smul,zero_add,zero_mul,one_mul]
    change (40,100,(2:ℝ)+heightR gridA.terms (40,100))=(40,100,(1:ℝ))
    norm_num [heightR,gridA,Term.evalR,Ramp.evalR]

theorem boundary (i : J) (t : Time) (h : xy sourcePoint i t∉boxInterior) :
    sourceArc i t=targetArc i t := by
  by_cases h0 : t.val=0
  · have he : t=zeroTime := Subtype.ext h0
    subst t; exact boundary_zero i h
  by_cases h1 : t.val=1
  · have he : t=oneTime := Subtype.ext h1
    subst t; exact boundary_one i h
  exact (h (interior i t (lt_of_le_of_ne t.property.1 (Ne.symm h0)) (lt_of_le_of_ne t.property.2 h1))).elim

theorem planar_paths : ∃ H : R2 ≃ₜ R2, (∀ p∉boxInterior,H p=p) ∧
    ∀ i : J,∀ t : Time,H (xy sourcePoint i t)=xy targetPoint i t := by
  obtain ⟨H,hH,he⟩ := local_planar_comparison
  exact ⟨H,hH,fun i t => he _ _ (edge_mem i) t⟩

/-- The two complete mesh paths, with their geometric heights, are
related by an ambient spatial homeomorphism supported over the local
rectangle. This statement includes both directions of arc coverage. -/
theorem spatial_paths : ∃ F : R3 ≃ₜ R3,
    (∀ p,projection p∉boxInterior → F p=p) ∧ F '' sourceLocal=targetLocal := by
  obtain ⟨H,hH,h⟩ := planar_paths
  obtain ⟨f,hf,hs⟩ := source_height
  obtain ⟨g,hg,ht⟩ := target_height
  have hgraph : H '' sourceProjection=targetProjection := by
    ext p; constructor
    · rintro ⟨_,⟨⟨i,t⟩,rfl⟩,rfl⟩
      exact ⟨(i,t),(h i t).symm⟩
    · rintro ⟨⟨i,t⟩,rfl⟩
      exact ⟨_,⟨(i,t),rfl⟩,h i t⟩
  have he : ∀ p∈sourceProjection,p∉boxInterior → g (H p)=f p := by
    rintro _ ⟨⟨i,t⟩,rfl⟩ hb
    change g (H (xy sourcePoint i t))=f (xy sourcePoint i t)
    rw [h,ht,hs,boundary i t hb]
  obtain ⟨F,hF,hgF⟩ := RelativeHeightLift.ambient sourceProjection boxInterior
    (projection_compact sourcePoint).isClosed (isOpen_Ioo.prod isOpen_Ioo) H hH f g hf hg he
  refine ⟨F,hF,?_⟩
  rw [source_graph f hs,target_graph g ht]
  rwa [hgraph] at hgF

#print axioms interior
#print axioms boundary
#print axioms planar_paths
#print axioms spatial_paths
end KnotGeometry.BlueLocalArcAmbient
