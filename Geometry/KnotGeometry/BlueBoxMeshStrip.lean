import KnotGeometry.BlueBoxMeshArcs
import KnotGeometry.BlueIndependentStripCharts
import KnotGeometry.PlanarMeshStripCover

/-! Concrete eight-triangle submesh of the independent box refinement.
The selected faces cover both closed physical strips, and their affine
longitudinal coordinates match on the entire real submesh. -/
noncomputable section
namespace KnotGeometry.BlueBoxMeshStrip
open Set PolygonRealization BlueBoxMeshArcs BlueBoxMeshData
open BlueIndependentStripCharts SmoothStripChart
open PlanarMeshGluing PlanarMeshIntegerCertificate PlanarMeshMarkedRegion PlanarMeshStripCover
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def stripFaces : List (Face BlueBoxMeshData.V) := [(63,62,556),(556,558,63),(95,62,63),(63,94,95),
  (95,94,121),(121,122,95),(122,121,559),(559,557,122)]
def stripBoundary : List (BlueBoxMeshData.V×BlueBoxMeshData.V) := [(556,558),(558,63),(63,94),(94,121),(121,559),
  (559,557),(557,122),(122,95),(95,62),(62,556)]
def stripVertices : List BlueBoxMeshData.V := [556,62,95,122,557,558,63,94,121,559]

theorem stripBalance : EdgeBalance (labelMeshEdges stripFaces) stripBoundary := by
  apply perm_of_radix_eq edgeKey 19
  decide +kernel

theorem face_vertices (f : Face BlueBoxMeshData.V) (hf : f∈stripFaces) (v : BlueBoxMeshData.V) (hv : v∈vertices f) : v∈stripVertices := by
  have he : stripFaces.all (fun f => decide (∀ v∈vertices f,v∈stripVertices))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp he f hf) v hv

def NA (p : R2) : R2 := (affine (50/21) (-10/7) (-14679/42) p,affine 0 (1/18) (-13/6) p)
def NB (p : R2) : R2 := (affine (-10/21) (-20/21) (3181/42) p,affine (2/43) 0 (-79/43) p)

theorem NA_first (p : R2) : (NA p).1=(uA p-s₀)/(s₁-s₀) := by norm_num [NA,affine,uA]; ring

theorem NB_first (p : R2) : (NB p).1=(uB p-s₀)/(s₁-s₀) := by norm_num [NB,affine,uB]; ring

theorem NA_inj : Function.Injective NA := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [NA,affine] at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

theorem NB_inj : Function.Injective NB := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [NB,affine] at h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

theorem NA_square (p : R2) : NA p∈PlanarMeshSquare.square 1 ↔ p∈stripA := by
  rw [PlanarMeshSquare.square,mem_prod,NA_first]
  change ((uA p-s₀)/(s₁-s₀)∈Icc (0:ℝ) 1 ∧ affine 0 (1/18) (-13/6) p∈Icc (0:ℝ) 1) ↔ _
  change ((uA p-s₀)/(s₁-s₀)∈Icc (0:ℝ) 1 ∧ affine 0 (1/18) (-13/6) p∈Icc (0:ℝ) 1) ↔ (uA p∈Icc s₀ s₁ ∧ p.2∈Icc LA UA)
  norm_num [affine,Set.mem_Icc]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem NB_square (p : R2) : NB p∈PlanarMeshSquare.square 1 ↔ p∈stripB := by
  rw [PlanarMeshSquare.square,mem_prod,NB_first]
  change ((uB p-s₀)/(s₁-s₀)∈Icc (0:ℝ) 1 ∧ affine (2/43) 0 (-79/43) p∈Icc (0:ℝ) 1) ↔ (uB p∈Icc s₀ s₁ ∧ p.1∈Icc LB UB)
  norm_num [affine,Set.mem_Icc]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem NA_556 : NA (RP 556)=(0,0) := by
  have he : SP 556=(17019/100,39) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 556))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_62 : NA (RP 62)=(0,1/18) := by
  have he : SP 62=(17079/100,40) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 62))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_95 : NA (RP 95)=(0,11/18) := by
  have he : SP 95=(17679/100,50) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 95))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_122 : NA (RP 122)=(0,109/120) := by
  have he : SP 122=(180,1107/20) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 122))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_557 : NA (RP 557)=(0,1) := by
  have he : SP 557=(18099/100,57) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 557))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_558 : NA (RP 558)=(1,0) := by
  have he : SP 558=(17061/100,39) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 558))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_63 : NA (RP 63)=(1,1/18) := by
  have he : SP 63=(17121/100,40) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 63))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_94 : NA (RP 94)=(1,11/18) := by
  have he : SP 94=(17721/100,50) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 94))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_121 : NA (RP 121)=(1,313/360) := by
  have he : SP 121=(180,1093/20) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 121))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NA_559 : NA (RP 559)=(1,1) := by
  have he : SP 559=(18141/100,57) := by decide +kernel
  change NA (PlanarMeshRational.realPoint (SP 559))=_
  rw [he]
  norm_num [NA,affine,PlanarMeshRational.realPoint]

theorem NB_556 : NB (RQ 556)=(0,0) := by
  have he : TP 556=(79/2,2391/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 556))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_62 : NB (RQ 62)=(0,1/43) := by
  have he : TP 62=(40,2381/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 62))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_95 : NB (RQ 95)=(0,21/43) := by
  have he : TP 95=(50,2181/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 95))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_122 : NB (RQ 122)=(0,391/430) := by
  have he : TP 122=(1181/20,50) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 122))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_557 : NB (RQ 557)=(0,1) := by
  have he : TP 557=(61,1961/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 557))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_558 : NB (RQ 558)=(1,0) := by
  have he : TP 558=(79/2,2349/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 558))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_63 : NB (RQ 63)=(1,1/43) := by
  have he : TP 63=(40,2339/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 63))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_94 : NB (RQ 94)=(1,21/43) := by
  have he : TP 94=(50,2139/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 94))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_121 : NB (RQ 121)=(1,349/430) := by
  have he : TP 121=(1139/20,50) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 121))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem NB_559 : NB (RQ 559)=(1,1) := by
  have he : TP 559=(61,1919/40) := by decide +kernel
  change NB (PlanarMeshRational.realPoint (TP 559))=_
  rw [he]
  norm_num [NB,affine,PlanarMeshRational.realPoint]

theorem boundA (v : BlueBoxMeshData.V) (hv : v∈stripVertices) : NA (RP v)∈PlanarMeshSquare.square 1 := by
  simp only [stripVertices,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [NA_556]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_62]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_95]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_122]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_557]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_558]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_63]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_94]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_121]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NA_559]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def]

theorem boundB (v : BlueBoxMeshData.V) (hv : v∈stripVertices) : NB (RQ v)∈PlanarMeshSquare.square 1 := by
  simp only [stripVertices,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [NB_556]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_62]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_95]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_122]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_557]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_558]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_63]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_94]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_121]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def] | rw [NB_559]; norm_num [PlanarMeshSquare.square,Set.mem_prod,Set.mem_Icc,Prod.le_def]

theorem first_eq (v : BlueBoxMeshData.V) (hv : v∈stripVertices) : (NA (RP v)).1=(NB (RQ v)).1 := by
  simp only [stripVertices,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [NA_556,NA_62,NA_95,NA_122,NA_557,NA_558,NA_63,NA_94,NA_121,NA_559,
      NB_556,NB_62,NB_95,NB_122,NB_557,NB_558,NB_63,NB_94,NB_121,NB_559]


theorem source_boundary : stripBoundary.map (edgeMap (NA ∘ RP))=boundaryStrip (1/18) (11/18) (109/120) (1/18) (11/18) (313/360) := by
  change [(NA (RP 556),NA (RP 558)), (NA (RP 558),NA (RP 63)), (NA (RP 63),NA (RP 94)), (NA (RP 94),NA (RP 121)), (NA (RP 121),NA (RP 559)), (NA (RP 559),NA (RP 557)), (NA (RP 557),NA (RP 122)), (NA (RP 122),NA (RP 95)), (NA (RP 95),NA (RP 62)), (NA (RP 62),NA (RP 556))]= _
  rw [NA_556, NA_62, NA_95, NA_122, NA_557, NA_558, NA_63, NA_94, NA_121, NA_559]
  rfl

theorem target_boundary : stripBoundary.map (edgeMap (NB ∘ RQ))=boundaryStrip (1/43) (21/43) (391/430) (1/43) (21/43) (349/430) := by
  change [(NB (RQ 556),NB (RQ 558)), (NB (RQ 558),NB (RQ 63)), (NB (RQ 63),NB (RQ 94)), (NB (RQ 94),NB (RQ 121)), (NB (RQ 121),NB (RQ 559)), (NB (RQ 559),NB (RQ 557)), (NB (RQ 557),NB (RQ 122)), (NB (RQ 122),NB (RQ 95)), (NB (RQ 95),NB (RQ 62)), (NB (RQ 62),NB (RQ 556))]= _
  rw [NB_556, NB_62, NB_95, NB_122, NB_557, NB_558, NB_63, NB_94, NB_121, NB_559]
  rfl

theorem regionA : region stripFaces RP=stripA := by
  have he := region_square stripFaces (NA ∘ RP) _ (fun f hf v hv => boundA v (face_vertices f hf v hv))
    (balance_of_labels _ _ _ stripBalance) (by
      intro p hp; rw [source_boundary,strip_degree _ _ _ _ _ _ (by norm_num) (by norm_num) p hp]; positivity)
  have he' : NA '' region stripFaces RP=PlanarMeshSquare.square 1 := by
    unfold NA
    rw [← affine_region_image stripFaces RP (50/21) (-10/7) (-14679/42) 0 (1/18) (-13/6)]
    exact he
  ext p; constructor
  · intro hp; exact (NA_square p).mp (he' ▸ mem_image_of_mem NA hp)
  · intro hp
    obtain ⟨q,hq,hqp⟩ := (show NA p∈NA '' region stripFaces RP by rw [he']; exact (NA_square p).mpr hp)
    obtain rfl := NA_inj hqp
    exact hq

theorem regionB : region stripFaces RQ=stripB := by
  have he := region_square stripFaces (NB ∘ RQ) _ (fun f hf v hv => boundB v (face_vertices f hf v hv))
    (balance_of_labels _ _ _ stripBalance) (by
      intro p hp; rw [target_boundary,strip_degree _ _ _ _ _ _ (by norm_num) (by norm_num) p hp]; positivity)
  have he' : NB '' region stripFaces RQ=PlanarMeshSquare.square 1 := by
    unfold NB
    rw [← affine_region_image stripFaces RQ (-10/21) (-20/21) (3181/42) (2/43) 0 (-79/43)]
    exact he
  ext p; constructor
  · intro hp; exact (NB_square p).mp (he' ▸ mem_image_of_mem NB hp)
  · intro hp
    obtain ⟨q,hq,hqp⟩ := (show NB p∈NB '' region stripFaces RQ by rw [he']; exact (NB_square p).mpr hp)
    obtain rfl := NB_inj hqp
    exact hq

variable (fs : List (Face BlueBoxMeshData.V)) (hfs : ∀ f∈stripFaces,f∈fs) (G : R2 ≃ₜ R2)
variable (hG : ∀ w : domain fs,G (evaluate RP w.val)=evaluate RQ w.val)

include hfs hG in
theorem strip_image : G '' stripA=stripB := by
  rw [← regionA,← regionB]; exact region_image stripFaces fs hfs RP RQ G hG

include hfs hG in
theorem strip_base (p : R2) (hp : p∈stripA) : uB (G p)=uA p := by
  have he := affine_region stripFaces fs hfs RP RQ G hG (50/21) (-10/7) (-14679/42) (-10/21) (-20/21) (3181/42)
    (fun f hf v hv => first_eq v (face_vertices f hf v hv)) p (regionA.symm ▸ hp)
  change (NA p).1=(NB (G p)).1 at he
  rw [NA_first,NB_first] at he
  norm_num at he
  linarith

#print axioms stripBalance
#print axioms regionA
#print axioms regionB
#print axioms strip_image
#print axioms strip_base
end KnotGeometry.BlueBoxMeshStrip
