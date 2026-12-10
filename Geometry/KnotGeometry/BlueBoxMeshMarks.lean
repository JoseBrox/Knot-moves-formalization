import KnotGeometry.BlueBoxMeshStrip
import KnotGeometry.BlueStripPlanarComparison

/-! Read all four boundary faces and all three lane values of the
concrete marked strip, from affine transport of its selected faces. -/
noncomputable section
namespace KnotGeometry.BlueBoxMeshMarks
open Set PolygonCycle PolygonRealization BlueBoxMeshArcs BlueBoxMeshStrip
open BlueIndependentStripCharts SmoothStripChart IndependentWideStrips
open BlueTwistSlotMarks Figure2Realizations BlueSpliceData
open PlanarMeshGluing PlanarMeshArcTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev V := BlueBoxMeshData.V

def time (s : Base) : Time := ⟨(s.val-s₀)/(s₁-s₀),by
  have hs : (-1/40:ℝ)≤s.val ∧ s.val≤41/40 := s.property
  norm_num [Set.mem_Icc]
  constructor <;> linarith [hs.1,hs.2]⟩

def laneStart (i : Slot) : V := ![122,62,95] i
def laneEnd (i : Slot) : V := ![121,63,94] i

theorem edge_in_strip (u v : V) (h : (u,v)=(556,558) ∨ (u,v)=(557,559) ∨ ∃ i : Slot,(u,v)=(laneStart i,laneEnd i)) :
    ∃ f∈stripFaces,u∈vertices f ∧ v∈vertices f := by
  rcases h with h|h|⟨i,h⟩
  · cases h; exact ⟨(556,558,63),by decide +kernel,by decide +kernel,by decide +kernel⟩
  · cases h; exact ⟨(559,557,122),by decide +kernel,by decide +kernel,by decide +kernel⟩
  · fin_cases i <;> simp [laneStart,laneEnd,Matrix.cons_val_zero,Matrix.cons_val_succ] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> decide +kernel

theorem RP_556 : RP 556=(17019/100,39) := by
  have he : SP 556=(17019/100,39) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 556)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_62 : RP 62=(17079/100,40) := by
  have he : SP 62=(17079/100,40) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 62)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_95 : RP 95=(17679/100,50) := by
  have he : SP 95=(17679/100,50) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 95)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_122 : RP 122=(180,1107/20) := by
  have he : SP 122=(180,1107/20) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 122)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_557 : RP 557=(18099/100,57) := by
  have he : SP 557=(18099/100,57) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 557)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_558 : RP 558=(17061/100,39) := by
  have he : SP 558=(17061/100,39) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 558)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_63 : RP 63=(17121/100,40) := by
  have he : SP 63=(17121/100,40) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 63)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_94 : RP 94=(17721/100,50) := by
  have he : SP 94=(17721/100,50) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 94)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_121 : RP 121=(180,1093/20) := by
  have he : SP 121=(180,1093/20) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 121)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RP_559 : RP 559=(18141/100,57) := by
  have he : SP 559=(18141/100,57) := by decide +kernel
  change PlanarMeshRational.realPoint (SP 559)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_556 : RQ 556=(79/2,2391/40) := by
  have he : TP 556=(79/2,2391/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 556)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_62 : RQ 62=(40,2381/40) := by
  have he : TP 62=(40,2381/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 62)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_95 : RQ 95=(50,2181/40) := by
  have he : TP 95=(50,2181/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 95)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_122 : RQ 122=(1181/20,50) := by
  have he : TP 122=(1181/20,50) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 122)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_557 : RQ 557=(61,1961/40) := by
  have he : TP 557=(61,1961/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 557)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_558 : RQ 558=(79/2,2349/40) := by
  have he : TP 558=(79/2,2349/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 558)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_63 : RQ 63=(40,2339/40) := by
  have he : TP 63=(40,2339/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 63)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_94 : RQ 94=(50,2139/40) := by
  have he : TP 94=(50,2139/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 94)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_121 : RQ 121=(1139/20,50) := by
  have he : TP 121=(1139/20,50) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 121)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem RQ_559 : RQ 559=(61,1919/40) := by
  have he : TP 559=(61,1919/40) := by decide +kernel
  change PlanarMeshRational.realPoint (TP 559)=_
  rw [he]
  norm_num [PlanarMeshRational.realPoint]

theorem sideA_low (p : Rect) (hp : p.2.val= -b) : affineA (coords p)=mix (RP 556) (RP 558) (time p.1).val := by
  rw [RP_556,RP_558]
  apply Prod.ext <;> simp [affineA,coords,unnormY,hp,mix,time,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem sideA_high (p : Rect) (hp : p.2.val=b) : affineA (coords p)=mix (RP 557) (RP 559) (time p.1).val := by
  rw [RP_557,RP_559]
  apply Prod.ext <;> simp [affineA,coords,unnormY,hp,mix,time,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem sideB_low (p : Rect) (hp : p.2.val= -b) : affineB (coords p)=mix (RQ 556) (RQ 558) (time p.1).val := by
  rw [RQ_556,RQ_558]
  apply Prod.ext <;> simp [affineB,coords,unnormY,hp,mix,time,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem sideB_high (p : Rect) (hp : p.2.val=b) : affineB (coords p)=mix (RQ 557) (RQ 559) (time p.1).val := by
  rw [RQ_557,RQ_559]
  apply Prod.ext <;> simp [affineB,coords,unnormY,hp,mix,time,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem laneA (i : Slot) (s : Base) : chartA.map (lanePoint i s)=mix (RP (laneStart i)) (RP (laneEnd i)) (time s).val := by
  rw [chartA_lane,splice_formula]
  fin_cases i
  · change _=mix (RP 122) (RP 121) (time s).val
    rw [RP_122,RP_121]
    apply Prod.ext <;> norm_num [projection,timeA,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · change _=mix (RP 62) (RP 63) (time s).val
    rw [RP_62,RP_63]
    apply Prod.ext <;> norm_num [projection,timeA,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · change _=mix (RP 95) (RP 94) (time s).val
    rw [RP_95,RP_94]
    apply Prod.ext <;> norm_num [projection,timeA,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem laneB (i : Slot) (s : Base) : chartB.map (lanePoint i s)=mix (RQ (laneStart i)) (RQ (laneEnd i)) (time s).val := by
  rw [chartB_lane,IndependentBStrip.slot_formula]
  fin_cases i
  · change _=mix (RQ 122) (RQ 121) (time s).val
    rw [RQ_122,RQ_121]
    apply Prod.ext <;> norm_num [projection,timeB,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · change _=mix (RQ 62) (RQ 63) (time s).val
    rw [RQ_62,RQ_63]
    apply Prod.ext <;> norm_num [projection,timeB,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  · change _=mix (RQ 95) (RQ 94) (time s).val
    rw [RQ_95,RQ_94]
    apply Prod.ext <;> norm_num [projection,timeB,time,mix,List.getD,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

variable (fs : List (Face V)) (hfs : ∀ f∈stripFaces,f∈fs) (G : R2 ≃ₜ R2)
variable (hG : ∀ w : domain fs,G (evaluate RP w.val)=evaluate RQ w.val)

include hG in
theorem edge_value (u v : V) (h : ∃ f∈fs,u∈vertices f ∧ v∈vertices f) (t : Time) :
    G (mix (RP u) (RP v) t.val)=mix (RQ u) (RQ v) t.val := by
  have he := hG ⟨edgeWeights u v t.val,edge_domain fs u v t h⟩
  simpa only [evaluate_edge] using he

include hfs hG in
theorem strip_edge_value (u v : V) (h : ∃ f∈stripFaces,u∈vertices f ∧ v∈vertices f) (t : Time) :
    G (mix (RP u) (RP v) t.val)=mix (RQ u) (RQ v) t.val := by
  obtain ⟨f,hf,hu,hv⟩ := h
  exact edge_value fs G hG u v ⟨f,hfs f hf,hu,hv⟩ t

include hfs hG in
theorem sides (p : Rect) (hp : p.2.val= -b ∨ p.2.val=b) : G (affineA (coords p))=affineB (coords p) := by
  rcases hp with h|h
  · rw [sideA_low p h,sideB_low p h]
    exact strip_edge_value fs hfs G hG 556 558 (edge_in_strip _ _ (Or.inl rfl)) (time p.1)
  · rw [sideA_high p h,sideB_high p h]
    exact strip_edge_value fs hfs G hG 557 559 (edge_in_strip _ _ (Or.inr (Or.inl rfl))) (time p.1)

include hfs hG in
theorem marks (i : Slot) (s : Base) : G (chartA.map (lanePoint i s))=chartB.map (lanePoint i s) := by
  rw [laneA,laneB]
  exact strip_edge_value fs hfs G hG _ _ (edge_in_strip _ _ (Or.inr (Or.inr ⟨i,rfl⟩))) (time s)

#print axioms edge_in_strip
#print axioms laneA
#print axioms laneB
#print axioms sides
#print axioms marks
end KnotGeometry.BlueBoxMeshMarks
