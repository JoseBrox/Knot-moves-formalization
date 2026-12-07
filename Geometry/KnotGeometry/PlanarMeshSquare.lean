import KnotGeometry.PlanarMeshCover

/-! A square's oriented boundary has degree +1 about every interior
point. Together with the exact edge-balance theorem this proves full
closed-square coverage by a finite list of closed triangles. -/
noncomputable section
namespace KnotGeometry.PlanarMeshSquare
open Set BoundaryDegree GlobalFraming FramingCoordinates SolidTorusExtension
open PuncturedGridDegree PerimeterHomotopy SquarePhaseDegree
open PlanarMeshCover
open scoped Topology
set_option maxHeartbeats 1500000

variable (L : ℝ)

def square : Set Point := Icc (0:ℝ) L ×ˢ Icc (0:ℝ) L
def openSquare : Set Point := Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) L
def boundary : List Edge := [((0,0),(L,0)),((L,0),(L,L)),((L,L),(0,L)),((0,L),(0,0))]

def place (q : Perimeter) : Point := (L/2,L/2)+(L/2) • q.val

def movingPuncture (p : Point) (s : Interval) : Point := interp p (L/2,L/2) s

theorem moving_inside (hL : 0<L) (p : Point) (hp : p∈openSquare L) (s : Interval) : movingPuncture L p s∈openSquare L := by
  have hc : Convex ℝ (openSquare L) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  exact hc.segment_subset hp ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩ (interp_mem _ _ s)

theorem place_off (hL : 0<L) (q : Perimeter) : place L q∉openSquare L := by
  have h := (square_mem q.val).mp q.property
  intro hp
  change (0<L/2+L/2*q.val.1 ∧ L/2+L/2*q.val.1<L) ∧ (0<L/2+L/2*q.val.2 ∧ L/2+L/2*q.val.2<L) at hp
  have h₁ : |q.val.1|<1 := by
    apply abs_lt.mpr
    constructor <;> nlinarith [mul_pos (show 0<L/2 by linarith) (show 0<1 by norm_num)]
  have h₂ : |q.val.2|<1 := by
    apply abs_lt.mpr
    constructor <;> nlinarith [mul_pos (show 0<L/2 by linarith) (show 0<1 by norm_num)]
  exact (ne_of_lt (max_lt h₁ h₂)) h

def motionVector (p : Point) (s : Interval) (q : Perimeter) : Point := place L q-movingPuncture L p s

theorem motion_ne (hL : 0<L) (p : Point) (hp : p∈openSquare L) (s : Interval) (q : Perimeter) : xy (motionVector L p s q)≠0 := by
  intro he
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  have h : motionVector L p s q=0 := Prod.ext h₁ h₂
  have eq := sub_eq_zero.mp h
  exact place_off L hL q (eq ▸ moving_inside L hL p hp s)

def phaseMotion (hL : 0<L) (p : Point) (hp : p∈openSquare L) (x : Interval × Perimeter) : Circle :=
  unitFactor (xy (motionVector L p x.1 x.2)) (motion_ne L hL p hp x.1 x.2)

theorem phaseMotion_continuous (hL : 0<L) (p : Point) (hp : p∈openSquare L) : Continuous (phaseMotion L hL p hp) := by
  apply continuous_unitFactor
  apply xy_continuous.comp
  unfold motionVector place movingPuncture interp
  fun_prop

def family (hL : 0<L) (p : Point) (hp : p∈openSquare L) : Loop4Homotopy where
  bottom := ⟨fun x => phaseMotion L hL p hp (x.1,bottom x.2),(phaseMotion_continuous L hL p hp).comp (continuous_fst.prodMk (bottom_continuous.comp continuous_snd))⟩
  right := ⟨fun x => phaseMotion L hL p hp (x.1,right x.2),(phaseMotion_continuous L hL p hp).comp (continuous_fst.prodMk (right_continuous.comp continuous_snd))⟩
  top := ⟨fun x => phaseMotion L hL p hp (x.1,top x.2),(phaseMotion_continuous L hL p hp).comp (continuous_fst.prodMk (top_continuous.comp continuous_snd))⟩
  left := ⟨fun x => phaseMotion L hL p hp (x.1,left x.2),(phaseMotion_continuous L hL p hp).comp (continuous_fst.prodMk (left_continuous.comp continuous_snd))⟩
  br := by intro s; change phaseMotion L hL p hp (s,bottom hi)=phaseMotion L hL p hp (s,right lo); rw [SquarePhaseDegree.br]
  rt := by intro s; change phaseMotion L hL p hp (s,right hi)=phaseMotion L hL p hp (s,top hi); rw [SquarePhaseDegree.rt]
  tl := by intro s; change phaseMotion L hL p hp (s,top lo)=phaseMotion L hL p hp (s,left hi); rw [SquarePhaseDegree.tl]
  lb := by intro s; change phaseMotion L hL p hp (s,left lo)=phaseMotion L hL p hp (s,bottom lo); rw [SquarePhaseDegree.lb]

theorem phase_final (hL : 0<L) (p : Point) (hp : p∈openSquare L) (q : Perimeter) : phaseMotion L hL p hp (hi,q)=SquarePhaseDegree.phase q := by
  have h : xy (motionVector L p hi q)=(L/2:ℝ) • xy q.val := by
    unfold motionVector place movingPuncture
    rw [interp_hi]
    apply Complex.ext <;> simp [xy,Complex.smul_re,Complex.smul_im] <;> ring
  apply Subtype.ext
  change xy (motionVector L p hi q)/(‖xy (motionVector L p hi q)‖:ℂ)=xy q.val/(‖xy q.val‖:ℂ)
  rw [h,norm_smul,Real.norm_of_nonneg (by positivity : 0≤L/2),Complex.real_smul]
  push_cast
  field_simp [show L≠0 from hL.ne',Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (xy_ne q)).ne'] <;> ring

theorem family_final (hL : 0<L) (p : Point) (hp : p∈openSquare L) : loopChange (loopAt (family L hL p hp) hi)=2*Real.pi := by
  change phaseChange (fun t => phaseMotion L hL p hp (hi,bottom t)) _+phaseChange (fun t => phaseMotion L hL p hp (hi,right t)) _-
    phaseChange (fun t => phaseMotion L hL p hp (hi,top t)) _-phaseChange (fun t => phaseMotion L hL p hp (hi,left t)) _= _
  rw [phaseChange_congr _ (SquarePhaseDegree.phase_continuous.comp bottom_continuous) (fun t => phase_final L hL p hp (bottom t)),
      phaseChange_congr _ (SquarePhaseDegree.phase_continuous.comp right_continuous) (fun t => phase_final L hL p hp (right t)),
      phaseChange_congr _ (SquarePhaseDegree.phase_continuous.comp top_continuous) (fun t => phase_final L hL p hp (top t)),
      phaseChange_congr _ (SquarePhaseDegree.phase_continuous.comp left_continuous) (fun t => phase_final L hL p hp (left t))]
  exact square_degree

theorem place_bottom (t : Interval) : place L (bottom t)=interp (0,0) (L,0) t := by
  apply Prod.ext <;> simp [place,bottom,linear,interp] <;> ring
theorem place_right (t : Interval) : place L (right t)=interp (L,0) (L,L) t := by
  apply Prod.ext <;> simp [place,right,linear,interp] <;> ring
theorem place_top (t : Interval) : place L (top t)=interp (0,L) (L,L) t := by
  apply Prod.ext <;> simp [place,top,linear,interp] <;> ring
theorem place_left (t : Interval) : place L (left t)=interp (0,0) (0,L) t := by
  apply Prod.ext <;> simp [place,left,linear,interp] <;> ring

theorem edge_start (hL : 0<L) (p : Point) (hp : p∈openSquare L)
    (q : Interval → Perimeter) (hq : Continuous q) (e : Edge) (he : ∀ t,place L (q t)=interp e.1 e.2 t) :
    phaseChange (fun t => phaseMotion L hL p hp (lo,q t)) ((phaseMotion_continuous L hL p hp).comp (continuous_const.prodMk hq))=angle p e := by
  have hn : p∉segment ℝ e.1 e.2 := by
    intro h
    rw [segment_eq_image] at h
    obtain ⟨t,ht,he'⟩ := h
    let u : Interval := ⟨t,ht⟩
    have heq : interp e.1 e.2 u=p := he'
    exact place_off L hL (q u) (by rwa [he u,heq])
  rw [angle_value _ _ hn]
  apply phaseChange_congr
  intro t
  apply Subtype.ext
  change xy (motionVector L p lo (q t))/(‖xy (motionVector L p lo (q t))‖:ℂ)=xy (interp e.1 e.2 t-p)/(‖xy (interp e.1 e.2 t-p)‖:ℂ)
  unfold motionVector movingPuncture
  rw [interp_lo,he]

theorem boundary_degree (hL : 0<L) (p : Point) (hp : p∈openSquare L) : ((boundary L).map (angle p)).sum=2*Real.pi := by
  have h := (loop_homotopy (family L hL p hp)).symm.trans (family_final L hL p hp)
  change phaseChange (fun t => phaseMotion L hL p hp (lo,bottom t)) _+
    phaseChange (fun t => phaseMotion L hL p hp (lo,right t)) _-
    phaseChange (fun t => phaseMotion L hL p hp (lo,top t)) _-
    phaseChange (fun t => phaseMotion L hL p hp (lo,left t)) _= _ at h
  rw [edge_start L hL p hp bottom bottom_continuous ((0,0),(L,0)) (place_bottom L),
      edge_start L hL p hp right right_continuous ((L,0),(L,L)) (place_right L),
      edge_start L hL p hp top top_continuous ((0,L),(L,L)) (place_top L),
      edge_start L hL p hp left left_continuous ((0,0),(0,L)) (place_left L)] at h
  change angle p ((0,0),(L,0))+(angle p ((L,0),(L,L))+(angle p (reverseEdge ((0,L),(L,L)))+(angle p (reverseEdge ((0,0),(0,L)))+0)))= _
  rw [angle_reverse,angle_reverse]
  linarith

theorem closed_cover (hL : 0<L) (ts : List Triangle) (hbal : balanced ts (boundary L)) : square L⊆⋃ T ∈ ts, hull T := by
  classical
  let U := ⋃ T ∈ ts, hull T
  have hU : IsClosed U := by
    have he : U=⋃ T ∈ (ts.toFinset : Set Triangle), hull T := by simp [U]
    rw [he]
    exact ((ts.toFinset.finite_toSet).isCompact_biUnion (fun T _ => hull_compact T)).isClosed
  have hinside : openSquare L⊆U := by
    intro p hp
    by_contra! hn
    have hmiss (T : Triangle) (hT : T∈ts) : p∉hull T := by intro h; exact hn (mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨hT,h⟩⟩)
    have h := boundary_zero_if_missed p ts (boundary L) hbal hmiss
    rw [boundary_degree L hL p hp] at h
    linarith [Real.pi_pos]
  have he : closure (openSquare L)=square L := by
    rw [openSquare,closure_prod_eq,closure_Ioo hL.ne,square]
  rw [← he]
  exact closure_minimal hinside hU

#print axioms motion_ne
#print axioms boundary_degree
#print axioms closed_cover
end KnotGeometry.PlanarMeshSquare
