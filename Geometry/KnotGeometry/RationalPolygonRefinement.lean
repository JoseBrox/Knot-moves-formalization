import KnotGeometry.PlanarMeshArcCoverage

/-! A rational subdivision of the actual polygon parameter circle.
A common subdivision of two independently drawn polygons may have
completely different source and target rational times. Every row is
checked against an actual old edge, including both endpoints. -/
noncomputable section
namespace KnotGeometry.RationalPolygonRefinement
open Set PolygonCycle PolygonRealization MarkedCircleSubdivision
open PlanarMeshArcTransport PlanarMeshArcCoverage

structure Row (P : Polygon) where
  edge : Edge P.n
  lo : ℚ
  hi : ℚ

structure Data (P : Polygon) (k : ℕ) where
  t : ℕ → ℚ
  row : Edge k → Row P
  first : t 0=0
  last : t (k+1)=P.n+1
  strict : ∀ i : Edge k,t i.val<t (i.val+1)
  bounds : ∀ i : Edge k,0≤(row i).lo ∧ (row i).lo≤1 ∧ 0≤(row i).hi ∧ (row i).hi≤1
  start : ∀ i : Edge k,t i.val=(row i).edge.val+(row i).lo
  finish : ∀ i : Edge k,t (i.val+1)=(row i).edge.val+(row i).hi

namespace Data
variable {P : Polygon} {k : ℕ} (D : Data P k)

def times : Times k P.n where
  times i := D.t i
  zero := by exact_mod_cast D.first
  last := by unfold period; exact_mod_cast D.last
  strict := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    have he := D.strict ⟨i,hi⟩
    exact_mod_cast he

def curve : Domain k ≃ₜ Domain P.n := reparam D.times

def sampleLo (i : Edge k) : Time := rationalTime (D.row i).lo ⟨(D.bounds i).1,(D.bounds i).2.1⟩
def sampleHi (i : Edge k) : Time := rationalTime (D.row i).hi ⟨(D.bounds i).2.2.1,(D.bounds i).2.2.2⟩

theorem sample_time (i : Edge k) (s : Time) :
    D.curve (sample i s)=sample (D.row i).edge (mixTime (D.sampleLo i) (D.sampleHi i) s) := by
  apply reparam_sample_of_time
  have h₀ : D.times.times i.val=timeCoord (D.row i).edge (D.sampleLo i) := by
    change (D.t i.val:ℝ)=_
    rw [D.start]
    simp [timeCoord,sampleLo,rationalTime]
  have h₁ : D.times.times (i.val+1)=timeCoord (D.row i).edge (D.sampleHi i) := by
    change (D.t (i.val+1):ℝ)=_
    rw [D.finish]
    simp [timeCoord,sampleHi,rationalTime]
  rw [time_mix,← h₀,← h₁]
  rfl

theorem projected_arc (i : Edge k) (s : Time) :
    projection (polygonMap P (D.curve (sample i s)))=
      mix (PlanarMeshRational.realPoint (edgePoint P (D.row i).edge (D.row i).lo))
          (PlanarMeshRational.realPoint (edgePoint P (D.row i).edge (D.row i).hi)) s.val := by
  rw [D.sample_time,edgePoint_cast _ _ _ ⟨(D.bounds i).1,(D.bounds i).2.1⟩,
    edgePoint_cast _ _ _ ⟨(D.bounds i).2.2.1,(D.bounds i).2.2.2⟩]
  change projection (PolygonRealization.segment (P.at (D.row i).edge) (P.at (next (D.row i).edge)) (mixTime (D.sampleLo i) (D.sampleHi i) s))=
    mix (projection (PolygonRealization.segment (P.at (D.row i).edge) (P.at (next (D.row i).edge)) (D.sampleLo i)))
      (projection (PolygonRealization.segment (P.at (D.row i).edge) (P.at (next (D.row i).edge)) (D.sampleHi i))) s.val
  apply Prod.ext <;> simp [projection,PolygonRealization.segment,mix,mixTime,lerp,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem vertex_value (i : Edge k) (j : Edge P.n) (hj : D.t i.val=j.val) : D.curve (vertex i)=vertex j := by
  apply reparam_vertex
  change (D.t i.val:ℝ)=(j.val:ℝ)
  exact_mod_cast hj

end Data

variable (L : Link) (count : Component L → ℕ) (C : ∀ c : Component L,Data (L.get c) (count c))
abbrev Params := Σ c : Component L,Domain (count c)

def param : Params L count ≃ₜ Parameter L where
  toFun x := ⟨x.1,(C x.1).curve x.2⟩
  invFun x := ⟨x.1,(C x.1).curve.symm x.2⟩
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp
  continuous_toFun := continuous_sigma (fun i => continuous_sigmaMk.comp (C i).curve.continuous)
  continuous_invFun := continuous_sigma (fun i => continuous_sigmaMk.comp (C i).curve.symm.continuous)

#print axioms Data.times
#print axioms Data.projected_arc
#print axioms Data.vertex_value
#print axioms param
end KnotGeometry.RationalPolygonRefinement
