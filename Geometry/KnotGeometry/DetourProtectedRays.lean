import KnotGeometry.CompactDetourMotion

/-! The two-stage detour preserves the actual complementary lower
line during the band motion and the two outward radial continuations
of the meridian disk during the collar motion. Both statements are
pointwise, not just preservation of their set or endpoints. -/
noncomputable section
namespace KnotGeometry.DetourProtectedRays
open Set PolygonCycle
open SlabMoves (Space)
open CompactDetourMotion
open scoped Topology
set_option maxHeartbeats 6000000

def onProtectedRays (p : Space) : Prop :=
  (p.1.1=1 ∧ (p.1.2≤0 ∨ 1≤p.1.2)) ∨
    (1≤p.1.1 ∧ (p.1.2=1-p.1.1 ∨ p.1.2=p.1.1))

theorem original_fixed (t : Time) (p : Space) (hp : onProtectedRays p) :
    AmbientDetour.motion t p=p := by
  rcases p with ⟨⟨x,y⟩,z⟩
  change (x=1 ∧ (y≤0 ∨ 1≤y)) ∨ (1≤x ∧ (y=1-x ∨ y=x)) at hp
  by_cases hx : 3/2≤x
  · exact AmbientDetour.motion_fixed t _ (Or.inr (Or.inl hx))
  have hden : 0<2-x := by linarith
  have hd : AmbientDetour.denom (2-x)=2-x :=
    max_eq_right (by linarith)
  have h : 1/2≤|(y-1/2)/(2-x)| := by
    rw [abs_div,abs_of_pos hden]
    apply (le_div_iff₀ hden).mpr
    rcases hp with ⟨rfl,hy|hy⟩|⟨hx',hy|hy⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [hy,abs_of_nonpos (by linarith)]
      linarith
    · rw [hy,abs_of_nonneg (by linarith)]
      linarith
  change AmbientDetour.chart.symm
    (AmbientDetour.localMotion t (AmbientDetour.chart ((x,y),z)))=((x,y),z)
  have he : AmbientDetour.localMotion t (AmbientDetour.chart ((x,y),z))=
      AmbientDetour.chart ((x,y),z) := by
    apply AmbientDetour.local_fixed
    right; right; left
    change 1/2≤|(y-1/2)/AmbientDetour.denom (2-x)|
    rw [hd]
    exact h
  rw [he,Homeomorph.symm_apply_apply]

theorem compress_protected (e : ℝ) (he : 0<e) (p : Space)
    (hp : onProtectedRays p) : onProtectedRays (compress e p) := by
  rcases p with ⟨⟨x,y⟩,z⟩
  change (x=1 ∧ (y≤0 ∨ 1≤y)) ∨ (1≤x ∧ (y=1-x ∨ y=x)) at hp
  change (compressReal e x=1 ∧ (compressReal e y≤0 ∨ 1≤compressReal e y)) ∨
    (1≤compressReal e x ∧
      (compressReal e y=1-compressReal e x ∨ compressReal e y=compressReal e x))
  rcases hp with ⟨rfl,hy|hy⟩|⟨hx,hy|hy⟩
  · left
    rw [mid e 1 (by norm_num),low e y hy]
    exact ⟨rfl,Or.inl (mul_nonpos_of_nonneg_of_nonpos he.le hy)⟩
  · left
    rw [mid e 1 (by norm_num),high e y hy]
    exact ⟨rfl,Or.inr (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hy)])⟩
  · right
    rw [hy,high e x hx,low e (1-x) (by linarith)]
    exact ⟨by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx)],Or.inl (by ring)⟩
  · right
    rw [hy,high e x hx]
    exact ⟨by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx)],Or.inr rfl⟩

theorem protected_preimage (e : ℝ) (he : 0<e) (p : Space)
    (hp : onProtectedRays (compress e p)) : onProtectedRays p := by
  have hh := compress_protected e⁻¹ (inv_pos.mpr he) _ hp
  rwa [compress_inverse e he p] at hh

section Actual
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {U : Set Space}
variable (F : ↥U → X) (hF : Topology.IsOpenEmbedding F)
variable (e : ℝ) (he : 0<e) (hfit : ∀ p : K,compress e p.val∈U)

theorem actual_protected (t : Time) (p : ↥U) (hp : onProtectedRays p.val) :
    actualMotion F hF e he hfit t (F p)=F p := by
  by_cases h : F p∈F '' (liftBox e hfit '' inside)
  · obtain ⟨q,⟨k,hk,hq⟩,heq⟩ := h
    have hh : liftBox e hfit k=p := hF.injective ((congrArg F hq).trans heq)
    have hpp : onProtectedRays (compress e k.val) := by
      change onProtectedRays (liftBox e hfit k).val
      rw [hh]
      exact hp
    have hk' : onProtectedRays k.val := protected_preimage e he _ hpp
    have hfix : boxMotion t k=k := Subtype.ext (original_fixed t k.val hk')
    rw [← hh,actualMotion_on F hF e he hfit,hfix]
  · exact actualMotion_fixed F hF e he hfit t (F p) h

end Actual

#print axioms original_fixed
#print axioms compress_protected
#print axioms protected_preimage
#print axioms actual_protected
end KnotGeometry.DetourProtectedRays
