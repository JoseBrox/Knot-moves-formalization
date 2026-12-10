import KnotGeometry.RelativeHeightLift

/-! A spatial lift with an independently prescribed height shear on a
closed planar region. Agreement on link fibres is the only extension
condition; the whole inverse is again an explicit homeomorphism. -/
noncomputable section
namespace KnotGeometry.PrescribedHeightShear
open Set PolygonRealization VerticalHeightShear
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem extend_prescribed (p : K → R2) (hp : Continuous p) (h : K → ℝ) (hh : Continuous h)
    (hf : ∀ x y,p x=p y → h x=h y) (C : Set R2) (hC : IsClosed C)
    (d₀ : R2 → ℝ) (hd₀ : Continuous d₀) (hagree : ∀ x,p x∈C → h x=d₀ (p x)) :
    ∃ D : R2 → ℝ,Continuous D ∧ (∀ x,D (p x)=h x) ∧ (∀ q∈C,D q=d₀ q) := by
  obtain ⟨d,hd,he⟩ := extend_difference p hp h hh hf
  obtain ⟨E,hE,hEK,hEC⟩ := RelativeHeightLift.extend_zero (range p) Cᶜ (isCompact_range hp).isClosed
    hC.isOpen_compl (fun q => d q-d₀ q) (hd.sub hd₀) (by
      rintro q ⟨x,rfl⟩ hq
      change d (p x)-d₀ (p x)=0
      rw [he,hagree x (by simpa using hq),sub_self])
  refine ⟨fun q => d₀ q+E q,hd₀.add hE,?_,?_⟩
  · intro x; change d₀ (p x)+E (p x)=h x; rw [hEK _ (mem_range_self x),he]; ring
  · intro q hq; change d₀ q+E q=d₀ q; rw [hEC q (by simpa using hq),add_zero]

theorem ambient_prescribed (p : K → R2) (hp : Continuous p) (h₀ h₁ : K → ℝ)
    (h₀c : Continuous h₀) (h₁c : Continuous h₁)
    (hf : ∀ x y,p x=p y → h₁ x-h₀ x=h₁ y-h₀ y)
    (P : R2 ≃ₜ R2) (C : Set R2) (hC : IsClosed C)
    (d₀ : R2 → ℝ) (hd₀ : Continuous d₀) (hagree : ∀ x,p x∈C → h₁ x-h₀ x=d₀ (p x)) :
    ∃ H : (R2 × ℝ) ≃ₜ (R2 × ℝ), (∀ x,H (p x,h₀ x)=(P (p x),h₁ x)) ∧
      (∀ q z,q∈C → H (q,z)=(P q,z+d₀ q)) := by
  obtain ⟨D,hD,hDK,hDC⟩ := extend_prescribed p hp (fun x => h₁ x-h₀ x) (h₁c.sub h₀c) hf C hC d₀ hd₀ hagree
  let H := (shear D hD).trans (P.prodCongr (Homeomorph.refl ℝ))
  refine ⟨H,?_,?_⟩
  · intro x; change (P (p x),h₀ x+D (p x))=(P (p x),h₁ x); rw [hDK]; congr 1; ring
  · intro q z hq; change (P q,z+D q)=(P q,z+d₀ q); rw [hDC q hq]

#print axioms extend_prescribed
#print axioms ambient_prescribed
end KnotGeometry.PrescribedHeightShear
