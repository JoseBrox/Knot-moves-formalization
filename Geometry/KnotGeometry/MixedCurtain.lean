import KnotGeometry.PolygonRealization

/-! Lift a polygon vertically by four height units. The resulting
annulus has precisely the mixed undercrossing punctures when the
crossing heights are ±1. The proof concerns every real parameter. -/
noncomputable section
namespace KnotGeometry.MixedCurtain
open Set PolygonCycle PolygonRealization

variable (L : Link)

def curtain (q : Parameter L) (t : Time) : R3 :=
  ((linkMap L q).1,(linkMap L q).2.1,(linkMap L q).2.2+4*t.val)

theorem curtain_continuous : Continuous (fun p : Parameter L × Time => curtain L p.1 p.2) := by
  have h := (continuous_linkMap L).comp (continuous_fst : Continuous (Prod.fst : Parameter L × Time → Parameter L))
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))

theorem curtain_bottom (q : Parameter L) : curtain L q zeroTime=linkMap L q := by
  simp [curtain,zeroTime]

def mid : Time := ⟨1/2,by norm_num⟩


/-- The height hypothesis refers only to the nonzero visits in the
checked coordinate file. No topological linking formula is used. -/
theorem hit_iff (h : Good L) (hz : ∀ e : E L,(start L e).visit≠0 →
    (start L e).z=if (start L e).visit>0 then 1 else -1)
    (q p : Parameter L) (hc : q.1≠p.1) (t : Time) :
    curtain L q t=linkMap L p ↔
    ∃ e f : E L,q=vertexLink L e ∧ p=vertexLink L f ∧
      sameXY (start L e) (start L f) ∧ (start L e).z = -1 ∧ (start L f).z=1 ∧ t=mid := by
  constructor
  · intro he
    have hne : q≠p := fun e => hc (congrArg Sigma.fst e)
    have hp := congrArg (fun x : R3 => projection x) he
    change projection (linkMap L q)=projection (linkMap L p) at hp
    obtain ⟨e,f,hef,hq,hp,hxy⟩ := projection_collision L h hne hp
    have hv := (h.pair e f hef).2
    obtain ⟨hv0,hv1⟩ := hv.2.2.1.mp hxy
    have hf0 : (start L f).visit≠0 := by rw [hv1]; exact neg_ne_zero.mpr hv0
    have hez := hz e hv0
    have hfz := hz f hf0
    have hh := congrArg (fun x : R3 => x.2.2) he
    rw [hq,hp] at hh
    change (linkMap L (vertexLink L e)).2.2+4*t.val=(linkMap L (vertexLink L f)).2.2 at hh
    rw [vertex_value,vertex_value] at hh
    change ((start L e).z:ℝ)+4*t.val=(start L f).z at hh
    by_cases hpos : (start L e).visit>0
    · have hneg : ¬ (start L f).visit>0 := by rw [hv1]; omega
      rw [if_pos hpos] at hez
      rw [if_neg hneg] at hfz
      rw [hez,hfz] at hh
      norm_num at hh
      linarith [t.property.1]
    · have hpos' : (start L f).visit>0 := by rw [hv1]; omega
      rw [if_neg hpos] at hez
      rw [if_pos hpos'] at hfz
      rw [hez,hfz] at hh
      norm_num at hh
      exact ⟨e,f,hq,hp,hxy,hez,hfz,Subtype.ext (by change t.val=1/2; linarith)⟩
  · rintro ⟨e,f,rfl,rfl,hxy,he,hf,rfl⟩
    unfold curtain
    rw [vertex_value,vertex_value]
    apply Prod.ext
    · change ((start L e).x:ℝ)=(start L f).x; exact_mod_cast hxy.1
    · apply Prod.ext
      · change ((start L e).y:ℝ)=(start L f).y; exact_mod_cast hxy.2
      · change ((start L e).z:ℝ)+4*mid.val=(start L f).z
        rw [he,hf]
        norm_num [mid]

theorem height_bound (P : Polygon) (hz : ∀ i : Edge P.n,-1≤(P.at i).z ∧ (P.at i).z≤1)
    (q : Domain P.n) : -(1:ℝ)≤(polygonMap P q).2.2 ∧ (polygonMap P q).2.2≤1 := by
  obtain ⟨i,t,_,rfl⟩ := halfOpen q
  have h₁ : -(1:ℝ)≤(P.at i).z := by exact_mod_cast (hz i).1
  have h₂ : (P.at i).z≤(1:ℝ) := by exact_mod_cast (hz i).2
  have h₃ : -(1:ℝ)≤(P.at (next i)).z := by exact_mod_cast (hz (next i)).1
  have h₄ : (P.at (next i)).z≤(1:ℝ) := by exact_mod_cast (hz (next i)).2
  change -(1:ℝ)≤lerp (P.at i).z (P.at (next i)).z t.val ∧ lerp (P.at i).z (P.at (next i)).z t.val≤1
  unfold lerp
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h₁),
    mul_nonneg t.property.1 (sub_nonneg.mpr h₃),mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr h₂),
    mul_nonneg t.property.1 (sub_nonneg.mpr h₄)]

#print axioms curtain_continuous
#print axioms hit_iff
#print axioms height_bound
end KnotGeometry.MixedCurtain
