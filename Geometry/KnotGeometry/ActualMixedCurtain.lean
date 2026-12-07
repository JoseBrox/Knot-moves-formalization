import KnotGeometry.MixedCurtain
import KnotGeometry.BlueReferenceSystem

/-! Exact puncture lists for the two vertical annuli of the actual A
upper/lower pair. The integer witness is checked in the kernel; the
continuous hit theorem excludes every other real parameter. -/
noncomputable section
namespace KnotGeometry.ActualMixedCurtain
open Set PolygonCycle PolygonRealization Figure2Realizations
open BlueReferenceSystem MixedCurtain
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev U := P 0
abbrev D := P 1

def upperHits : List (Edge U.n × Edge D.n) :=
  [(22,4),(23,63),(25,15),(26,52),(27,59),(28,8),(31,9),(32,58)]
def lowerHits : List (Edge D.n × Edge U.n) :=
  [(2,20),(14,34),(53,33),(65,19)]

theorem heightCertificate : (edgeList panelA).all (fun e => decide
    ((start panelA e).visit≠0 → (start panelA e).z=if (start panelA e).visit>0 then 1 else -1)) = true := by decide +kernel

theorem height_exact (e : E panelA) (hv : (start panelA e).visit≠0) :
    (start panelA e).z=if (start panelA e).visit>0 then 1 else -1 :=
  (of_decide_eq_true (List.all_eq_true.mp heightCertificate e (edgeList_complete _ e))) hv

theorem upperCertificate : ∀ (i : Edge U.n) (j : Edge D.n),
    (sameXY (U.at i) (D.at j) ∧ (U.at i).z = -1 ∧ (D.at j).z=1) ↔ (i,j)∈upperHits := by decide +kernel

theorem lowerCertificate : ∀ (i : Edge D.n) (j : Edge U.n),
    (sameXY (D.at i) (U.at j) ∧ (D.at i).z = -1 ∧ (U.at j).z=1) ↔ (i,j)∈lowerHits := by decide +kernel

def upperPoint (q : Domain U.n) : Parameter panelA := ⟨idx 0,q⟩
def lowerPoint (q : Domain D.n) : Parameter panelA := ⟨idx 1,q⟩

theorem upper_hits (q : Domain U.n) (p : Domain D.n) (t : Time) :
    curtain panelA (upperPoint q) t=linkMap panelA (lowerPoint p) ↔
    ∃ (i : Edge U.n) (j : Edge D.n), (i,j)∈upperHits ∧ q=vertex i ∧ p=vertex j ∧ t=mid := by
  have hn : (upperPoint q).1≠(lowerPoint p).1 := by change idx 0≠idx 1; decide
  rw [hit_iff panelA panelA_realized.good height_exact _ _ hn t]
  constructor
  · rintro ⟨⟨a,i⟩,⟨b,j⟩,hq,hp,hxy,hz,hz',ht⟩
    have ha : idx 0=a := congrArg Sigma.fst hq
    have hb : idx 1=b := congrArg Sigma.fst hp
    subst a; subst b
    have hq' : q=vertex i := eq_of_heq (Sigma.mk.inj_iff.mp hq).2
    have hp' : p=vertex j := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    exact ⟨i,j,(upperCertificate i j).mp ⟨hxy,hz,hz'⟩,hq',hp',ht⟩
  · rintro ⟨i,j,hm,rfl,rfl,ht⟩
    obtain ⟨hxy,hz,hz'⟩ := (upperCertificate i j).mpr hm
    exact ⟨⟨idx 0,i⟩,⟨idx 1,j⟩,rfl,rfl,hxy,hz,hz',ht⟩

theorem lower_hits (q : Domain D.n) (p : Domain U.n) (t : Time) :
    curtain panelA (lowerPoint q) t=linkMap panelA (upperPoint p) ↔
    ∃ (i : Edge D.n) (j : Edge U.n), (i,j)∈lowerHits ∧ q=vertex i ∧ p=vertex j ∧ t=mid := by
  have hn : (lowerPoint q).1≠(upperPoint p).1 := by change idx 1≠idx 0; decide
  rw [hit_iff panelA panelA_realized.good height_exact _ _ hn t]
  constructor
  · rintro ⟨⟨a,i⟩,⟨b,j⟩,hq,hp,hxy,hz,hz',ht⟩
    have ha : idx 1=a := congrArg Sigma.fst hq
    have hb : idx 0=b := congrArg Sigma.fst hp
    subst a; subst b
    have hq' : q=vertex i := eq_of_heq (Sigma.mk.inj_iff.mp hq).2
    have hp' : p=vertex j := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    exact ⟨i,j,(lowerCertificate i j).mp ⟨hxy,hz,hz'⟩,hq',hp',ht⟩
  · rintro ⟨i,j,hm,rfl,rfl,ht⟩
    obtain ⟨hxy,hz,hz'⟩ := (lowerCertificate i j).mpr hm
    exact ⟨⟨idx 1,i⟩,⟨idx 0,j⟩,rfl,rfl,hxy,hz,hz',ht⟩

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem upper_sum : (upperHits.map fun ij => sign (U.at ij.1).positive).sum=0 := by decide +kernel
theorem lower_sum : (lowerHits.map fun ij => sign (D.at ij.1).positive).sum=0 := by decide +kernel

#print axioms heightCertificate
#print axioms upperCertificate
#print axioms lowerCertificate
#print axioms upper_hits
#print axioms lower_hits
#print axioms upper_sum
#print axioms lower_sum
end KnotGeometry.ActualMixedCurtain
