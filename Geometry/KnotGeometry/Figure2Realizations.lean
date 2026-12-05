import KnotGeometry.PolygonData
import Figure2Blowdown
import Figure2Isotopy

/-! The finite polygon coordinates are checked in Lean, and their
    actual crossing visits are compared to the original Lean words.
    No correctness property of the drawing software is assumed. -/

noncomputable section

namespace KnotGeometry.Figure2Realizations

open PolygonRealization
open KnotMoves

/-- A witness for the unframed projected realization of the indicated
    framed Gauss data. The integer framings are NOT yet identified with
    parametrized tubular neighborhoods. -/
structure RealizedProjection (d : FramedLinks.Diagram) where
  polygons : Link
  good : Good polygons
  word_eq : words polygons = d.components
  positive_eq : (positiveLabels polygons).toFinset = d.positive.toFinset

def RealizedProjection.embedding {d : FramedLinks.Diagram} (r : RealizedProjection d) :
    (Σ _ : Component r.polygons, Circle) ≃ₜ
      ↥(Set.range (linkMap r.polygons)) :=
  linkHomeo r.polygons r.good

def sourceD : FramedLinks.Diagram := ⟨[Figure2.initial],[-1],Figure2.positive⟩

def sourceTwisted : FramedLinks.Diagram :=
  ⟨[Figure2.Blowdown.blownWord],[-1],Figure2.Blowdown.blownPositive⟩

def sourceCommon : FramedLinks.Diagram :=
  ⟨[Figure2.Isotopy.commonBlack,Figure2.Isotopy.commonRed],[0,1],Figure2.Isotopy.commonPositive⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelA_check : check panelA = true := by decide +kernel

set_option maxRecDepth 10000 in
def panelA_realized : RealizedProjection Figure2.Panels.panelA :=
  ⟨panelA,check_good _ panelA_check,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelB_check : check panelB = true := by decide +kernel

set_option maxRecDepth 10000 in
def panelB_realized : RealizedProjection Figure2.Panels.panelB :=
  ⟨panelB,check_good _ panelB_check,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelC_check : check panelC = true := by decide +kernel

set_option maxRecDepth 10000 in
def panelC_realized : RealizedProjection Figure2.Panels.panelC :=
  ⟨panelC,check_good _ panelC_check,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem panelD_check : check panelD = true := by decide +kernel

set_option maxRecDepth 10000 in
def panelD_realized : RealizedProjection sourceD :=
  ⟨panelD,check_good _ panelD_check,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem twistedC_check : check twistedC = true := by decide +kernel

set_option maxRecDepth 10000 in
def twistedC_realized : RealizedProjection sourceTwisted :=
  ⟨twistedC,check_good _ twistedC_check,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem commonBC_check : check commonBC = true := by decide +kernel

set_option maxRecDepth 10000 in
def commonBC_realized : RealizedProjection sourceCommon :=
  ⟨commonBC,check_good _ commonBC_check,by decide +kernel,by decide +kernel⟩

#print axioms panelA_realized
#print axioms panelB_realized
#print axioms panelC_realized
#print axioms panelD_realized
#print axioms twistedC_realized
#print axioms commonBC_realized

end KnotGeometry.Figure2Realizations
