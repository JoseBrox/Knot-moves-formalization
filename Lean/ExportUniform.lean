import UniformSurgery

/-! Diagnostic export only; no proof depends on evaluation of this file. -/
namespace KnotMoves.Figure2.Uniform

open Named

/-- Distinct fixed and block namespaces. The Cantor pairing formula is
    used only to export numeric Gauss labels for independent checking. -/
def nameNumber : Name → Nat
  | .fixed n => 2*n+1
  | .block k j => 2*((k+j)*(k+j+1)/2+j+1)

def signedVisit (v : Visit Name) : Int :=
  let n := Int.ofNat (nameNumber v.name)
  if v.over then n else -n

def jsonList [ToString α] (xs : List α) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

def export (m : Int) (label : String) (d : Named.Diagram) : IO Unit := do
  let ws := "[" ++ String.intercalate "," (d.components.map (jsonList ∘ List.map signedVisit)) ++ "]"
  let p := jsonList ((d.components.flatten.filter Visit.positive).map (nameNumber ∘ Visit.name)).eraseDups
  IO.println ("UNIFORM " ++ toString m ++ " " ++ label ++ " [" ++ ws ++ "," ++ p ++ "," ++ jsonList d.framings ++ "]")

def snapshot (m : Int) : IO Unit := do
  let g := blockFor (decide ((-m)<0))
  let ks := List.range m.natAbs
  export m "A" (A g ks)
  export m "B" (B g ks)
  export m "C" (C g ks)
  export m "CRev" (CRev g ks)
  export m "diskInput" (plug (diskContext g ks) 0 (fromFixed disk.source))
  export m "diskOutput" (plug (disk.after (diskContext g ks)) 0 (fromFixed (disk.orient Blowdown.projection)))
  export m "blown" (blown g ks)
  export m "Dold" (Dold g ks)
  export m "DlayersL" (Dlayers g ks [])
  export m "DlayersR" (Dlayers g [] ks)
  export m "Dprinted" (Dprinted g ks)

#eval ([-3,-2,-1,0,1,2,3] : List Int).forM snapshot

end KnotMoves.Figure2.Uniform
