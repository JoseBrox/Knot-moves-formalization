import Lean

/- Read actual compiled-module dependency lists, without elaborating imports.
The caller bounds the batch size to bound the number of mapped regions. -/
def main (files : List String) : IO Unit := do
  for file in files do
    let (data, _) ← Lean.readModuleData file
    IO.println (String.intercalate "\t" (file :: data.imports.toList.map (fun i => i.module.toString)))
