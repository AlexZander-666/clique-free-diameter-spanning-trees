import Lean
import Joined
open Lean
set_option maxHeartbeats 12000000 in
run_elab do
  let env ← getEnv
  let names ← IO.FS.lines "selected.txt"
  let mut chosen : NameSet := {}
  for s in names do
    chosen := chosen.insert s.toName
  let mods ← IO.FS.lines "order.txt"
  let dest ← IO.FS.Handle.mk "inventory.jsonl" .write
  for mi in env.header.modules, md in env.header.moduleData do
    let m := mi.module.toString
    if mods.contains m then
      dest.putStrLn (Json.mkObj [("module", toJson m), ("constants", toJson md.constants.size)]).compress
      for ci in md.constants do
        if chosen.contains ci.name then
          let ax ← collectAxioms ci.name
          dest.putStrLn (Json.mkObj [("module", toJson m), ("name", toJson ci.name.toString),
            ("expr", toJson (toString ci.type)), ("axioms", toJson (ax.map fun a => a.toString))]).compress
  dest.flush
