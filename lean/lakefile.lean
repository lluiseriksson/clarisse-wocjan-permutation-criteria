import Lake
open Lake DSL

package «clarisse_wocjan» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «ClarisseWocjan» where
  roots := #[`ClarisseWocjan]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
