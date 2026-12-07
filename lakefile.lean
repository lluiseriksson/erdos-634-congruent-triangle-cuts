import Lake
open Lake DSL

package erdos634_dissections where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib Erdos634Dissections where
  srcDir := "lean"
