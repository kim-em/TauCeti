/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Small.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smallness of embedding types

The type of embeddings $`\alpha \hookrightarrow \beta` injects into $`\alpha \to \beta`, or directly
into functions via {name}`DFunLike.coe`, so it is $`w`-small whenever both $`\alpha` and $`\beta`
are $`w`-small.

## Main results

* {forward}`TauCeti.small_embedding`: the instance
  $`\operatorname{Small}_{w}(\alpha \hookrightarrow \beta)` for $`w`-small types $`\alpha` and
  $`\beta`.
-/

public section

universe w u v

namespace TauCeti

/-- If {lean}`α` and {lean}`β` are $`w`-small, so is the type of embeddings
$`\alpha \hookrightarrow \beta`. -/
instance small_embedding {α : Type u} {β : Type v} [Small.{w} α] [Small.{w} β] :
    Small.{w} (α ↪ β) :=
  small_of_injective DFunLike.coe_injective

end TauCeti
