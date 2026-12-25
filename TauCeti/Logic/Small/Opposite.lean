/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Opposites
public import Mathlib.Logic.Small.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smallness of the opposite type

The multiplicative opposite $`\alpha^{mop}` is in bijection with $`\alpha` through
{name}`MulOpposite.unop`, so it is $`w`-small whenever $`\alpha` is.

## Main results

* {forward}`TauCeti.small_mulOpposite`: the instance {forward_lean}`Small.{w} αᵐᵒᵖ` for a $`w`-small
  type $`\alpha`.
-/

public section

universe w u

namespace TauCeti

/-- If {lean}`α` is $`w`-small, so is its multiplicative opposite $`\alpha^{mop}`. -/
instance small_mulOpposite (α : Type u) [Small.{w} α] : Small.{w} αᵐᵒᵖ :=
  small_of_injective MulOpposite.unop_injective

end TauCeti
