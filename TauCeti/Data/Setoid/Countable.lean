/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Set.Countable
import scripts.DocRoles

set_option doc.verso true

/-!
# Countably many classes met by a set

For a setoid $`s` on $`\alpha` and a set $`K \subseteq \alpha`, there are two ways to count the
classes of $`s` that $`K` meets: the quotient of $`K` by the restriction {name}`Setoid.comap` of
$`s` along the coercion $`K \to \alpha`, or the image of $`K` in the quotient by $`s`. Mathlib's
{name}`Setoid.comapQuotientEquiv` puts the two in bijection, so one is countable exactly when the
other is.

The quotient form is the one that comparison maps between quotients produce. The image form is
monotone in $`K` and is the natural one for "$`K` meets countably many classes".

## Main results

* {forward}`Setoid.countable_quotient_comap_val_iff`: the restriction of $`s` to $`K` has countably
  many classes exactly when $`K` meets countably many classes of $`s`.
-/

public section

namespace Setoid

/-- The restriction of a setoid {lean}`s` to a set {lean}`K` has countably many classes exactly when
{lean}`K` meets countably many classes of {lean}`s`. -/
theorem countable_quotient_comap_val_iff {α : Type*} {s : Setoid α} {K : Set α} :
    Countable (Quotient (s.comap ((↑) : K → α))) ↔ (Quotient.mk s '' K).Countable := by
  rw [(comapQuotientEquiv _ _).countable_iff, Set.countable_coe_iff, Set.range_comp,
    Subtype.range_coe]

end Setoid
