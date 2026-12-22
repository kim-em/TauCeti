/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Presentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar towers on the quotient of a presentation

The module {name}`Module.Relations.Quotient` of $`relations` presented by $`relations`, a term of
{name}`Module.Relations` over $`A`, is the quotient of the free module of finitely supported
functions from the generators {name}`Module.Relations.G` of $`relations` to $`A` by the span of the
relations. Mathlib equips it with its $`A`-module structure only. When $`A` is itself an algebra
over a semiring $`S` — a group ring $`R[G]` over $`R`, say — the free module is an $`S`-module
compatibly with its $`A`-module structure, and so is the quotient. This file records that
$`S`-module structure and the scalar tower, which is what lets a presented $`A`-module be tensored
over $`S`, as in the base change of a module over an integral group ring $`\mathbb{Z}_p[G]` to
$`\mathbb{Q}_p`.

## Main results

* {forward}`Module.Relations.Quotient.module'`: the $`S`-module structure on
  {name}`Module.Relations.Quotient` of $`relations` for a semiring $`S` acting on $`A` compatibly
  with multiplication.
* {forward}`Module.Relations.Quotient.isScalarTower`: $`S`, $`A` and
  {name}`Module.Relations.Quotient` of $`relations` form a scalar tower.
-/

public section

namespace Module.Relations

variable {A : Type*} [Ring A] (relations : Relations A) (S : Type*) [Semiring S] [Module S A]
  [IsScalarTower S A A]

/-- The quotient of a presentation of an {lean}`A`-module is a module over any semiring {lean}`S`
acting on {lean}`A` compatibly with multiplication, by the {lean}`S`-module structure of the
quotient of the free {lean}`A`-module {lean}`relations.G →₀ A`. -/
noncomputable instance Quotient.module' : Module S relations.Quotient :=
  inferInstanceAs (Module S (_ ⧸ _))

/-- The {lean}`S`- and {lean}`A`-module structures on the quotient of a presentation form a scalar
tower. -/
instance Quotient.isScalarTower : IsScalarTower S A relations.Quotient :=
  inferInstanceAs (IsScalarTower S A (_ ⧸ _))

end Module.Relations
