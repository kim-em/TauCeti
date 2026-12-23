/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Small
import scripts.DocRoles

set_option doc.verso true

/-!
# Small sites of a scheme

Complements to Mathlib's {module}`Mathlib.AlgebraicGeometry.Sites.Small`, about the small site
$`\operatorname{smallGrothendieckTopology}(S, P)` of a scheme $`S` defined by a morphism property
$`P`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.bot_mem_smallGrothendieckTopology`: on a small site of $`S`,
  such as the small étale site, an object with empty underlying space is covered by the empty sieve.
* {forward}`AlgebraicGeometry.Scheme.smallGrothendieckTopology_eq_top_of_isEmpty`: on the empty
  scheme every sieve of a small site covers, as Mathlib's
  {name (scope := "Mathlib.AlgebraicGeometry.Sites.Proetale")}`AlgebraicGeometry.Scheme.ProEt.topology_eq_top_of_isEmpty`
  says for the small pro-étale site.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- On the small site of {lean}`S` defined by morphism properties {lean}`P` and {lean}`Q`, for
example the small étale site, an object with empty underlying space is covered by the empty sieve.
-/
theorem bot_mem_smallGrothendieckTopology {P Q : MorphismProperty Scheme.{u}} (U : Q.Over ⊤ S)
    [IsEmpty U.left] : ⊥ ∈ S.smallGrothendieckTopology P U := by
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [GrothendieckTopology.mem_over_iff, Sieve.functorPushforward_bot, map_bot]
  exact bot_mem_grothendieckTopology (P := P) U.left

variable (S) in
/-- On the small site of the empty scheme {lean}`S` defined by morphism properties {lean}`P` and
{lean}`Q`, every sieve covers. -/
theorem smallGrothendieckTopology_eq_top_of_isEmpty {P Q : MorphismProperty Scheme.{u}}
    [IsEmpty S] : S.smallGrothendieckTopology P (Q := Q) = ⊤ := by
  rw [GrothendieckTopology.eq_top_iff]
  intro U
  have : IsEmpty U.left := Function.isEmpty (β := S) U.hom
  exact bot_mem_smallGrothendieckTopology U

end AlgebraicGeometry.Scheme
