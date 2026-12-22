/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace-form Casimir of $`\operatorname{gl}(n)` on characters

Let $`f : gl n K \to K` be a Lie algebra homomorphism over a commutative ring $`K`, and
$`\operatorname{liftCharacter}(K, \operatorname{Matrix}(n, n, K), f)` the infinitesimal character
extending it, through which $`U(\operatorname{gl}(n))` acts on any module where $`X` acts by the
scalar $`f(X)`. This file evaluates it on the trace-form Casimir
$`\Omega = \sum_i \sum_j E_{ij} E_{ji}`: the value is $`\sum_i \sum_j f(E_{ij}) \cdot f(E_{ji})`. In
particular $`\Omega` acts by $`0` on the trivial module ($`f = 0`), and by $`n` on the rank-one
module on which $`X` acts by $`\operatorname{tr} X` ($`f` the trace character
{name}`TauCeti.traceLieCharacter`). Informally, the latter is the differential of the determinant
representation; for $`gl_2` the value is $`2`.

## Main results

* {forward}`TauCeti.liftCharacter_glCasimir`: the value of an infinitesimal character extending $`f`
  on the Casimir.
* {forward}`TauCeti.liftCharacter_zero_glCasimir`,
  {forward}`TauCeti.liftCharacter_traceLieCharacter_glCasimir`: the Casimir acts by $`0` on the
  trivial module and by $`n` on the module where $`X` acts by $`\operatorname{tr} X`.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [CommRing K] (n : Type*) [Fintype n] [DecidableEq n]

/-- *The trace-form Casimir on a character.* The infinitesimal character extending a Lie algebra
homomorphism $`f : gl n \to K` takes the value $`\sum_i \sum_j f(E_{ij}) \cdot f(E_{ji})` on the
Casimir. -/
theorem liftCharacter_glCasimir (f : LieAlgebra.LieCharacter K (Matrix n n K)) :
    liftCharacter K (Matrix n n K) f ⟨glCasimir K n, glCasimir_mem_center K n⟩ =
      ∑ i, ∑ j, f (Matrix.single i j 1) * f (Matrix.single j i 1) := by
  simpa only [liftCharacter_apply] using lift_glCasimir f

/-- *The Casimir acts by $`0` on the trivial module.* -/
theorem liftCharacter_zero_glCasimir :
    liftCharacter K (Matrix n n K) 0 ⟨glCasimir K n, glCasimir_mem_center K n⟩ = 0 := by
  rw [liftCharacter_glCasimir]
  simp

/-- *The Casimir acts by {lean}`n` on the module where $`X` acts by $`\operatorname{tr} X`*: on the
infinitesimal character extending the trace,
$`\sum_i \sum_j \operatorname{tr}(E_{ij}) \operatorname{tr}(E_{ji}) = n`. For $`gl_2` this is the
value $`2`. -/
theorem liftCharacter_traceLieCharacter_glCasimir :
    liftCharacter K (Matrix n n K) (traceLieCharacter K n)
        ⟨glCasimir K n, glCasimir_mem_center K n⟩ = Fintype.card n := by
  have h (i j : n) : (Matrix.single i j (1 : K)).trace = if i = j then 1 else 0 := by
    split_ifs with hij
    · rw [hij, Matrix.trace_single_eq_same]
    · exact Matrix.trace_single_eq_of_ne _ _ _ hij
  rw [liftCharacter_glCasimir]
  simp [h]

end TauCeti
