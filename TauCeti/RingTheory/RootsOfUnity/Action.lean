/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The roots of unity are preserved by an action by monoid endomorphisms

A monoid $`G` acting on $`M^x` by monoid endomorphisms preserves $`\zeta^n = 1`, so the subgroup
$`\operatorname{rootsOfUnity}(n, M)` is $`G`-stable and inherits the action. This file records that
stability and installs the inherited {name}`MulDistribMulAction`.

The intended instance is the absolute Galois group acting on $`\mu_n \subseteq (K^s)^x`, where the
action is in general nontrivial and is exactly what the Kummer isomorphism depends on; the statement
needs nothing about fields, so it is proved for an arbitrary action by monoid endomorphisms.

## Main results

* {forward}`TauCeti.smul_mem_rootsOfUnity`: $`\operatorname{rootsOfUnity}(n, M)` is stable under the
  action.
* {forward}`TauCeti.rootsOfUnity.mulDistribMulAction`: the inherited action on
  $`\operatorname{rootsOfUnity}(n, M)`.
-/

public section

namespace TauCeti

variable {G M : Type*} [Monoid G] [CommMonoid M] [MulDistribMulAction G Mˣ] (n : ℕ)

variable {n} in
/-- An action by monoid endomorphisms preserves the {lean}`n`-th roots of unity. -/
theorem smul_mem_rootsOfUnity (g : G) {ζ : Mˣ} (hζ : ζ ∈ rootsOfUnity n M) :
    g • ζ ∈ rootsOfUnity n M := by
  simp_all [mem_rootsOfUnity, ← smul_pow']

/-- The action of {lean}`G` on {lean}`rootsOfUnity n M` inherited from its action on $`M^x`. -/
instance rootsOfUnity.mulDistribMulAction : MulDistribMulAction G (rootsOfUnity n M) where
  smul g ζ := ⟨g • (ζ : Mˣ), smul_mem_rootsOfUnity g ζ.property⟩
  one_smul _ := Subtype.ext (one_smul G _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)
  smul_one _ := Subtype.ext (smul_one _)

@[simp, norm_cast]
theorem rootsOfUnity.coe_smul (g : G) (ζ : rootsOfUnity n M) :
    ((g • ζ : rootsOfUnity n M) : Mˣ) = g • (ζ : Mˣ) :=
  rfl

end TauCeti
