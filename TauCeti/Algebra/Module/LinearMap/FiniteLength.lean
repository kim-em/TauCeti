/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.RingTheory.Artinian.LinearMap
import TauCeti.RingTheory.Noetherian.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear maps into a module of finite length

Let $`A` be a semiring and $`R` a ring acting on an $`A`-module $`M` through $`A`-linear maps. If
$`P` is finitely generated over $`A` and $`M` has finite length over $`R`, the $`R`-module
$`\operatorname{Hom}_A(P, M)` has finite length ({forward}`TauCeti.isFiniteLength_linearMap`),
combining {name}`TauCeti.isNoetherian_linearMap_of_finite` and
{name}`TauCeti.isArtinian_linearMap_of_finite`.
-/

public section

namespace TauCeti

/-- *Linear maps into a module of finite length.* Let {lean}`A` be a semiring and {lean}`R` a ring
acting on an {lean}`A`-module {lean}`M` through {lean}`A`-linear maps. If {lean}`P` is finitely
generated over {lean}`A` and {lean}`M` has finite length over {lean}`R`, then the {lean}`R`-module
of {lean}`A`-linear maps $`P \to M` has finite length. -/
theorem isFiniteLength_linearMap {R A : Type*} [Ring R] [Semiring A] (P M : Type*)
    [AddCommMonoid P] [Module A P] [Module.Finite A P] [AddCommGroup M] [Module A M] [Module R M]
    [SMulCommClass A R M] (hM : IsFiniteLength R M) : IsFiniteLength R (P →ₗ[A] M) := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_linearMap_of_finite P⟩

end TauCeti
