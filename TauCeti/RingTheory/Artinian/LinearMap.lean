/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Module.LinearMap.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear maps into Artinian modules

Let $`S` be a semiring and $`R` a ring acting on an $`S`-module $`E` through $`S`-linear maps. If
$`M` is finitely generated over $`S` and $`E` is Artinian over $`R`, then the $`R`-module
$`\operatorname{Hom}_S(M, E)` is Artinian ({forward}`TauCeti.isArtinian_linearMap_of_finite`), by
embedding it into a finite power of $`E`.
-/

public section

namespace TauCeti

/-- If {lean}`E` is Artinian over {lean}`R` and {lean}`S` acts on {lean}`E` commuting with
{lean}`R`, then $`\operatorname{Hom}_S(M, E)` is Artinian over {lean}`R` for every finitely
generated {lean}`S`-module {lean}`M`. -/
theorem isArtinian_linearMap_of_finite {R S E : Type*} [Ring R] [Semiring S]
    [AddCommGroup E] [Module R E] [Module S E] [SMulCommClass S R E] [IsArtinian R E]
    (M : Type*) [AddCommMonoid M] [Module S M] [Module.Finite S M] :
    IsArtinian R (M →ₗ[S] E) := by
  obtain ⟨n, f, hf⟩ := exists_injective_linearMap_pi_of_finite R S M E
  exact isArtinian_of_injective f hf

end TauCeti
