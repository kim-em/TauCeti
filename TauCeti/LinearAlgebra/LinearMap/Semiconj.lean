/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restrictions and induced quotient maps as semiconjugacies

Let $`f`, a $`\sigma`-semilinear map from $`M` to $`M`, be a semilinear endomorphism and $`p` a
submodule stable under $`f`. The inclusion $`p \to M` semiconjugates the restriction
{name}`LinearMap.restrict` of $`f` along $`hp` to $`f`
({forward}`LinearMap.semiconj_subtype_restrict`), and the quotient map $`M \to M / p` semiconjugates
$`f` to the induced map {name}`Submodule.mapQ` applied to $`p`, $`p`, $`f` and $`hp`
({forward}`Submodule.semiconj_mkQ_mapQ`). In the form of {name}`Function.Semiconj`, these facts pass
to iterates through {name}`Function.Semiconj.iterate_right` and transport fixed points, periodic
points and invariant subsets.
-/

public section

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {σ : R →+* R}

/-- The inclusion of an {lean}`f`-stable submodule intertwines the restriction of {lean}`f` with
{lean}`f`. -/
theorem semiconj_subtype_restrict {f : M →ₛₗ[σ] M} {p : Submodule R M}
    (hp : ∀ x ∈ p, f x ∈ p) : Function.Semiconj p.subtype (f.restrict hp) f :=
  fun x ↦ coe_restrict_apply hp x

end LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- The quotient map by an {lean}`f`-stable submodule intertwines {lean}`f` with the induced map. -/
theorem semiconj_mkQ_mapQ (p : Submodule R M) (f : M →ₛₗ[σ] M) (hp : p ≤ p.comap f) :
    Function.Semiconj p.mkQ f (p.mapQ p f hp) :=
  fun x ↦ (p.mapQ_apply p f x).symm

end Submodule
