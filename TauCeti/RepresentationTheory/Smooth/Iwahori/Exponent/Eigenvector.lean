/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.RepresentationTheory.Smooth.Exponent.Eigenvector
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

set_option doc.verso true

/-!
# Joint $`U`-operator eigenvectors from pro-$`p` Iwahori exponents

Specializes {name}`Representation.IsExponent.exists_uOperator_eigenvector_of_subrepresentation` to
$`\operatorname{GL}_m(K)` at pro-$`p` Iwahori level $`I_1` and the dominant diagonal submonoid
$`T^+`, where the $`U_t`-operators commute automatically via
{name}`Representation.iwahoriUOperatorHom`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  cf8d57980d503952316f62ee86a46790e7d60e8c, Apache 2.0, Copyright 2026 Anthropic, PBC),
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  (the source's lemma New.exists\_sorted\_isIwahoriEigen\_of\_diagGL\_smul).
-/

public section

namespace Representation

open Matrix

section Iwahori

variable {R K Γ₀ V W : Type*} [Field R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m : Type*} [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W}

/-- At pro-$`p` Iwahori level $`I_1` on $`\operatorname{GL}_m(K)`, any exponent {lean}`ℓ` for
$`(I_1, T^+, \xi)` nonvanishing on a subrepresentation {lean}`W₀` with finite-dimensional
$`I_1`-invariants produces a nonzero $`I_1`-invariant $`y \in W_0` with $`U_t y = \xi t \cdot y` for
all dominant diagonal $`t \in T^+`. -/
theorem IsExponent.exists_uOperator_eigenvector_of_subrepresentation_iwahoriOne
    (hℓ : IsExponent ρ _ hI _ ξ ℓ) (W₀ : Subrepresentation ρ)
    [Module.Finite R (W₀.toSubmodule.submoduleOf (invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)))]
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ∧
      ∀ t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m,
        ρ.uOperator _ hI t y = ξ t • y :=
  hℓ.exists_uOperator_eigenvector_of_subrepresentation W₀
    (fun s t _ _ hv ↦ ρ.uOperator_comm_iwahori hI s t hv) hxW hx_ne

end Iwahori

end Representation
