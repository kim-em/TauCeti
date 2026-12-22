/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.WeightSpace
public import Mathlib.Algebra.Lie.Weights.Cartan
import scripts.DocRoles

set_option doc.verso true

/-!
# When a maximal abelian subspace of $`\mathfrak{p}` is a Cartan subalgebra

Let $`\theta` be a Cartan involution of a real Lie algebra $`L` over an ordered field, with fixed
subalgebra $`\mathfrak{k}` and $`-1`-eigenspace $`\mathfrak{p}`, and let $`\mathfrak{a}` be a
maximal abelian subspace of $`\mathfrak{p}` ({name}`LieEquiv.IsMaximalAbelianInP`), with centralizer
$`\mathfrak{g}_0 = \mathfrak{m} \oplus \mathfrak{a}`, where
$`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}`. This file proves that $`\mathfrak{a}` is a
Cartan subalgebra of $`L` (Mathlib's {name}`LieSubalgebra.IsCartanSubalgebra`) exactly when
$`\mathfrak{g}_0 = \mathfrak{a}`, exactly when $`\mathfrak{m} = 0`. The first equivalence holds for
every Lie subalgebra $`\mathfrak{a}` contained in $`\mathfrak{p}`.

The proof identifies $`\mathfrak{g}_0` with the zero root space of $`\mathfrak{a}` acting on $`L`:
the operators $`\operatorname{ad}(H)`, $`H \in \mathfrak{a}`, are self-adjoint for $`B_{\theta}`, so
generalized weight spaces are weight spaces
({name}`LieEquiv.IsCartanInvolution.toSubmodule_genWeightSpace_eq_restrictedRootSpace`), and a
nilpotent subalgebra is a Cartan subalgebra exactly when it is its own zero root space
({name}`LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan`). Then $`\mathfrak{g}_0 = \mathfrak{a}` is
equivalent to $`\mathfrak{m} = 0`
({name}`LieEquiv.IsMaximalAbelianInP.restrictedRootSpace_zero_eq_iff`), because
$`\mathfrak{g}_0 = \mathfrak{m} + \mathfrak{a}` and
$`\mathfrak{a} \cap \mathfrak{k} \subseteq \mathfrak{p} \cap \mathfrak{k} = 0`.

This is the characterization of split real forms, apart from the comparison of real and complex
ranks.

## Main results

* {forward}`LieEquiv.IsCartanInvolution.isCartanSubalgebra_iff_restrictedRootSpace_zero_eq`: a Lie
  subalgebra $`\mathfrak{a}` of $`\mathfrak{p}` is a Cartan subalgebra exactly when
  $`\mathfrak{g}_0 = \mathfrak{a}`.
* {forward}`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff`: $`\mathfrak{a}` is a Cartan
  subalgebra exactly when $`\mathfrak{m} = 0`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra LieModule Module

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

namespace LieEquiv.IsCartanInvolution

/-- *A Lie subalgebra {lean}`𝔥` of $`\mathfrak{p}` is a Cartan subalgebra exactly when it is its own
centralizer $`\mathfrak{g}_0`*, the zero restricted root space of {lean}`𝔥`. -/
theorem isCartanSubalgebra_iff_restrictedRootSpace_zero_eq (hθ : θ.IsCartanInvolution)
    {𝔥 : LieSubalgebra K L} (h𝔥 : 𝔥.toSubmodule ≤ θ.cartanP) :
    𝔥.IsCartanSubalgebra ↔ 𝔥.toSubmodule.restrictedRootSpace 0 = 𝔥.toSubmodule := by
  have : FiniteDimensional K L := hθ.finiteDimensional
  have : IsLieAbelian 𝔥 := isLieAbelian_of_le_cartanP (IsUnit.mk0 _ two_ne_zero) h𝔥
  have h0 := hθ.toSubmodule_genWeightSpace_eq_restrictedRootSpace h𝔥 0
  simp only [LinearMap.zero_apply, ← Pi.zero_def] at h0
  rw [← zeroRootSubalgebra_eq_iff_is_cartan, ← LieSubalgebra.toSubmodule_inj,
    coe_zeroRootSubalgebra, ← h0]

end LieEquiv.IsCartanInvolution

namespace LieEquiv.IsMaximalAbelianInP

/-- *A maximal abelian subspace $`\mathfrak{a}` of $`\mathfrak{p}` is a Cartan subalgebra exactly
when $`\mathfrak{m} = 0`*, where $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k}` is the
centralizer of $`\mathfrak{a}` in $`\mathfrak{k}`. -/
theorem isCartanSubalgebra_iff (hθ : θ.IsCartanInvolution) {𝔥 : LieSubalgebra K L}
    (h𝔥 : θ.IsMaximalAbelianInP 𝔥.toSubmodule) :
    𝔥.IsCartanSubalgebra ↔
      𝔥.toSubmodule.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  rw [hθ.isCartanSubalgebra_iff_restrictedRootSpace_zero_eq h𝔥.le_cartanP,
    restrictedRootSpace_zero_eq_iff (IsUnit.mk0 _ two_ne_zero) hθ.involutive h𝔥]

end LieEquiv.IsMaximalAbelianInP
