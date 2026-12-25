/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.WithLp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Graded tensor decomposition of Clifford algebras on {name}`WithLp` products

When a quadratic form $`Q` on {forward_lean}`WithLp p (M₁ × M₂)` decomposes as
$`Q(x) = Q_1(x_1) + Q_2(x_2)`, extending scalars to an $`R`-algebra $`A` identifies
{name}`CliffordAlgebra` of {name}`QuadraticForm.baseChange` (of $`Q`, to $`A`) with the graded
tensor product
$`\operatorname{evenOdd}(\operatorname{baseChange}_A(Q_1)) \mathbin{\hat\otimes_A} \operatorname{evenOdd}(\operatorname{baseChange}_A(Q_2))`
via {name}`QuadraticMap.IsometryEquiv.baseChangeProd` of
{name}`QuadraticMap.IsometryEquiv.withLpProd` and Mathlib's {name}`CliffordAlgebra.prodEquiv`
({forward}`CliffordAlgebra.baseChangeWithLpProdEquiv`).

## Main definitions and results

* {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv`: graded-algebra equivalence between
  {name}`CliffordAlgebra` of {name}`QuadraticForm.baseChange` (of $`Q`, to $`A`) and
  $`\operatorname{evenOdd}(\operatorname{baseChange}_A(Q_1)) \mathbin{\hat\otimes_A} \operatorname{evenOdd}(\operatorname{baseChange}_A(Q_2))`.
* {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv_apply` and
  {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv_symm_apply`: factorization of
  {forward (full := CliffordAlgebra.baseChangeWithLpProdEquiv)}`baseChangeWithLpProdEquiv` and its
  inverse through {name}`CliffordAlgebra.equivOfIsometry`, {name}`CliffordAlgebra.ofProd`, and
  {name}`CliffordAlgebra.toProd`.
* {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv_ι_tmul_toLp`: action on
  $`\iota(a \otimes \operatorname{toLp}_p(v, w))`.
* {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv_symm_ι_tmul_one` and
  {forward}`CliffordAlgebra.baseChangeWithLpProdEquiv_symm_one_tmul_ι`: inverse images of
  single-factor generators.
-/

public section

noncomputable section

open scoped ENNReal TensorProduct

namespace CliffordAlgebra

variable {p : ℝ≥0∞} {R : Type*} (A : Type*) [CommRing R] [Invertible (2 : R)]
  [CommRing A] [Algebra R A] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
  {Q : QuadraticForm R (WithLp p (M₁ × M₂))}
  (hQ : ∀ x, Q x = Q₁ (WithLp.ofLp x).1 + Q₂ (WithLp.ofLp x).2)

include hQ in
/-- After extending scalars to {lean}`A`, the Clifford algebra of an orthogonal-sum quadratic form
on {lean}`WithLp p (M₁ × M₂)` is isomorphic to the graded tensor product
{lean}`evenOdd (Q₁.baseChange A) ᵍ⊗[A] evenOdd (Q₂.baseChange A)`. -/
def baseChangeWithLpProdEquiv :
    CliffordAlgebra (Q.baseChange A) ≃ₐ[A]
      evenOdd (Q₁.baseChange A) ᵍ⊗[A] evenOdd (Q₂.baseChange A) :=
  (equivOfIsometry ((QuadraticMap.IsometryEquiv.withLpProd hQ).baseChangeProd A)).trans
    (prodEquiv (Q₁.baseChange A) (Q₂.baseChange A))

/-- {name}`baseChangeWithLpProdEquiv` factors as {name}`equivOfIsometry` followed by Mathlib's
{name}`CliffordAlgebra.ofProd`. -/
theorem baseChangeWithLpProdEquiv_apply (x : CliffordAlgebra (Q.baseChange A)) :
    baseChangeWithLpProdEquiv A hQ x =
      ofProd (Q₁.baseChange A) (Q₂.baseChange A)
        (equivOfIsometry ((QuadraticMap.IsometryEquiv.withLpProd hQ).baseChangeProd A) x) := by
  rw [baseChangeWithLpProdEquiv, AlgEquiv.trans_apply, prodEquiv_apply]

/-- On a pure tensor {lean}`a ⊗ₜ[R] (v, w)`, {name}`baseChangeWithLpProdEquiv` sends
$`\iota(a \otimes (v, w))` to
$`\iota(a \otimes v) \mathbin{\hat\otimes} 1 + 1 \mathbin{\hat\otimes} \iota(a \otimes w)`. -/
@[simp]
theorem baseChangeWithLpProdEquiv_ι_tmul_toLp (a : A) (v : M₁) (w : M₂) :
    baseChangeWithLpProdEquiv A hQ (ι (Q.baseChange A) (a ⊗ₜ WithLp.toLp p (v, w))) =
      ι (Q₁.baseChange A) (a ⊗ₜ v) ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ ι (Q₂.baseChange A) (a ⊗ₜ w) := by
  simp [baseChangeWithLpProdEquiv, equivOfIsometry_apply,
    QuadraticMap.IsometryEquiv.baseChangeProd_tmul]

/-- The inverse of {name}`baseChangeWithLpProdEquiv` factors as {name}`toProd` followed by the
inverse of {lean}`equivOfIsometry ((QuadraticMap.IsometryEquiv.withLpProd hQ).baseChangeProd A)`. -/
theorem baseChangeWithLpProdEquiv_symm_apply
    (x : evenOdd (Q₁.baseChange A) ᵍ⊗[A] evenOdd (Q₂.baseChange A)) :
    (baseChangeWithLpProdEquiv A hQ).symm x =
      (equivOfIsometry ((QuadraticMap.IsometryEquiv.withLpProd hQ).baseChangeProd A)).symm
        (toProd (Q₁.baseChange A) (Q₂.baseChange A) x) := by
  rw [baseChangeWithLpProdEquiv, AlgEquiv.symm_trans_apply, prodEquiv_symm_apply]

/-- The inverse of {name}`baseChangeWithLpProdEquiv` sends
$`\iota(a \otimes v) \mathbin{\hat\otimes} 1` to the left-summand vector. -/
@[simp]
theorem baseChangeWithLpProdEquiv_symm_ι_tmul_one (a : A) (v : M₁) :
    (baseChangeWithLpProdEquiv A hQ).symm (ι (Q₁.baseChange A) (a ⊗ₜ v) ᵍ⊗ₜ 1) =
      ι (Q.baseChange A) (a ⊗ₜ WithLp.toLp p (v, 0)) :=
  (baseChangeWithLpProdEquiv A hQ).injective (by simp)

/-- The inverse of {name}`baseChangeWithLpProdEquiv` sends
$`1 \mathbin{\hat\otimes} \iota(a \otimes w)` to the right-summand vector. -/
@[simp]
theorem baseChangeWithLpProdEquiv_symm_one_tmul_ι (a : A) (w : M₂) :
    (baseChangeWithLpProdEquiv A hQ).symm (1 ᵍ⊗ₜ ι (Q₂.baseChange A) (a ⊗ₜ w)) =
      ι (Q.baseChange A) (a ⊗ₜ WithLp.toLp p (0, w)) :=
  (baseChangeWithLpProdEquiv A hQ).injective (by simp)

end CliffordAlgebra
