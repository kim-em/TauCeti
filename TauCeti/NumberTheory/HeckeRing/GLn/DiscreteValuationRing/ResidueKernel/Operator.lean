/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The minuscule Hecke operators of $`\operatorname{GL}_n` as sums over subspaces of the residue
space

Let $`R` be a discrete valuation ring with fraction field $`K`, uniformizer $`\varpi` with image
$`\pi` in $`K`, residue field $`k` and $`K_0 = \operatorname{GL}_n(R)`. For $`0 \le j \le n` let
$`\eta_j = \operatorname{diag}(\pi^{(j)}, 1^{(n - j)})` ({name}`HeckeRing.GLn.minusculeDiag` applied
to π, $`n` and $`j`). For each subspace $`U \subseteq k^n` of dimension $`j` let
$`\gamma_U \in \operatorname{GL}_n(K)` be the image of an integral matrix $`A`, whose reduction has
kernel $`U`, with $`A B = \varpi 1` for an integral $`B`; such a $`\gamma_U` exists
({name}`HeckeRing.GLn.exists_mul_eq_smul_one_and_residueKer_eq`) and lies in $`K_0 \eta_j K_0`. The
cosets $`K_0 \gamma_U` are the single cosets of $`K_0 \eta_j K_0`
({name}`HeckeRing.GLn.mul_inv_mem_integralGL_iff_residueKer_eq`), so, since transposition preserves
$`K_0 \eta_j K_0` and swaps left and right cosets
({name}`HeckeRing.GLn.transpose_mem_doubleCoset_minusculeDiag_iff`,
{name}`HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`), the cosets $`\gamma_U^T K_0`
are the left cosets making up $`K_0 \eta_j K_0`, each once
({name}`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps`). Hence, on the $`K_0`-invariant
vectors $`v` of a representation $`\rho` of $`\operatorname{GL}_n(K)`, the double coset operator
$`[K_0 \eta_j K_0]` ({name}`Representation.doubleCosetOperator`) is
$`v \mapsto \sum_U \rho(\gamma_U^T) v`.

## Main results

* {forward}`HeckeRing.GLn.doubleCosetOperator_minusculeDiag_apply_eq_sum`:
  $`[K_0 \eta_j K_0] v = \sum_U \rho(\gamma_U^T) v` on $`K_0`-invariant vectors.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2, Proposition 3.16.

The sum over subspaces is adapted from the source's lemma
[New.heckeGL\_eq\_sum][HeckeGL-500] in [src/Lib/Weil/Unramified/HeckeGL.lean][HeckeGL] and its use
in the source's lemma [New.Variety.asAlgebraHom\_heckeSum][Model-518] in
[src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of the Lean
community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[HeckeGL]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Unramified/HeckeGL.lean
[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[HeckeGL-500]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Unramified/HeckeGL.lean#L500
[Model-518]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean#L518
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix Module IsLocalRing DoubleCoset TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ} {n : ℕ}

/-- *$`[K_0 \eta_j K_0]` as a sum over subspaces.* Let $`j \le n` and let {lean}`s` be the finite
set of {lean}`j`-dimensional subspaces $`U` of $`k^n`, and for $`U \in s` let
$`\gamma_U \in \operatorname{GL}_n(K)` be the image of an integral matrix $`A` with
$`A B = \varpi 1` for an integral $`B` and with $`\ker \bar{A} = U`. On a $`K_0`-invariant vector
{lean}`v` of a representation {lean}`ρ` of $`\operatorname{GL}_n(K)` over a coefficient semiring
{lean}`S`, the double coset operator of $`K_0 \eta_j K_0` is
$`v \mapsto \sum_{U \in s} \rho(\gamma_U^T) v`. -/
theorem doubleCosetOperator_minusculeDiag_apply_eq_sum {S V : Type*} [CommSemiring S]
    [AddCommMonoid V] [Module S V] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ}
    (hj : j ≤ n) (s : Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (ρ : Representation S (GL (Fin n) K) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ∑ U ∈ s, ρ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop v := by
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    ((isCosetSystem_minusculeDiag_transpose_reps hϖ hπ hj γ fun U hU ↦
      hγ U ((hs U).2 hU)).comp_equiv (Equiv.subtypeEquivRight hs)) hv, finsum_eq_sum_of_fintype]
  exact Finset.sum_coe_sort s fun U ↦ ρ (GeneralLinearGroup.transposeMulEquiv (Fin n) (γ U)).unop v

end HeckeRing.GLn
