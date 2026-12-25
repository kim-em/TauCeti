/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Operator.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.PartialCosets.Duality
import TauCeti.NumberTheory.HeckeRing.GLn.InverseTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse-transpose duality for partial minuscule Hecke operators of $`\operatorname{GL}_n`

For a discrete valuation ring $`R` with uniformizer $`\varpi` mapping to $`\pi \in K^x` and
$`K_0 = \operatorname{integralGL}(R, K, \operatorname{Fin}(n))`, the partial minuscule Hecke
operator $`T_{r, j}`, that is {name}`HeckeRing.GLn.partialMinusculeOperator` applied to
$`R, \rho, \pi, r, j`, sums over the minuscule cosets $`g K_0`
whose lattice $`g R^n` contains the first $`r` standard basis vectors; varying $`r` gives the
partial sums used in the staged Satake formula.

Combining the set-level duality
{name}`HeckeRing.GLn.diagGL_mul_inverseTranspose_mem_partialMinusculeCosets_iff` with the general
indicator duality {name}`Representation.heckeOperator_comp_inverseTranspose_indicator`, this file
proves that for $`r + i + j = n`, $`\theta(g) = (g^{-1})^T`, and any $`K_0`-invariant vector $`v`,
$`T_{r, j}(\rho \circ \theta)(v) = \rho(\operatorname{diag}(1, \ldots, 1, \pi^{-1}, \ldots, \pi^{-1}))(T_{r, i}(\rho)(v))`,
where $`\operatorname{diag}(1, \ldots, 1, \pi^{-1}, \ldots, \pi^{-1})` has $`r` entries equal to
$`1` followed by $`n - r` entries equal to $`\pi^{-1}`.

## Main results

* {forward}`HeckeRing.GLn.partialMinusculeOperator_comp_inverseTranspose`: when $`R` is a discrete
  valuation ring and $`\pi` is the image of its uniformizer $`\varpi`, for $`r + i + j = n` and any
  $`K_0`-invariant vector $`v`,
  $`T_{r, j}(\rho \circ \theta)(v) = \rho(\operatorname{diag}(1, \ldots, 1, \pi^{-1}, \ldots, \pi^{-1}))(T_{r, i}(\rho)(v))`,
  where the diagonal has $`r` entries equal to $`1` followed by $`n - r` entries equal to
  $`\pi^{-1}`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), Chapter 3.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/LocalGL/Iwahori/HeckeDegrees.lean][HeckeDegrees] (the source's lemma on partial
Hecke duality), generalized from $`\mathbb{C}`-representations of
$`\operatorname{GL}_N(\operatorname{LocField}(w))` to representations over any commutative semiring
$`A` and any discrete valuation ring $`R` mapping to a field $`K`, without finiteness hypotheses on
the residue field.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeDegrees]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean
-/

public section

open Matrix TauCeti

namespace HeckeRing.GLn

variable {R K A W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ϖ : R} {π : Kˣ} {n : ℕ}

/-- *Inverse-transpose duality of partial minuscule Hecke operators.* Let {lean}`R` be a discrete
valuation ring and let $`\pi \in K^x` be the image of its uniformizer {lean}`ϖ`, with
$`r + i + j = n`. On any $`\operatorname{GL}_n(R)`-invariant vector {lean}`v` of a representation
{lean}`ρ` of $`\operatorname{GL}_n(K)`, the operator $`T_{r, j}` for $`g \mapsto \rho((g^{-1})^T)`
equals $`\rho(\operatorname{diag}(1, \ldots, 1, \pi^{-1}, \ldots, \pi^{-1}))` applied to
$`T_{r, i} v`, where the diagonal has {lean}`r` entries equal to $`1` followed by $`n - r` entries
equal to $`\pi^{-1}`. -/
theorem partialMinusculeOperator_comp_inverseTranspose (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (ρ : Representation A (GL (Fin n) K) W) {r i j : ℕ}
    (hrij : r + i + j = n) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    partialMinusculeOperator R (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom) π r j v =
      ρ (GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹)
        (partialMinusculeOperator R ρ π r i v) := by
  let c : GL (Fin n) K :=
    GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π⁻¹
  have hc_inv : c⁻¹ =
      GeneralLinearGroup.diagonal fun a : Fin n ↦ if (a : ℕ) < r then 1 else π := by
    dsimp only [c]
    rw [← map_inv]
    congr 1
    ext a
    by_cases ha : (a : ℕ) < r <;> simp [ha]
  rw [partialMinusculeOperator_def, partialMinusculeOperator_def]
  exact ρ.heckeOperator_comp_inverseTranspose_indicator
    (fun _ _ hk ↦ mul_mem_partialMinusculeCosets_iff_right hk) c
    (fun g ↦ by
      rw [hc_inv]
      exact diagGL_mul_inverseTranspose_mem_partialMinusculeCosets_iff hϖ hπ hrij g) hv

end HeckeRing.GLn
