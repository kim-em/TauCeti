/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.WeightDecomposition

import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights under a finite extension of the base field

Let $`F` be an endomorphism of a finite-dimensional vector space $`V` over a field $`K` of
characteristic zero, $`q \ge 0` a real number and $`r \ge 1`. Passing from a finite field
$`\mathbb{F}_q` to its extension of degree $`r` replaces the geometric Frobenius $`F` by $`F^r` and
$`q` by $`q^r`; at a closed point of degree $`r`, the local Frobenius $`F^r` is measured against
$`q^r`. This file shows that this substitution changes no weight.

The characteristic roots of $`F^r` are the $`r`-th powers of those of $`F`, with multiplicity, and
$`\alpha` is a Weil $`q`-number of weight $`n` exactly when $`\alpha^r` is a Weil $`q^r`-number of
weight $`n`. So $`F` is pure of weight $`n` relative to $`q` exactly when $`F^r` is pure of weight
$`n` relative to $`q^r`. Purity is reflected even when taking $`r`-th powers merges distinct
characteristic roots, as for the roots $`\pm \sqrt{q}` of $`X^2 - q`, whose squares agree. Likewise,
for a field embedding $`\iota` into $`\mathbb{C}`, the $`\iota`-weights of the characteristic roots
of $`F^r` relative to $`q^r` are those of $`F` relative to $`q`, with multiplicity. Finally the
weight decomposition itself does not change: the weight-$`n` part of $`F^r` relative to $`q^r` is
the weight-$`n` part of $`F` relative to $`q`.

## Main results

* {forward}`TauCeti.isPure_pow_iff`: $`F^r` is pure of weight $`n` relative to $`q^r` exactly when
  $`F` is pure of weight $`n` relative to $`q`.
* {forward}`TauCeti.map_iotaWeight_aroots_charpoly_pow`: the $`\iota`-weights of the characteristic
  roots of $`F^r` relative to $`q^r` are those of $`F` relative to $`q`, with multiplicity.
* {forward}`TauCeti.forall_isIotaPure_aroots_charpoly_pow_iff`: the characteristic roots of $`F^r`
  are all $`\iota`-pure of weight $`\beta` relative to $`q^r` exactly when those of $`F` are
  relative to $`q`.
* {forward}`TauCeti.weightPart_pow`: the weight-$`n` part of $`F^r` relative to $`q^r` is the
  weight-$`n` part of $`F` relative to $`q`.

## References

* P. Deligne, _La conjecture de Weil. I_, Publ. Math. IHÉS 43 (1974), §1, (1.5.1).
* P. Deligne, _La conjecture de Weil. II_, Publ. Math. IHÉS 52 (1980), §1.1, (1.1.13).
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : End K V} {r : ℕ}

section Pure

variable [Algebra ℚ K] {q : ℝ} {n : ℤ}

/-- For $`r \ne 0` and $`q \ge 0`, the endomorphism $`F^r` is pure of weight {lean}`n` relative to
$`q^r` exactly when {lean}`F` is pure of weight {lean}`n` relative to {lean}`q`: replacing a finite
base field by a finite extension does not change the weight. This holds even when distinct
characteristic roots of {lean}`F` have the same {lean}`r`-th power. -/
theorem isPure_pow_iff (hr : r ≠ 0) (hq : 0 ≤ q) : IsPure (q ^ r) n (F ^ r) ↔ IsPure q n F := by
  simp only [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    LinearMap.aroots_charpoly_pow F (IsAlgClosed.splits _),
    Multiset.forall_mem_map_iff, isWeilNumber_pow_iff hr hq]

/-- For $`r \ne 0` and $`q \ge 0`, the weight-{lean}`n` part of $`F^r` relative to $`q^r` is the
weight-{lean}`n` part of {lean}`F` relative to {lean}`q`. -/
theorem weightPart_pow (hr : r ≠ 0) (hq : 0 ≤ q) :
    weightPart (q ^ r) n (F ^ r) = weightPart q n F := by
  refine le_antisymm ?_ ?_
  · -- The weight-`n` part of `F ^ r` is `F`-stable, and `F` restricted to it is pure of weight `n`
    -- relative to `q` because its `r`-th power is pure of weight `n` relative to `q ^ r`.
    have hc : (F ^ r) ∘ₗ F = F ∘ₗ (F ^ r) := by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, pow_mul_comm']
    have hU := Submodule.map_le_iff_le_comap.1 (map_weightPart_le (q := q ^ r) (n := n) F hc)
    refine le_weightPart_of_isPure hU ((isPure_pow_iff hr hq).1 ?_)
    rw [Module.End.pow_restrict]
    exact isPure_restrict_weightPart
  · -- `F` restricted to its weight-`n` part is pure of weight `n`, so its `r`-th power, the
    -- restriction of `F ^ r`, is pure of weight `n` relative to `q ^ r`.
    have h := (isPure_pow_iff hr hq).2 (isPure_restrict_weightPart (q := q) (n := n) (F := F))
    rw [Module.End.pow_restrict] at h
    exact le_weightPart_of_isPure _ h

end Pure

section IotaWeight

variable {Ω : Type*} [Field Ω] [Algebra K Ω] (ι : Ω →+* ℂ)

/-- If the characteristic polynomial of {lean}`F` splits over {lean}`Ω`, then for every field
embedding $`\iota : \Omega \to \mathbb{C}` and $`r \ne 0`, the {lean}`ι`-weights relative to $`q^r`
of the characteristic roots of $`F^r` in {lean}`Ω` are the {lean}`ι`-weights relative to {lean}`q`
of those of {lean}`F`, with multiplicity. -/
theorem map_iotaWeight_aroots_charpoly_pow (hF : (F.charpoly.map (algebraMap K Ω)).Splits)
    (hr : r ≠ 0) (q : ℝ) :
    ((F ^ r).charpoly.aroots Ω).map (iotaWeight ι (q ^ r)) =
      (F.charpoly.aroots Ω).map (iotaWeight ι q) := by
  rw [LinearMap.aroots_charpoly_pow F hF, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ iotaWeight_pow_pow α hr

variable {ι}

/-- If the characteristic polynomial of {lean}`F` splits over {lean}`Ω` and $`r \ne 0`, every
characteristic root of $`F^r` in {lean}`Ω` is {lean}`ι`-pure of weight {lean}`β` relative to $`q^r`
exactly when every characteristic root of {lean}`F` in {lean}`Ω` is {lean}`ι`-pure of weight
{lean}`β` relative to {lean}`q`. -/
theorem forall_isIotaPure_aroots_charpoly_pow_iff (hF : (F.charpoly.map (algebraMap K Ω)).Splits)
    (hr : r ≠ 0) {q β : ℝ} :
    (∀ μ ∈ (F ^ r).charpoly.aroots Ω, IsIotaPure ι (q ^ r) β μ) ↔
      ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure ι q β μ := by
  simp only [LinearMap.aroots_charpoly_pow F hF, Multiset.forall_mem_map_iff,
    isIotaPure_pow_pow_iff hr]

end IotaWeight

end TauCeti
