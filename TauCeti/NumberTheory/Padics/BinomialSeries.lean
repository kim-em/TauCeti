/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic binomial series depends continuously on its exponent

For a $`p`-adic integer $`u`, the binomial series $`(1 + X)^u = \sum_k \binom{u}{k} X^k` is a power
series over any semiring $`A` with a scalar action of $`\mathbb{Z}_p`. Its coefficients
$`u \mapsto \binom{u}{k} \cdot 1` are continuous functions of $`u`
({name}`PadicInt.continuous_choose`) as soon as the scalar action is continuous, so for the product
topology on {forward_lean (ns := PowerSeries)}`A⟦X⟧` the series itself depends continuously on $`u`.
This is the continuity that lets an identity between $`(1 + X)^u` and a $`p`-adic power, valid for
natural exponents, be extended to all $`p`-adic exponents by density of $`\mathbb{N}` in
$`\mathbb{Z}_p`.

## Main results

* {forward}`PadicInt.continuous_binomialSeries`: $`u \mapsto \operatorname{binomialSeries}(A, u)` is
  continuous for the product topology on {forward_lean (ns := PowerSeries)}`A⟦X⟧`.
* {forward}`Continuous.powerSeries_subst_binomialSeries_sub_one`: binomial substitution depends
  continuously on both the exponent and the outer series, in any topological p-adic algebra
  with continuous scalar action. This permits dilation identities to extend from natural to
  p-adic parameters.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- *The binomial series $`(1 + X)^u` is a continuous function of the exponent
$`u \in \mathbb{Z}_p`*, for the product topology on {lean}`A⟦X⟧`: each coefficient
$`u \mapsto \binom{u}{k} \cdot 1` is continuous. -/
theorem continuous_binomialSeries {A : Type*} [Semiring A] [SMul ℤ_[p] A] [TopologicalSpace A]
    [ContinuousSMul ℤ_[p] A] :
    Continuous fun u : ℤ_[p] ↦ binomialSeries A u := by
  refine continuous_iff_continuousAt.mpr fun u ↦
    (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun n ↦ ?_
  simp only [binomialSeries_coeff]
  exact ((continuous_choose n).smul continuous_const).continuousAt

end PadicInt

/-- Binomial substitution $`F s \mapsto (F s)((1 + X)^{a s} - 1)` depends continuously on both the
exponent $`a(s)` and an independently varying outer series $`F(s)`, for the coefficientwise
topologies. -/
theorem Continuous.powerSeries_subst_binomialSeries_sub_one {p : ℕ} [Fact p.Prime]
    {R S A : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [Algebra R S] [ContinuousSMul R S] [Algebra ℤ_[p] S]
    [ContinuousSMul ℤ_[p] S] [TopologicalSpace A]
    {F : A → R⟦X⟧} {a : A → ℤ_[p]} (hF : Continuous F) (ha : Continuous a) :
    Continuous fun s ↦ (F s).subst (binomialSeries S (a s) - 1) :=
  hF.powerSeries_subst
    (((PadicInt.continuous_binomialSeries (A := S)).comp' ha).sub continuous_const) fun s ↦ by simp
