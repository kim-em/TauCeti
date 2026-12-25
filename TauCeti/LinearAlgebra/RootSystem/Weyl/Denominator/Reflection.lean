/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.WeylGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Reflections of the Weyl denominator

The Weyl denominator $`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})` is alternating under the dot
action of the Weyl group. This file establishes the simple-reflection case, the cancellation step
behind the Weyl denominator identity $`\Delta = N(0)`.

A simple reflection $`s_i` permutes all positive roots other than $`\alpha_i` and sends $`\alpha_i`
to $`-\alpha_i`. Consequently its linear action on the integral group algebra sends

$`\Delta` to $`-e^{\alpha_i} \Delta`.

The dot action includes the compensating translation by $`-\alpha_i`, so the coefficients of
$`\Delta` at $`x` and $`s_i \cdot x` are negatives of one another.

The consequences of that transformation law — in particular the vanishing of a coefficient at a
weight fixed by an odd Weyl-group element, so on a dot-action wall — are proved once for every
alternating element in {module -checked}`TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating`, and
reach $`\Delta` through
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating")}`TauCeti.isDotAlternating_weylDenominator`.

## Main results

* {forward}`TauCeti.mapDomain_reflection_weylDenominator`: a simple reflection sends $`\Delta` to
  $`-e^{\alpha_i} \Delta`.

## References

This is the simple-reflection cancellation step in the combinatorial proof of the Weyl denominator
identity.

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. VI, §24.
* J.-P. Serre, _Complex Semisimple Lie Algebras_, Ch. VII.
-/

public section

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)
  [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *A simple reflection sends the Weyl denominator to $`-e^{\alpha_i} \Delta`.*

This is the case $`w = s_i` of
{name}`TauCeti.mapDomain_smul_weylDenominator`, $`\alpha_i` being the only inversion of $`s_i`. -/
@[simp]
theorem mapDomain_reflection_weylDenominator {i : ι} (hi : i ∈ b.support) :
    AddMonoidAlgebra.mapDomain (P.reflection i) (weylDenominator P b) =
      -AddMonoidAlgebra.single (P.root i) 1 * weylDenominator P b := by
  classical
  have h := mapDomain_smul_weylDenominator P b (RootPairing.weylGroup.ofIdx P i)
  simp only [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.weylGroup.ofIdx_inv_eq, inversionsFinset_ofIdx P b hi,
    Finset.sum_singleton, Finset.card_singleton, pow_one] at h
  rw [h, AddMonoidAlgebra.single_neg]

end TauCeti
