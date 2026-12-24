/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Cup products into $`\mu_n` vanish exactly when they bound in $`(K^s)^x`

Let $`K` be a field, $`K^s` a separable closure, $`G_K = \operatorname{AbsoluteGaloisGroup}(K)`, and
$`n` a natural number invertible in $`K`. Let $`M` and $`N` be topological $`G_K`-modules,
$`b : M \times N \to \mu_n` a continuous biadditive map with
$`b (g \cdot x, g \cdot y) = g \cdot b (x, y)`, and $`a : G_K \to M`, $`c : G_K \to N` continuous
$`1`-cocycles. The cup product of their classes in $`H^2(G_K, \mu_n)` is the class of the
$`2`-cocycle

```
(g, h) ↦ b (a g, g • c h).
```

This file proves that the cup product vanishes if and only if this cocycle, read in $`(K^s)^x`, is
the coboundary of a continuous $`1`-cochain $`G_K \to (K^s)^x`. The point is that the coboundary may
be taken with values in all of $`(K^s)^x` rather than in $`\mu_n`: the map
$`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)` is injective by the Kummer sequence and Hilbert 90, which
gives the criterion for an arbitrary $`2`-cocycle into $`\mu_n`,
{name}`TauCeti.H2pi_kummerCoeff_eq_zero_iff`. The same holds for every closed subgroup of $`G_K` in
place of $`G_K`, by {name}`TauCeti.H2pi_kummerCoeff_eq_zero_iff_of_isClosed`, and for the canonical
cup product on Mathlib's continuous cohomology, through the comparison
{name}`TauCeti.ContCohomology.explicitAddEquiv_cup11`.

## Main results

* {forward}`TauCeti.explicitCup11_kummerCoeff_eq_zero_iff`: for $`n` invertible in $`K`, the
  explicit cup product of the classes of $`a` and $`c` through $`b` vanishes in $`H^2(G_K, \mu_n)`
  exactly when $`(g, h) \mapsto b(a(g), g \cdot c(h))`, read in $`(K^s)^x`, is a continuous
  $`2`-coboundary; {forward}`TauCeti.explicitCup11_kummerCoeff_eq_zero_iff_of_isClosed` is the same
  statement for a closed subgroup of $`G_K`.
* {forward}`TauCeti.cup_ofDiscreteModulePairing_kummerCoeff_eq_zero_iff`: the same criterion for the
  canonical cup product on Mathlib's continuous cohomology, for discrete modules $`M` and $`N`.

## References

* The folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-! ### The explicit cup product -/

/-- *A cup product into $`\mu_n` vanishes exactly when its cocycle bounds in $`(K^s)^x`.* Let
{lean}`n` be invertible in {lean}`K`, $`b : M \times N \to \mu_n` a continuous biadditive map with
$`b (g \cdot x, g \cdot y) = g \cdot b (x, y)`, and {lean}`a`, {lean}`c` continuous $`1`-cocycles of
$`G_K` with values in {lean}`M` and {lean}`N`. The explicit cup product of their classes through
{lean}`b` vanishes in $`H^2(G_K, \mu_n)` if and only if $`(g, h) \mapsto b(a(g), g \cdot c(h))`,
read in $`(K^s)^x`, is the coboundary of a continuous $`1`-cochain $`G_K \to (K^s)^x`. -/
theorem explicitCup11_kummerCoeff_eq_zero_iff (hn : IsUnit (n : K))
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    (b : M →+ N →+ KummerCoeff K n) (hb : Continuous fun p : M × N => b p.1 p.2)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 (AbsoluteGaloisGroup K) M) (c : Z1 (AbsoluteGaloisGroup K) N) :
    explicitCup11 _ M N (KummerCoeff K n) b hb hequiv (a : H1 _ M) (c : H1 _ N) = 0 ↔
      (fun q : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K =>
        kummerCoeffIncl K n (b ((a : _ → M) q.1) (q.1 • (c : _ → N) q.2))) ∈
        B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  rw [explicitCup11_mk, H2pi_kummerCoeff_eq_zero_iff hn]

/-- *A cup product into $`\mu_n` vanishes exactly when its cocycle bounds in $`(K^s)^x`*, for a
closed subgroup {lean}`U` of $`G_K`. Let {lean}`n` be invertible in {lean}`K`,
$`b : M \times N \to \mu_n` a continuous biadditive map with
$`b (g \cdot x, g \cdot y) = g \cdot b (x, y)` for $`g \in U`, and {lean}`a`, {lean}`c` continuous
$`1`-cocycles of {lean}`U` with values in {lean}`M` and {lean}`N`. The explicit cup product of their
classes through {lean}`b` vanishes in $`H^2(U, \mu_n)` if and only if
$`(g, h) \mapsto b(a(g), g \cdot c(h))`, read in $`(K^s)^x`, is the coboundary of a continuous
$`1`-cochain $`U \to (K^s)^x`. -/
theorem explicitCup11_kummerCoeff_eq_zero_iff_of_isClosed (hn : IsUnit (n : K))
    {U : Subgroup (AbsoluteGaloisGroup K)} (hU : IsClosed (U : Set (AbsoluteGaloisGroup K)))
    {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction U M] [ContinuousSMul U M]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction U N] [ContinuousSMul U N]
    (b : M →+ N →+ KummerCoeff K n) (hb : Continuous fun p : M × N => b p.1 p.2)
    (hequiv : ∀ (g : U) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 U M) (c : Z1 U N) :
    explicitCup11 U M N (KummerCoeff K n) b hb hequiv (a : H1 U M) (c : H1 U N) = 0 ↔
      (fun q : U × U => kummerCoeffIncl K n (b ((a : U → M) q.1) (q.1 • (c : U → N) q.2))) ∈
        B2 U (UnitsCoeff K) := by
  rw [explicitCup11_mk, H2pi_kummerCoeff_eq_zero_iff_of_isClosed hn hU]

/-! ### The canonical cup product -/

/-- *A canonical cup product into $`\mu_n` vanishes exactly when its cocycle bounds in $`(K^s)^x`.*
Let {lean}`n` be invertible in {lean}`K`, {lean}`M` and {lean}`N` discrete $`G_K`-modules,
$`b : M \times N \to \mu_n` a biadditive map with $`b (g \cdot x, g \cdot y) = g \cdot b (x, y)`,
and {lean}`a`, {lean}`c` continuous $`1`-cocycles with values in {lean}`M` and {lean}`N`. The cup
product, on Mathlib's continuous cohomology, of the classes of {lean}`a` and {lean}`c` through
{lean}`b` vanishes in $`H^2(G_K, \mu_n)` if and only if $`(g, h) \mapsto b(a(g), g \cdot c(h))`,
read in $`(K^s)^x`, is the coboundary of a continuous $`1`-cochain $`G_K \to (K^s)^x`. -/
theorem cup_ofDiscreteModulePairing_kummerCoeff_eq_zero_iff (hn : IsUnit (n : K))
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction (AbsoluteGaloisGroup K) N] [ContinuousSMul (AbsoluteGaloisGroup K) N]
    (b : M →+ N →+ KummerCoeff K n)
    (hequiv : ∀ (g : AbsoluteGaloisGroup K) (x : M) (y : N), b (g • x) (g • y) = g • b x y)
    (a : Z1 (AbsoluteGaloisGroup K) M) (c : Z1 (AbsoluteGaloisGroup K) N) :
    (ofDiscreteModulePairing b hequiv).cup 1 1
        (explicitH1AddEquivContinuousCohomology _ M (a : H1 _ M))
        (explicitH1AddEquivContinuousCohomology _ N (c : H1 _ N)) = 0 ↔
      (fun q : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K =>
        kummerCoeffIncl K n (b ((a : _ → M) q.1) (q.1 • (c : _ → N) q.2))) ∈
        B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  rw [explicitAddEquiv_cup11, AddEquiv.map_eq_zero_iff,
    explicitCup11_kummerCoeff_eq_zero_iff hn]

end TauCeti
