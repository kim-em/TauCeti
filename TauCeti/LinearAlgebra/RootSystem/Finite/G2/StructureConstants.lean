/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer structure constants in local G₂ configurations

This file studies integer structure constants in local G₂ configurations of roots $`\alpha` and
$`\beta`. The results apply to any integer table $`N` with $`|N(i, j)| = p(i, j) + 1` whenever
$`\alpha_i + \alpha_j` is a root, where $`p(i, j)` is {name}`RootPairing.chainBotCoeff`, over a
finite crystallographic root pairing over a domain of characteristic zero. Every table of type
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants`
satisfies this hypothesis by
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants.natAbs_structConst`,
and the pinned constants
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant")}`TauCeti.DynkinType.structureConstant`
of a valid Dynkin type satisfy it by
{name (scope := "TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant")}`TauCeti.DynkinType.natAbs_structureConstant`.

* {forward}`RootPairing.natAbs_of_triple_chain` assumes that $`\alpha + \beta`, $`2\alpha + \beta`
  and $`3\alpha + \beta` are roots. It derives that $`3\alpha + 2\beta` is a root from
  {name}`RootPairing.root_add_root_mem_range_root_of_three_le_chainTopCoeff`, and gives the absolute
  values of $`N` at $`(\alpha, \beta)`, $`(\alpha, \alpha + \beta)`, $`(\alpha, 2\alpha + \beta)`
  and $`(2\alpha + \beta, \alpha + \beta)`; in this configuration
  $`\langle \beta, \alpha^\vee \rangle = -3` by
  {name}`RootPairing.pairingIn_eq_neg_three_of_three_le_chainTopCoeff`.
* {forward}`RootPairing.g2_short_long_coefficients_isUnit` shows, in the same configuration, that
  the four coefficients $`c = N \alpha \beta`, $`d = c (N \alpha (\alpha + \beta) / 2)`,
  $`a = d (N \alpha (2\alpha + \beta) / 3)` and
  $`b = d c (N (2\alpha + \beta) (\alpha + \beta) / 3)` of the short–long collection formula are
  units of $`\mathbb{Z}`.
* {forward}`RootPairing.natAbs_of_g2_short_pair` assumes that $`\alpha + \beta`, $`2\alpha + \beta`
  and $`\alpha + 2\beta` are roots, and gives the absolute values of $`N` at $`(\alpha, \beta)`,
  $`(\alpha, \alpha + \beta)` and $`(\alpha + \beta, \beta)`.

No other root sums are assumed, and the root pairing may have further components.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
* R. W. Carter, _Simple Groups of Lie Type_, §4.2.
-/

public section

namespace RootPairing

variable {ι R X Y : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : RootPairing ι R X Y} [P.IsCrystallographic] {α β γ δ ε : ι}

/-- Let {lean}`N` be an integer table with $`|N(i, j)| = p(i, j) + 1` whenever
$`\alpha_i + \alpha_j` is a root, where $`p(i, j)` is {name}`RootPairing.chainBotCoeff`. In the
triple string $`\beta, \alpha + \beta, 2\alpha + \beta, 3\alpha + \beta`, the entries of {lean}`N`
at $`(\alpha, \beta)`, $`(\alpha, \alpha + \beta)`, $`(\alpha, 2\alpha + \beta)` and
$`(2\alpha + \beta, \alpha + \beta)` have absolute values $`1`, $`2`, $`3` and $`3`. Every table
of type {name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants`
satisfies the hypothesis on {lean}`N` by
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem natAbs_of_triple_chain {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    (N α β).natAbs = 1 ∧ (N α γ).natAbs = 2 ∧ (N α δ).natAbs = 3 ∧ (N δ γ).natAbs = 3 := by
  have h := P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chainBotCoeff_of_three_le_chainTopCoeff h hγ hδ
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ
  rw [hN hγ, hN hδ, hN hε, hN hζ, h₁, h₂, h₃, h₄]
  decide

/-- Let {lean}`N` be an integer table with $`|N(i, j)| = p(i, j) + 1` whenever
$`\alpha_i + \alpha_j` is a root, where $`p(i, j)` is {name}`RootPairing.chainBotCoeff`. If
$`\alpha + \beta`, $`2\alpha + \beta` and $`3\alpha + \beta` are roots, the four coefficients $`c`,
$`d`, $`a` and $`b` of the short–long collection formula are units of $`\mathbb{Z}`, that is, each
is $`1` or $`-1`. The divisions are taken in $`\mathbb{Z}`. Every table of type
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants`
satisfies the hypothesis on {lean}`N` by
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem g2_short_long_coefficients_isUnit {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    let c := N α β
    let d := c * (N α γ / 2)
    let a := d * (N α δ / 3)
    let b := d * c * (N δ γ / 3)
    IsUnit c ∧ IsUnit d ∧ IsUnit a ∧ IsUnit b := by
  obtain ⟨hc, hd, ha, hb⟩ := natAbs_of_triple_chain hN hγ hδ hε
  rcases Int.natAbs_eq_iff.mp hc with hc | hc <;> rcases Int.natAbs_eq_iff.mp hd with hd | hd <;>
    rcases Int.natAbs_eq_iff.mp ha with ha | ha <;> rcases Int.natAbs_eq_iff.mp hb with hb | hb <;>
    norm_num [hc, hd, ha, hb]

/-- Let {lean}`N` be an integer table with $`|N(i, j)| = p(i, j) + 1` whenever
$`\alpha_i + \alpha_j` is a root, where $`p(i, j)` is {name}`RootPairing.chainBotCoeff`. If
$`\alpha + \beta`, $`2\alpha + \beta` and $`\alpha + 2\beta` are roots, the entries of {lean}`N` at
$`(\alpha, \beta)`, $`(\alpha, \alpha + \beta)` and $`(\alpha + \beta, \beta)` have absolute values
$`2`, $`3` and $`3`. Every table of type
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants`
satisfies the hypothesis on {lean}`N` by
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem natAbs_of_g2_short_pair {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    (N α β).natAbs = 2 ∧ (N α γ).natAbs = 3 ∧ (N γ β).natAbs = 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ hδ)
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add
      (hγ.trans (add_comm _ _)) (hε.trans (add_comm _ _))) hγ
  rw [hN hγ, hN hδ, hN hε, h₁, h₂, h₃]
  decide

end RootPairing
