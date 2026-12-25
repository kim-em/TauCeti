/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NotG2
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain

set_option doc.verso true

/-!
# The doubly-laced Chevalley commutator formula

For the pinned root vectors on a Kostant-stable lattice, this file proves the Chevalley commutator
formula when the root string consists of $`\beta`, $`\alpha + \beta`, $`2\alpha + \beta` and there
is no root $`\alpha + 2\beta`. The coefficients are the native integer structure constants:
$`c_{11} = N_{\alpha,\beta}` and $`c_{21} = N_{\alpha,\beta} N_{\alpha,\alpha+\beta} / 2`. The
division is exact in the integers; no factorial is inverted in the value ring. The result therefore
holds over every commutative ring, including characteristic two, and for any Kostant-stable lattice
with nilpotent simple root operators.

The multiplication and commutator identities specialize the two-factor formulas in
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.Basic`,
discharging their non-root hypotheses from the integral root datum.

Outside type $`G_2`, the double chain implies that $`3\alpha + \beta` and $`\alpha + 2\beta` are not
roots, so
{name (full := TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add)}`commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add`
applies. The non-root exclusions are proved in
{module}`TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain`, using Mathlib's root-string length
bound outside $`G_2` and the rational root system from
{module}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NotG2`. Alternatively, the
root-string conditions $`\operatorname{chainBotCoeff}(\alpha, \beta) = 0` and
$`\operatorname{chainTopCoeff}(\alpha, \beta) = 2` supply the same non-root hypotheses, without
excluding $`G_2`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15, with the convention
  $`[x, y] = x y x^{-1} y^{-1}`.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.
-/

public section

namespace TauCeti.DynkinType

open TauCeti.UniversalEnvelopingAlgebra RootPairing
open scoped commutatorElement

noncomputable section

variable {t : DynkinType} {ht : t.Valid}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
  ∀ v ∈ M, ρ u v ∈ M)
variable (hnil : ∀ i, IsNilpotent
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i))))

attribute [local instance high] Algebra.toModule

/-- Reorder two root-subgroup elements along a double string. The {lean}`α`-string through {lean}`β`
starts at {lean}`β` and has top coefficient two. The correction coefficients are computed in
$`\mathbb{Z}`. -/
theorem chevalleyRootSubgroup_mul_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
    {α β γ δ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (hbot : (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 0)
    (htop : (t.simplyConnectedRootDatum ht).chainTopCoeff α β = 2)
    (A : CommAlgCat ℤ) (u v : A) :
    chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u) *
        chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v) =
      chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v) *
        chevalleyRootSubgroup ρ M hM hnil γ A
          (.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        chevalleyRootSubgroup ρ M hM hnil δ A
          (.ofAdd (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
            (u ^ 2 * v))) *
        chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u) := by
  exact chevalleyRootSubgroup_mul_of_root_eq_add_of_root_eq_add ρ M hM hnil hγ hδ
    (root_add_root_notMem_range_root_of_chainTopCoeff_le_two
      (t.simplyConnectedRootDatum ht) hγ hδ htop.le)
    (root_add_root_notMem_range_root_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
      (t.simplyConnectedRootDatum ht) hγ hbot htop) A u v

/-- The Chevalley element-commutator formula when the {lean}`α`-string through {lean}`β` starts at
{lean}`β` and has top coefficient two. No restriction on the characteristic of the value ring is
needed. -/
theorem commutatorElement_chevalleyRootSubgroup_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
    {α β γ δ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (hbot : (t.simplyConnectedRootDatum ht).chainBotCoeff α β = 0)
    (htop : (t.simplyConnectedRootDatum ht).chainTopCoeff α β = 2)
    (A : CommAlgCat ℤ) (u v : A) :
    ⁅chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u),
        chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil γ A
        (.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
      chevalleyRootSubgroup ρ M hM hnil δ A
        (.ofAdd (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
          (u ^ 2 * v))) := by
  exact commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add
    ρ M hM hnil hγ hδ
    (root_add_root_notMem_range_root_of_chainTopCoeff_le_two
      (t.simplyConnectedRootDatum ht) hγ hδ htop.le)
    (root_add_root_notMem_range_root_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
      (t.simplyConnectedRootDatum ht) hγ hbot htop) A u v

/-- Outside $`G_2`, reorder $`x_{\alpha}(u) x_{\beta}(v)` as
$`x_{\beta}(v) x_{\gamma}(N_{\alpha,\beta} u v)` times
$`x_{\delta}((N_{\alpha,\beta} N_{\alpha,\gamma} / 2) u^2 v) x_{\alpha}(u)` along
$`\gamma = \alpha + \beta`, $`\delta = \alpha + \gamma`. The coefficients are integral and the value
ring is any commutative ring. -/
theorem chevalleyRootSubgroup_mul_of_ne_G2_of_root_eq_add_of_root_eq_add (h : t ≠ .G2)
    {α β γ δ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (A : CommAlgCat ℤ) (u v : A) :
    chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u) *
        chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v) =
      chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v) *
        chevalleyRootSubgroup ρ M hM hnil γ A
          (.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        chevalleyRootSubgroup ρ M hM hnil δ A
          (.ofAdd (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
            (u ^ 2 * v))) *
        chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u) := by
  let := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) h
  have hlen : (t.simplyConnectedRootDatum ht).chainBotCoeff α β +
      (t.simplyConnectedRootDatum ht).chainTopCoeff α β ≤ 2 := by
    simpa using (t.rationalRootSystem ht).chainBotCoeff_add_chainTopCoeff_le_two α β
  exact chevalleyRootSubgroup_mul_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
    ρ M hM hnil hγ hδ
    (chainBotCoeff_eq_zero_of_chainBotCoeff_add_chainTopCoeff_le_two
      (t.simplyConnectedRootDatum ht) hγ hδ hlen)
    ((t.simplyConnectedRootDatum ht).chainTopCoeff_eq_two_of_chainTopCoeff_le_two
      hγ hδ (by omega)) A u v

/-- Outside $`G_2`, the double chain $`\gamma = \alpha + \beta`, $`\delta = \alpha + \gamma` has
commutator formula
$`[x_\alpha(u), x_\beta(v)] = x_\gamma(N_{\alpha,\beta} u v) \, x_\delta((N_{\alpha,\beta} N_{\alpha,\gamma} / 2) u^2 v)`.
The coefficients are integral and the formula holds over every commutative value ring. -/
theorem commutatorElement_chevalleyRootSubgroup_of_ne_G2_of_root_eq_add_of_root_eq_add (h : t ≠ .G2)
    {α β γ δ : Fin t.numRoots}
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (A : CommAlgCat ℤ) (u v : A) :
    ⁅chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u),
        chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil γ A
        (.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
      chevalleyRootSubgroup ρ M hM hnil δ A
        (.ofAdd (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
          (u ^ 2 * v))) := by
  let := isNotG2_rationalRootSystem_of_ne_G2 (ht := ht) h
  have hlen : (t.simplyConnectedRootDatum ht).chainBotCoeff α β +
      (t.simplyConnectedRootDatum ht).chainTopCoeff α β ≤ 2 := by
    simpa using (t.rationalRootSystem ht).chainBotCoeff_add_chainTopCoeff_le_two α β
  exact commutatorElement_chevalleyRootSubgroup_of_chainBotCoeff_eq_zero_of_chainTopCoeff_eq_two
    ρ M hM hnil hγ hδ
    (chainBotCoeff_eq_zero_of_chainBotCoeff_add_chainTopCoeff_le_two
      (t.simplyConnectedRootDatum ht) hγ hδ hlen)
    ((t.simplyConnectedRootDatum ht).chainTopCoeff_eq_two_of_chainTopCoeff_le_two
      hγ hδ (by omega)) A u v

end

end TauCeti.DynkinType
