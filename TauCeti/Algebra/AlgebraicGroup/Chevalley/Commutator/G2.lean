/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.LongSum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.ShortLong
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.G2.ShortPair
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chevalley commutator formula in type $`G_2`

For a Chevalley datum $`D` of type $`G_2` and a commutative ring $`A`, this file records Chevalley's
commutator formula

```
⁅x_α(u), x_β(v)⁆ = x_α(u) x_β(v) x_α(u)⁻¹ x_β(v)⁻¹ = ∏ x_{iα+jβ}(c_{ij} uⁱ vʲ),
```

the product over the roots $`i\alpha + j\beta` with $`i, j > 0` in increasing $`i + j`, on the
points of $`D` for the pairs of roots not already covered by
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic`. The coefficients are
integers built from the structure constants $`N_{\alpha,\beta}` of the pinned Chevalley system, with
the divisions by two and three performed in $`\mathbb{Z}`, so the formulas hold over every
commutative ring, including rings of characteristic two and three.

* If $`\alpha + \beta` is a long root,
  $`[x_\alpha(u), x_\beta(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v)`.
* If $`\alpha`, $`\beta` and $`\alpha + \beta` are short, the other roots $`i\alpha + j\beta` are
  $`2\alpha + \beta` and $`\alpha + 2\beta`, both long, and the commutator has three factors.
* If $`\alpha` is short, $`\beta` is long and $`\alpha + \beta` is a root, the roots
  $`i\alpha + j\beta` are $`\alpha + \beta`, $`2\alpha + \beta`, $`3\alpha + \beta` and
  $`3\alpha + 2\beta`, and the commutator has four factors. The commutator with the long root first
  has the same four factors with other coefficients; its coefficient of $`x_{3\alpha+2\beta}` is
  half the one with the short root first.

Together with the commuting and one-factor cases of
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic`, these give the
commutator formula for every pair of roots $`\alpha \ne -\beta` of $`G_2`. They are the identities
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_G2_of_long_sum`,
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_g2_short_pair`,
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_g2_short_long` and
{name}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_g2_long_short` on the lattice
of $`D`, written in its weight basis.

## Main results

* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_G2_of_long_sum`: the
  one-factor formula when $`\alpha + \beta` is long.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_g2_short_pair`: the
  three-factor formula for two short roots with short sum.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_g2_short_long`: the
  four-factor formula with the short root first.
* {forward}`TauCeti.DynkinType.ChevalleyDatum.commutatorElement_rootSubgroup_of_g2_long_short`: the
  four-factor formula with the long root first.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2. The commutator convention here is
  $`x y x^{-1} y^{-1}`, not Carter's $`x^{-1} y^{-1} x y`.
-/

public section

open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {ht : G2.Valid} (D : ChevalleyDatum G2 ht)

/-- *The $`G_2` commutator formula with a long sum.* If $`\gamma = \alpha + \beta` is a long root,
then $`[x_\alpha(u), x_\beta(v)] = x_\gamma(N_{\alpha,\beta} u v)` in the points of a $`G_2` datum
over every commutative ring. -/
theorem commutatorElement_rootSubgroup_G2_of_long_sum {α β γ : Fin G2.numRoots}
    (hγ : g2Length γ = 3)
    (hadd : (G2.simplyConnectedRootDatum ht).root γ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root β)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd ((G2.structureConstant ht α β : A) * (u * v))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  rw [← map_commutatorElement, commutatorElement_chevalleyRootSubgroup_G2_of_long_sum
    D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator hγ hadd (CommAlgCat.of ℤ A) u v]

/-- *The $`G_2` short-pair commutator formula.* Let $`k = i + j`, $`l = 2i + j` and $`m = i + 2j`
all be roots, so that {lean}`i`, {lean}`j` and {lean}`k` are short. Then in the points of a $`G_2`
datum over every commutative ring

```
⁅x_i(u), x_j(v)⁆ = x_k(2c u v) x_l(3d u² v) x_m(-3a u v²),
```

where $`c = N_{i,j} / 2`, $`d = c (N_{i,k} / 3)` and $`a = c (N_{k,j} / 3)`; the divisions are exact
in $`\mathbb{Z}`. -/
theorem commutatorElement_rootSubgroup_of_g2_short_pair {i j k l m : Fin G2.numRoots}
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints i A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints j A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints k A
          (Multiplicative.ofAdd (((G2.structureConstant ht i j / 2 : ℤ) : A) * (2 * u * v))) *
        D.rootSubgroupPoints l A
          (Multiplicative.ofAdd
            (((G2.structureConstant ht i j / 2 * (G2.structureConstant ht i k / 3) : ℤ) : A) *
              (3 * u ^ 2 * v))) *
        D.rootSubgroupPoints m A
          (Multiplicative.ofAdd
            (-((G2.structureConstant ht i j / 2 * (G2.structureConstant ht k j / 3) : ℤ) : A) *
              (3 * u * v ^ 2))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  rw [← map_commutatorElement, ← map_mul, ← map_mul,
    commutatorElement_chevalleyRootSubgroup_of_g2_short_pair D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator hij hik hkj
      (CommAlgCat.of ℤ A) u v]

/-- *The $`G_2` commutator formula, short root first.* Let {lean}`α` be short and {lean}`β` long,
with $`\gamma = \alpha + \beta`, $`\delta = 2\alpha + \beta`, $`\varepsilon = 3\alpha + \beta` and
$`\zeta = 3\alpha + 2\beta` roots. Then in the points of a $`G_2` datum over every commutative ring

```
⁅x_α(u), x_β(v)⁆ = x_γ(c u v) x_δ(d u² v) x_ε(a u³ v) x_ζ(2b u³ v²),
```

where $`c = N_{\alpha,\beta}`, $`d = c (N_{\alpha,\gamma} / 2)`, $`a = d (N_{\alpha,\delta} / 3)`
and $`b = d c (N_{\delta,\gamma} / 3)`; the divisions are exact in $`\mathbb{Z}`. -/
theorem commutatorElement_rootSubgroup_of_g2_short_long {α β γ δ ε ζ : Fin G2.numRoots}
    (hγ : (G2.simplyConnectedRootDatum ht).root γ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root β)
    (hδ : (G2.simplyConnectedRootDatum ht).root δ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root γ)
    (hε : (G2.simplyConnectedRootDatum ht).root ε =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root δ)
    (hζ : (G2.simplyConnectedRootDatum ht).root ζ =
      (G2.simplyConnectedRootDatum ht).root δ + (G2.simplyConnectedRootDatum ht).root γ)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints α A (Multiplicative.ofAdd u),
        D.rootSubgroupPoints β A (Multiplicative.ofAdd v)⁆ =
      D.rootSubgroupPoints γ A
          (Multiplicative.ofAdd ((G2.structureConstant ht α β : A) * (u * v))) *
        D.rootSubgroupPoints δ A
          (Multiplicative.ofAdd
            (((G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) : ℤ) : A) *
              (u ^ 2 * v))) *
        D.rootSubgroupPoints ε A
          (Multiplicative.ofAdd
            (((G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) *
                (G2.structureConstant ht α δ / 3) : ℤ) : A) * (u ^ 3 * v))) *
        D.rootSubgroupPoints ζ A
          (Multiplicative.ofAdd
            (((2 * (G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) *
                G2.structureConstant ht α β * (G2.structureConstant ht δ γ / 3)) : ℤ) : A) *
              (u ^ 3 * v ^ 2))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  rw [← map_commutatorElement, ← map_mul, ← map_mul, ← map_mul,
    commutatorElement_chevalleyRootSubgroup_of_g2_short_long D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator hγ hδ hε hζ
      (CommAlgCat.of ℤ A) u v]

/-- *The $`G_2` commutator formula, long root first.* Let {lean}`α` be short and {lean}`β` long,
with $`\gamma = \alpha + \beta`, $`\delta = 2\alpha + \beta`, $`\varepsilon = 3\alpha + \beta` and
$`\zeta = 3\alpha + 2\beta` roots. Then in the points of a $`G_2` datum over every commutative ring

```
⁅x_β(v), x_α(u)⁆ = x_γ(-c u v) x_δ(-d u² v) x_ε(-a u³ v) x_ζ(b u³ v²),
```

with $`c`, $`d`, $`a` and $`b` as in {name}`commutatorElement_rootSubgroup_of_g2_short_long`. -/
theorem commutatorElement_rootSubgroup_of_g2_long_short {α β γ δ ε ζ : Fin G2.numRoots}
    (hγ : (G2.simplyConnectedRootDatum ht).root γ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root β)
    (hδ : (G2.simplyConnectedRootDatum ht).root δ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root γ)
    (hε : (G2.simplyConnectedRootDatum ht).root ε =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root δ)
    (hζ : (G2.simplyConnectedRootDatum ht).root ζ =
      (G2.simplyConnectedRootDatum ht).root δ + (G2.simplyConnectedRootDatum ht).root γ)
    (A : Type v) [CommRing A] (u v : A) :
    ⁅D.rootSubgroupPoints β A (Multiplicative.ofAdd v),
        D.rootSubgroupPoints α A (Multiplicative.ofAdd u)⁆ =
      D.rootSubgroupPoints γ A
          (Multiplicative.ofAdd (-(G2.structureConstant ht α β : A) * (u * v))) *
        D.rootSubgroupPoints δ A
          (Multiplicative.ofAdd
            (-((G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) : ℤ) : A) *
              (u ^ 2 * v))) *
        D.rootSubgroupPoints ε A
          (Multiplicative.ofAdd
            (-((G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) *
                (G2.structureConstant ht α δ / 3) : ℤ) : A) * (u ^ 3 * v))) *
        D.rootSubgroupPoints ζ A
          (Multiplicative.ofAdd
            (((G2.structureConstant ht α β * (G2.structureConstant ht α γ / 2) *
                G2.structureConstant ht α β * (G2.structureConstant ht δ γ / 3) : ℤ) : A) *
              (u ^ 3 * v ^ 2))) := by
  apply (D.points A).subtype_injective
  simp only [map_commutatorElement, map_mul, Subgroup.coe_subtype, coe_rootSubgroupPoints]
  rw [← map_commutatorElement, ← map_mul, ← map_mul, ← map_mul,
    commutatorElement_chevalleyRootSubgroup_of_g2_long_short D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator hγ hδ hε hζ
      (CommAlgCat.of ℤ A) u v]

end TauCeti.DynkinType.ChevalleyDatum
