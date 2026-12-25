/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Subgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Commutator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chevalley commutator formula for root strings of length at most three

Let $`x_{\alpha}(u) = \sum_n u^n \rho(e_{\alpha})^{(n)}` be the root subgroups of the pinned
Chevalley system on a Kostant-stable lattice, over a commutative ring of values. For two linearly
independent roots $`\alpha` and $`\beta`, Chevalley's commutator formula expresses

```
⁅x_α(u), x_β(v)⁆ = x_α(u) x_β(v) x_α(u)⁻¹ x_β(v)⁻¹ = ∏ x_{iα+jβ}(c_{ij} uⁱ vʲ)
```

as a product over the roots $`i\alpha + j\beta` with $`i, j > 0`, in increasing $`i + j`. This file
proves the formula, with coefficients given by the native structure constants $`N_{\alpha,\beta}`,
in the four cases in which at most two roots $`i\alpha + j\beta` occur:

* $`\alpha + \beta` is neither a root nor zero: the root subgroups commute;
* $`\alpha + \beta` is a root but $`2\alpha + \beta` and $`\alpha + 2\beta` are not:
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v)`;
* $`\alpha + \beta` and $`2\alpha + \beta` are roots but $`3\alpha + \beta` and $`\alpha + 2\beta`
  are not:
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v) x_{2\alpha+\beta}(M_{\alpha,\beta,2} u^2 v)`,
  where $`M_{\alpha,\beta,2} = N_{\alpha,\beta} N_{\alpha,\alpha+\beta} / 2` is the integer with
  $`(ad e_{\alpha})^2 e_{\beta} / 2 = M_{\alpha,\beta,2} e_{2\alpha+\beta}`;
* $`\alpha + \beta` and $`\alpha + 2\beta` are roots but $`2\alpha + \beta` and $`\alpha + 3\beta`
  are not:
  $`[x_{\alpha}(u), x_{\beta}(v)] = x_{\alpha+\beta}(N_{\alpha,\beta} u v) x_{\alpha+2\beta}(-M_{\beta,\alpha,2} u v^2)`,
  where $`M_{\beta,\alpha,2} = N_{\beta,\alpha} N_{\beta,\alpha+\beta} / 2`.

The division by two is exact in $`\mathbb{Z}`: by Chevalley's theorem
$`N_{\alpha,\beta} = \pm(r + 1)` and $`N_{\alpha,\alpha+\beta} = \pm(r + 2)` for $`r` the largest
integer with $`\beta - r\alpha` a root. So the formulas hold over every commutative ring, in every
characteristic. Together with the case $`-\beta = \alpha`, which is not a commutator relation, these
cover every pair of roots in the simply laced types and every pair in the types $`B`, $`C` and
$`F_4` up to exchanging $`\alpha` and $`\beta`. The remaining pairs of type $`G_2` are treated by
the straightening relations in the $`G_2` subdirectory of this one.

The proofs use the integral exponential identities and their transport to Kostant root subgroups in
{module}`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Commutator.Basic`. In
particular, the two-factor product relation specializes
{name}`TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupPoints_mul_of_lie_lie_eq'`; here the
bracket hypotheses are derived from the root datum rather than assumed.

## Main results

* {forward}`TauCeti.DynkinType.commute_chevalleyRootSubgroup`: root subgroups of roots whose sum is
  neither a root nor zero commute.
* {forward}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_root_eq_add`: the
  one-factor commutator formula.
* {forward}`TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add`:
  the two-factor commutator formula along the root string $`\beta`, $`\alpha + \beta`,
  $`2\alpha + \beta`.
* {forward}`TauCeti.DynkinType.chevalleyRootSubgroup_mul_of_root_eq_add_of_root_eq_add`: the
  corresponding two-factor product relation.
* {forward}`TauCeti.DynkinType.chevalleyRootSubgroup_mul_of_add`: the single-term product relation
  $`x_{\alpha}(u) x_{\beta}(v) = x_{\beta}(v) x_{\alpha+\beta}(N_{\alpha,\beta} u v) x_{\alpha}(u)`
  when $`e_{\alpha+\beta}` commutes with $`e_{\alpha}` and $`e_{\beta}`, for every Dynkin type.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, Theorem 5.2.2.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Chapter VI, §1, no. 3.
-/

public section

namespace TauCeti.DynkinType

open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra
open scoped commutatorElement

noncomputable section

variable {t : DynkinType} {ht : t.Valid} {α β γ δ : Fin t.numRoots}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
  (M : AddSubgroup V)
  (hM : ∀ u ∈ kostantForm (t.lieBasis ht).rootGenerator (t.lieBasis ht).h,
    ∀ v ∈ M, ρ u v ∈ M)
  (hnil : ∀ i, IsNilpotent
    (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i))))

attribute [local instance high] Algebra.toModule

/-- *Root subgroups commute when the roots do not sum to a root.* If $`\alpha + \beta` is neither a
root nor zero, then $`x_{\alpha}(u)` and $`x_{\beta}(v)` commute, over every commutative ring of
values. -/
theorem commute_chevalleyRootSubgroup
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (h₀ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0)
    (A : CommAlgCat ℤ) (u v : A) :
    Commute (chevalleyRootSubgroup ρ M hM hnil α A (Multiplicative.ofAdd u))
      (chevalleyRootSubgroup ρ M hM hnil β A (Multiplicative.ofAdd v)) := by
  have hdp := dividedPower_chevalleySystem_smul_mem ρ M hM hnil
  apply Units.ext
  simpa only [Units.val_mul, chevalleyRootSubgroup_val, toAdd_ofAdd] using
    (commute_baseChangeExp M (commute_of_lie_eq_zero ρ (lie_chevalleySystem_eq_zero h h₀))
      (hdp α) (hdp β) u v).eq

/-- *The one-factor Chevalley commutator formula.* If $`\gamma = \alpha + \beta` is a root while
$`2\alpha + \beta` and $`\alpha + 2\beta` are not, then
$`[x_{\alpha}(u), x_{\beta}(v)] = x_{\gamma}(N_{\alpha,\beta} u v)` over every commutative ring of
values. In the simply laced types this covers every pair of roots whose sum is a root. -/
theorem commutatorElement_chevalleyRootSubgroup_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : CommAlgCat ℤ) (u v : A) :
    ⁅chevalleyRootSubgroup ρ M hM hnil α A (Multiplicative.ofAdd u),
      chevalleyRootSubgroup ρ M hM hnil β A (Multiplicative.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil γ A
        (Multiplicative.ofAdd ((t.structureConstant ht α β : A) * (u * v))) := by
  have hαγ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ =
      2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β := by
    rw [hγ]; module
  have hβγ : (t.simplyConnectedRootDatum ht).root β + (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β := by
    rw [hγ]; module
  refine commutatorElement_chevalleyRootSubgroup_of_lie_eq ρ M hM hnil
    (lie_chevalleySystem_eq_structureConstant_zsmul hγ)
    (lie_chevalleySystem_eq_zero_of_add_eq hγ (hαγ ▸ hα))
    (lie_chevalleySystem_eq_zero_of_add_eq (hγ.trans (add_comm _ _)) (hβγ ▸ hβ)) A u v

/-- Reordering root-subgroup elements with sum roots $`\alpha + \beta` and $`2\alpha + \beta`, when
the further sums $`3\alpha + \beta` and $`\alpha + 2\beta` are not roots, uses the integral
Chevalley coefficients. -/
theorem chevalleyRootSubgroup_mul_of_root_eq_add_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (hαδ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root δ ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβγ : (t.simplyConnectedRootDatum ht).root β + (t.simplyConnectedRootDatum ht).root γ ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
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
  have hαβ := lie_chevalleySystem_eq_structureConstant_zsmul hγ
  have hααβ : ⁅t.chevalleySystem ht α, ⁅t.chevalleySystem ht α, t.chevalleySystem ht β⁆⁆ =
      (2 * (t.structureConstant ht α β * t.structureConstant ht α γ / 2)) •
        t.chevalleySystem ht δ := by
    rw [hαβ, lie_zsmul, lie_chevalleySystem_eq_structureConstant_zsmul hδ, smul_smul,
      Int.mul_ediv_cancel' (two_dvd_structureConstant_mul_structureConstant hγ)]
  have hn := isNilpotent_apply_ι_chevalleySystem ρ hnil
  have hcollection := kostantRootSubgroupPoints_mul_of_lie_lie_eq'
    (t.chevalleySystem ht) (t.lieBasis ht).h ρ M
    (kostantForm_chevalleySystem_smul_mem ρ M hM hnil) hαβ hααβ
    (lie_chevalleySystem_eq_zero_of_add_eq hδ hαδ)
    (lie_chevalleySystem_eq_zero_of_add_eq (hγ.trans (add_comm _ _)) hβγ)
    (hn α) (hn β) (hn γ) (hn δ)
    ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm (.ofAdd u))
    ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm (.ofAdd v))
  simpa only [chevalleyRootSubgroup_eq_kostantRootSubgroupPoints,
    MulEquiv.apply_symm_apply, toAdd_ofAdd] using hcollection

/-- *The two-factor Chevalley commutator formula.* If $`\gamma = \alpha + \beta` and
$`\delta = 2\alpha + \beta` are roots while $`3\alpha + \beta` and $`\alpha + 2\beta` are not, then
over every commutative ring of values

```
⁅x_α(u), x_β(v)⁆ = x_γ(N_{α,β} u v) x_δ(M u² v),    M = N_{α,β} N_{α,γ} / 2,
```

where {lean}`M` is the integer with $`(ad e_{\alpha})^2 e_{\beta} / 2 = M e_{\delta}`; the division
is exact. In the types {name}`B`, {name}`C` and $`F_4` this covers every pair {lean}`α`, {lean}`β`
with $`2\alpha + \beta` a root. -/
theorem commutatorElement_chevalleyRootSubgroup_of_root_eq_add_of_root_eq_add
    (hγ : (t.simplyConnectedRootDatum ht).root γ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
    (hδ : (t.simplyConnectedRootDatum ht).root δ =
      (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root γ)
    (hαδ : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root δ ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (hβγ : (t.simplyConnectedRootDatum ht).root β + (t.simplyConnectedRootDatum ht).root γ ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (A : CommAlgCat ℤ) (u v : A) :
    ⁅chevalleyRootSubgroup ρ M hM hnil α A (.ofAdd u),
        chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil γ A
          (.ofAdd ((t.structureConstant ht α β : A) * (u * v))) *
        chevalleyRootSubgroup ρ M hM hnil δ A
          (.ofAdd (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) *
            (u ^ 2 * v))) := by
  have := t.isReduced_simplyConnectedRootDatum ht
  obtain ⟨hβδ, hβδ₀⟩ :=
    RootPairing.root_add_root_notMem_range_root_and_ne_zero_of_root_eq_add_of_root_eq_add
      (t.simplyConnectedRootDatum ht) hγ hδ
  have hprod := chevalleyRootSubgroup_mul_of_root_eq_add_of_root_eq_add
    ρ M hM hnil hγ hδ hαδ hβγ A u v
  have hcomm := (commute_chevalleyRootSubgroup_of_lie_eq_zero ρ M hM hnil
    (lie_chevalleySystem_eq_zero_of_add_eq (hγ.trans (add_comm _ _)) hβγ) A v
    ((t.structureConstant ht α β : A) * (u * v))).mul_right
      (commute_chevalleyRootSubgroup ρ M hM hnil hβδ hβδ₀ A v
        (((t.structureConstant ht α β * t.structureConstant ht α γ / 2 : ℤ) : A) * (u ^ 2 * v)))
  rw [commutatorElement_def, hprod, mul_inv_cancel_right,
    mul_assoc (chevalleyRootSubgroup ρ M hM hnil β A (.ofAdd v)), hcomm.eq, mul_inv_cancel_right]

/-- The single-term Chevalley product relation, when the sum-root vector commutes with both
input vectors. No restriction on Dynkin type or root lengths is required. -/
theorem chevalleyRootSubgroup_mul_of_add
    {i j k : Fin t.numRoots}
    (hij : (t.simplyConnectedRootDatum ht).root k =
      (t.simplyConnectedRootDatum ht).root i + (t.simplyConnectedRootDatum ht).root j)
    (hik : ⁅t.chevalleySystem ht i, t.chevalleySystem ht k⁆ = 0)
    (hjk : ⁅t.chevalleySystem ht j, t.chevalleySystem ht k⁆ = 0)
    (A : CommAlgCat ℤ) (u v : A) :
    chevalleyRootSubgroup ρ M hM hnil i A (Multiplicative.ofAdd u) *
        chevalleyRootSubgroup ρ M hM hnil j A (Multiplicative.ofAdd v) =
      chevalleyRootSubgroup ρ M hM hnil j A (Multiplicative.ofAdd v) *
        chevalleyRootSubgroup ρ M hM hnil k A
          (Multiplicative.ofAdd ((t.structureConstant ht i j : A) * (u * v))) *
        chevalleyRootSubgroup ρ M hM hnil i A (Multiplicative.ofAdd u) :=
  chevalleyRootSubgroup_mul_of_lie_eq ρ M hM hnil
    (lie_chevalleySystem_eq_structureConstant_zsmul hij) hik hjk A u v

end

end TauCeti.DynkinType
