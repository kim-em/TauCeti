/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.GeneralLinearGroup.FixingSubgroup
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.LinearAlgebra.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperplane-fixer averages in the Hall algebra of $`\operatorname{GL}_n(k)`

For a finite field $`k`, a finite-dimensional $`k`-vector space $`V`, and a nonzero linear
functional $`\varphi` (an element of {name}`Module.Dual`) with kernel
$`H = \ker \varphi`, the pointwise fixer
$`N = \operatorname{fixingSubgroup}(\operatorname{End}_k(V)^\times, H)` is parametrized bijectively
by $`\operatorname{End}_k(k)^\times` times the space of $`k`-linear maps from $`k` to $`H` via
{name}`LinearEquiv.fixingSubgroupEquivProd`. Averaging
$`F(\operatorname{ofEnd}(g)) \cdot \chi^{-1}(\det g)` over $`g \in N` evaluates the rank-$`1`
multiplication adjoint $`\operatorname{mulAdjoint}(1, \operatorname{detChar}(\chi), F)` at
$`\operatorname{ofEnd}(1_{\operatorname{End}_k(H)})`.

## Main results

* {forward}`TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup`: the average of
  $`F(\operatorname{ofEnd}(g)) \cdot \chi^{-1}(\det g)` over
  $`\operatorname{fixingSubgroup}(\operatorname{End}_k(V)^\times, \ker \varphi)` equals
  $`\operatorname{mulAdjoint}(1, \operatorname{detChar}(\chi), F)(\operatorname{ofEnd}(1_{\operatorname{End}_k(\ker \varphi)}))`.
* {forward}`TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup_eq_zero_of_isCuspidal` and
  {forward}`TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup_multiset_prod_eq_zero`:
  vanishing corollaries for cuspidal functions (when $`2 \le \operatorname{finrank}(k, V)`) and
  products of cuspidal functions orthogonal to $`\operatorname{detChar}(\chi)` in rank $`1`.

## References

* Adapted from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC), [src/Lib/LocalGL/Green/LabelCharacters.lean][LabelCharacters] (the source's lemma on the
  mean of label characters times the inverse determinant over the hyperplane group, the source's
  lemma on the vanishing of the skew pairing of the determinant character with label characters).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[LabelCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Green/LabelCharacters.lean
-/

public section

open Module TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-- For a nonzero linear functional {lean}`φ : Module.Dual k V`, the average of
$`F(\operatorname{ofEnd}(g)) \cdot \chi^{-1}(\det g)` over the pointwise fixer
{lean}`fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V)` equals the rank-$`1`
multiplication adjoint {lean}`mulAdjoint 1 χ.detChar F` evaluated at the identity on
{lean}`LinearMap.ker φ`. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup
    {k V : Type*} [Field k] [Fintype k] [DecidableEq k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) (F : HallAlgebra k) :
    𝔼 g : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        F (ofEnd (g.val : Module.End k V)) * χ⁻¹ (LinearMap.det (g.val : Module.End k V)) =
      mulAdjoint 1 χ.detChar F (ofEnd (1 : Module.End k (LinearMap.ker φ))) := by
  classical
  have : Finite (Module.End k k) := Module.finite_of_finite k
  have : Finite (k →ₗ[k] LinearMap.ker φ) := Module.finite_of_finite k
  let : Fintype (Module.End k k)ˣ := Fintype.ofFinite _
  let : Fintype (k →ₗ[k] LinearMap.ker φ) := Fintype.ofFinite _
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, φ v ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  have hv : φ ((φ v₀)⁻¹ • v₀) = 1 := by simp [hv₀]
  let e := (LinearMap.kerProdEquivOfApplyEqOne hv).symm
  let param := e.fixingSubgroupEquivProd fun h ↦
    (LinearMap.kerProdEquivOfApplyEqOne hv).symm_apply_eq.mpr (by simp)
  have hcls (g : (Module.End k k)ˣ) (x : k →ₗ[k] LinearMap.ker φ) :
      ofEnd ((param (g, x)).val : Module.End k V) =
        ofEnd (Module.End.blockTriangular (1 : Module.End k (LinearMap.ker φ))
          (g : Module.End k k) x) :=
    ofEnd_eq_of_apply_eq e fun v ↦ by
      simp [param, LinearEquiv.coe_fixingSubgroupEquivProd_apply, LinearEquiv.conj_apply]
  have hI := rankInner_finrank_eq_expect (V := k) (k := k)
  rw [Module.finrank_self] at hI
  rw [← Fintype.expect_equiv param _ _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
    Finset.expect_product, mulAdjoint_apply, hI]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [param, LinearEquiv.det_fixingSubgroupEquivProd, hcls, MulChar.detChar_ofEnd,
    ← Complex.star_def, MulChar.star_apply', blockAverage_ofEnd, Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ ↦ mul_comm _ _

/-- If {lean}`F : HallAlgebra k` is cuspidal and {lean}`2 ≤ Module.finrank k V`, then the average of
$`F(\operatorname{ofEnd}(g)) \cdot \chi^{-1}(\det g)` over the pointwise fixer of any hyperplane
{lean}`LinearMap.ker φ` ($`\varphi \ne 0`) vanishes. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup_eq_zero_of_isCuspidal
    {k V : Type*} [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0) (hdim : 2 ≤ Module.finrank k V)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) {F : HallAlgebra k} (hF : F.IsCuspidal) :
    𝔼 g : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        F (ofEnd (g.val : Module.End k V)) * χ⁻¹ (LinearMap.det (g.val : Module.End k V)) = 0 := by
  classical
  rw [expect_ofEnd_mul_inv_det_fixingSubgroup hφ χ F,
    mulAdjoint_of_isCuspidal hF one_ne_zero χ.detChar, smul_apply, one_apply, dim_ofEnd]
  have hker : Module.finrank k (LinearMap.ker φ) ≠ 0 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hφ
    omega
  simp [hker]

/-- If {lean}`g : ι → HallAlgebra k` is a family of cuspidal functions each orthogonal to
{lean}`χ.detChar` in rank $`1`, then the average of
$`\left(\prod_{i \in s} g(i)\right)(\operatorname{ofEnd}(u)) \cdot \chi^{-1}(\det u)` over the
pointwise fixer of any hyperplane {lean}`LinearMap.ker φ` ($`\varphi \ne 0`) vanishes. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup_multiset_prod_eq_zero
    {k ι V : Type*} [Field k] [Fintype k] [DecidableEq k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) {s : Multiset ι} {g : ι → HallAlgebra k}
    (hcusp : ∀ i ∈ s, (g i).IsCuspidal) (horth : ∀ i ∈ s, rankInner 1 χ.detChar (g i) = 0) :
    𝔼 u : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        (s.map g).prod (ofEnd (u.val : Module.End k V)) *
          χ⁻¹ (LinearMap.det (u.val : Module.End k V)) = 0 := by
  rw [expect_ofEnd_mul_inv_det_fixingSubgroup hφ χ (s.map g).prod,
    mulAdjoint_multiset_prod_eq_zero (isCuspidal_rankPart_one χ.detChar) one_ne_zero
      fun i hi ↦ ?_, zero_apply]
  rw [mulAdjoint_of_isCuspidal (hcusp i hi) one_ne_zero χ.detChar, horth i hi, zero_smul]

end TauCeti.HallAlgebra
