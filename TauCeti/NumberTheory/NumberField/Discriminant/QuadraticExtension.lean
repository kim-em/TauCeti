/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.NumberField.Discriminant.Tower
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative different and discriminant of quadratic extensions

For a quadratic extension $`L / K` of number fields and any $`K`-automorphism $`\sigma`, a
$`K`-algebra isomorphism from $`L` to $`L`, with induced automorphism $`\sigma_{\mathcal{O}} =`
{name}`NumberField.RingOfIntegers.mapAlgEquiv` applied to $`\sigma` on $`\mathcal{O} L`, every
$`y : \mathcal{O} L` satisfies
$`y - \sigma_{\mathcal{O}}(y) \in \operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(L))`.
For $`\sigma = 1` this is trivial; for $`\sigma \ne 1`, the trace-dual argument expresses
$`(y - \sigma(y)) \cdot x` as
$`\operatorname{Tr}_{L/K}(x \cdot y) - \sigma(y) \cdot \operatorname{Tr}_{L/K}(x)` for $`x` in the
trace dual of $`\mathcal{O} L` over $`\mathcal{O} K`, which is integral over $`\mathbb{Z}`.
Consequently, if $`y - \sigma_{\mathcal{O}}(y)` is a unit — in particular, if $`\mathcal{O} L`
contains a unit $`i` with $`\sigma_{\mathcal{O}}(i) = -i` and an element $`\beta` with
$`\beta + \sigma_{\mathcal{O}}(\beta) = 1` — then
$`\operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(L)) = \top`. In that case, the
discriminant tower formula gives $`|\operatorname{discr}(L)| = \operatorname{discr}(K)^2`.

## Main results

* {forward}`NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal`: for a quadratic
  extension $`L / K` of number fields and $`\sigma`, a $`K`-algebra isomorphism from $`L` to $`L`,,
  $`y - \operatorname{mapAlgEquiv}(\sigma, y) \in \operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(L))`.
* {forward}`TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv` and
  {forward}`TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one`: unit and trace-one
  criteria for $`\operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(L)) = \top`.
* {forward}`TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top`: if
  $`\operatorname{differentIdeal}(\mathcal{O}(K), \mathcal{O}(L)) = \top` for a quadratic extension
  $`L / K`, then $`|\operatorname{discr}(L)| = \operatorname{discr}(K)^2`.

## Provenance

The trace-dual argument and the unit, trace-one, and discriminant-square results are adapted and
factored from the source's lemma that the different ideal is trivial when some integer plus its
complex conjugate equals one, and the source's lemma expressing the absolute discriminant as the
square of the discriminant of the maximal real subfield in
[grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
(lines 135–193,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized here from CM fields to quadratic extensions of number fields.
-/

public section

open scoped NumberField

open Algebra Submodule

section QuadraticExtension

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra.IsQuadraticExtension K L]

/-- For a quadratic extension $`L / K` of number fields and a {lean}`K`-automorphism
{lean}`σ : L ≃ₐ[K] L`, the difference $`y - \operatorname{mapAlgEquiv}(\sigma, y)` lies in
{lean}`differentIdeal (𝓞 K) (𝓞 L)` for every {lean}`y : 𝓞 L`. -/
theorem NumberField.RingOfIntegers.sub_mapAlgEquiv_mem_differentIdeal (σ : L ≃ₐ[K] L) (y : 𝓞 L) :
    y - NumberField.RingOfIntegers.mapAlgEquiv σ y ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  by_cases hσ : σ = 1
  · subst hσ
    rw [NumberField.RingOfIntegers.mapAlgEquiv_one_apply, sub_self]
    exact zero_mem _
  refine (TauCeti.mem_differentIdeal_iff_forall_mem_traceDual (K := K) (L := L)).mpr fun x hx ↦ ?_
  have h_trace (u : 𝓞 L) : IsIntegral ℤ (algebraMap K L (trace K L (x * u))) := by
    have hint : IsIntegral (𝓞 K) (trace K L (x * u)) := by
      simpa only [Algebra.traceForm_apply] using
        mem_traceDual_iff_isIntegral.mp hx u (mem_one.mpr ⟨u, rfl⟩)
    exact isIntegral_trans (A := 𝓞 K) _ hint.algebraMap
  have h_tr (z : L) : algebraMap K L (trace K L z) = z + σ z :=
    Algebra.IsQuadraticExtension.algebraMap_trace_eq_add K L hσ z
  have h_eq : x * algebraMap (𝓞 L) L (y - NumberField.RingOfIntegers.mapAlgEquiv σ y) =
      algebraMap K L (trace K L (x * y)) -
        ((NumberField.RingOfIntegers.mapAlgEquiv σ y : 𝓞 L) : L) *
          algebraMap K L (trace K L (x * (1 : 𝓞 L))) := by
    simp only [h_tr, map_mul, map_sub, map_one, mul_one,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.mapAlgEquiv_apply]
    ring
  have hint_prod : IsIntegral ℤ
      (x * algebraMap (𝓞 L) L (y - NumberField.RingOfIntegers.mapAlgEquiv σ y)) := by
    rw [h_eq]
    exact (h_trace y).sub
      ((NumberField.RingOfIntegers.mapAlgEquiv σ y).isIntegral_coe.mul (h_trace 1))
  exact mem_one.mpr ((IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).mp hint_prod)

/-- If $`y - \operatorname{mapAlgEquiv}(\sigma, y)` is a unit in {lean}`𝓞 L` for a
{lean}`K`-automorphism {lean}`σ` of a quadratic extension $`L / K` of number fields, then
{lean}`differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv {σ : L ≃ₐ[K] L}
    {y : 𝓞 L} (hy : IsUnit (y - NumberField.RingOfIntegers.mapAlgEquiv σ y)) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (y.sub_mapAlgEquiv_mem_differentIdeal σ) hy

/-- If {lean}`𝓞 L` contains a unit {lean}`i` with $`\operatorname{mapAlgEquiv}(\sigma, i) = -i` and
an element {lean}`β` with $`\beta + \operatorname{mapAlgEquiv}(\sigma, \beta) = 1` for a
{lean}`K`-automorphism {lean}`σ` of a quadratic extension $`L / K` of number fields, then
{lean}`differentIdeal (𝓞 K) (𝓞 L) = ⊤`. -/
theorem TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one {σ : L ≃ₐ[K] L}
    {i β : 𝓞 L} (hi : IsUnit i) (hi_conj : NumberField.RingOfIntegers.mapAlgEquiv σ i = -i)
    (hβ : β + NumberField.RingOfIntegers.mapAlgEquiv σ β = 1) :
    differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  refine TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv (σ := σ)
    (y := i * β) ?_
  have h_sub : i * β - NumberField.RingOfIntegers.mapAlgEquiv σ (i * β) = i := by
    rw [map_mul, hi_conj]
    linear_combination i * hβ
  rwa [h_sub]

/-- If a quadratic extension $`L / K` of number fields has trivial relative different, then the
absolute value of the discriminant of {lean}`L` equals the square of the discriminant of {lean}`K`.
-/
theorem TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 K) (𝓞 L) = ⊤) :
    |NumberField.discr L| = NumberField.discr K ^ 2 := by
  rw [TauCeti.NumberField.abs_discr_eq_abs_discr_pow_finrank_of_differentIdeal_eq_top hd,
    Algebra.IsQuadraticExtension.finrank_eq_two, sq_abs]

end QuadraticExtension
