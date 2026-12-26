/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass.Card
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`w`-torsion of $`(\mathbb{A}_f/\hat{O})^n` is $`(R/w)^n`

Let $`R` be a Dedekind domain with fraction field $`K`, $`w` a finite place of $`K` and $`\pi \in K`
an element of $`w`-adic valuation $`\exp (-1)`. Write {forward_lean}`Ô` for the integral finite
adeles and $`T_n = (\mathbb{A}_f/\hat{O})^n`. The class $`t` of the finite adele supported at $`w`
with component $`\pi^{-1}` is killed exactly by $`w`
({forward}`IsDedekindDomain.FiniteAdeleRing.torsionOf_residueTorsionClass`), so the $`R`-linear map
$`R/w \to \mathbb{A}_f/\hat{O}` with value $`t` at $`1`
({name}`Ideal.quotientLinearMapEquivTorsionBySet`) induces, coordinatewise, an injective $`R`-linear
map $`\rho : (R/w)^n \to T_n` ({forward}`IsDedekindDomain.FiniteAdeleRing.residueTorsionMap`). Its
value at the class of $`c \in R^n` is the class of the vector of finite adeles supported at $`w`
with components $`c(j) \cdot \pi^{-1}`.

An integral matrix $`g \in M_{m \times n}(\hat{O})` kills the class of that vector exactly when
$`g c` reduces to $`0` modulo $`w\hat{O}`, that is, when the reduction of $`g` modulo $`w` kills the
class of $`c`
({forward}`IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_single_mul_inv_eq_zero_iff`). Over the
ring of integers of a number field, the image of $`\rho` is the whole $`w`-torsion of $`T_n`, for
any index type $`n`: in one coordinate both have $`N(w)` elements
({name}`IsDedekindDomain.FiniteAdeleRing.natCard_torsionBySet_adeleQuotient_eq_absNorm`,
{forward}`IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap`).

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.residueTorsionMap`: the map
  $`(R/w)^n \to (\mathbb{A}_f/\hat{O})^n`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.single_mul_inv_mem_integralAdeles_iff`: for
  $`y \in \hat{O}`, the finite adele supported at $`w` with component $`y_w \pi^{-1}` is integral
  exactly when $`y \in w\hat{O}`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.residueTorsionMap_injective`: $`\rho` is injective.
* {forward}`IsDedekindDomain.FiniteAdeleRing.residueTorsionMap_mk`: $`\rho` at the class of
  $`c \in R^n`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_single_mul_inv_eq_zero_iff`: integral
  matrices kill $`\rho x` exactly when their reduction modulo $`w` kills $`x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap_le`: the image of $`\rho` is
  killed by $`w`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap`: over a number field, the
  image of $`\rho` is the $`w`-torsion of $`(\mathbb{A}_f/\hat{O})^n`.

## Provenance

Ported from https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; descends from
https://github.com/lsernau/grh-lean), file
[src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean][HeckeNeighbours]
([New.Variety.exists\_residue\_torsion\_emb][HeckeNeighbours-70]). The existential
statement there is split into a definition with the uniformiser as a parameter and separate
lemmas, and stated over any Dedekind domain except for the description of the image.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[HeckeNeighbours]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean
[HeckeNeighbours-70]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean#L70
-/

public section

open NumberField Submodule Ideal
open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {w : HeightOneSpectrum R}

/-- Let $`\pi \in K` have {lean}`w`-adic valuation $`\exp (-1)`. For an integral finite adele
{lean}`y`, the finite adele supported at {lean}`w` with component $`y_w \pi^{-1}` is integral
exactly when $`y \in w\hat{O}`. -/
theorem single_mul_inv_mem_integralAdeles_iff {π : K}
    (hπ : w.valuation K π = WithZero.exp (-1)) (y : integralAdeles R K) :
    single K w ((y : FiniteAdeleRing R K) w * (π : w.adicCompletion K)⁻¹) ∈ integralAdeles R K ↔
      y ∈ completedIdeal K w.asIdeal := by
  have hπ' : Valued.v (π : w.adicCompletion K) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have hπ0 : Valued.v (π : w.adicCompletion K) ≠ 0 := by simp [hπ']
  rw [mem_integralAdeles, single_mem_integralAdeles_iff,
    HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, ← div_eq_mul_inv,
    div_le_one₀ (pos_iff_ne_zero.mpr hπ0), hπ',
    mem_completedIdeal_iff_valued_le]

variable (w) in
/-- The class in $`\mathbb{A}_f/\hat{O}` of the finite adele supported at {lean}`w` with component
$`\pi^{-1}`. -/
noncomputable def residueTorsionClass (π : K) : AdeleQuotient R K :=
  Submodule.Quotient.mk (single K w (π : w.adicCompletion K)⁻¹)

variable (w) in
/-- {lean}`residueTorsionClass w π` is the class of the finite adele supported at {lean}`w` with
component $`\pi^{-1}`. -/
theorem residueTorsionClass_def (π : K) :
    residueTorsionClass w π = Submodule.Quotient.mk (single K w (π : w.adicCompletion K)⁻¹) :=
  (rfl)

/-- $`r \cdot [\pi^{-1}]_w` is the class of the finite adele supported at {lean}`w` with component
$`r \pi^{-1}`. -/
theorem smul_residueTorsionClass (π : K) (r : R) :
    r • residueTorsionClass w π =
      Submodule.Quotient.mk (single K w
        ((algebraMap R (integralAdeles R K) r : FiniteAdeleRing R K) w *
          (π : w.adicCompletion K)⁻¹)) := by
  rw [residueTorsionClass_def, ← Submodule.Quotient.mk_smul, mul_single, Subalgebra.coe_algebraMap,
    ← Algebra.smul_def]

/-- If $`\pi \in K` has {lean}`w`-adic valuation $`\exp (-1)`, then the class of the finite adele
supported at {lean}`w` with component $`\pi^{-1}` is killed exactly by {lean}`w`. -/
@[simp]
theorem torsionOf_residueTorsionClass {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    torsionOf R (AdeleQuotient R K) (residueTorsionClass w π) = w.asIdeal := by
  ext r
  rw [mem_torsionOf_iff, smul_residueTorsionClass, Submodule.Quotient.mk_eq_zero,
    Subalgebra.mem_toSubmodule, single_mul_inv_mem_integralAdeles_iff hπ,
    algebraMap_mem_completedIdeal_iff w.ne_bot]

/-- If $`\pi \in K` has {lean}`w`-adic valuation $`\exp (-1)`, then the class of the finite adele
supported at {lean}`w` with component $`\pi^{-1}` is killed by {lean}`w`. -/
theorem residueTorsionClass_mem_torsionBySet {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    residueTorsionClass w π ∈ torsionBySet R (AdeleQuotient R K) w.asIdeal :=
  (mem_torsionBySet_iff _ _).mpr fun a ↦
    (mem_torsionOf_iff _ _).mp ((torsionOf_residueTorsionClass hπ).ge a.property)

/-- The {lean}`R`-linear map $`R/w \to \mathbb{A}_f/\hat{O}` with value
{lean}`residueTorsionClass w π` at $`1` is injective, as the class is killed exactly by {lean}`w`.
-/
private theorem ker_quotientLinearMapEquivTorsionBySet_symm_residueTorsionClass {π : K}
    (hπ : w.valuation K π = WithZero.exp (-1)) :
    LinearMap.ker ((w.asIdeal.quotientLinearMapEquivTorsionBySet (AdeleQuotient R K)).symm
      ⟨residueTorsionClass w π, residueTorsionClass_mem_torsionBySet hπ⟩) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_ker, quotientLinearMapEquivTorsionBySet_symm_apply_mk, ← mem_torsionOf_iff,
    torsionOf_residueTorsionClass hπ] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

variable (n : Type*)

/-- For $`\pi \in K` of {lean}`w`-adic valuation $`\exp (-1)`, the {lean}`R`-linear map
$`(R/w)^n \to (\mathbb{A}_f/\hat{O})^n` sending the class of $`c \in R^n` to the class of the vector
of finite adeles supported at {lean}`w` with components $`c(j) \cdot \pi^{-1}`. -/
noncomputable def residueTorsionMap {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    (n → R ⧸ w.asIdeal) →ₗ[R] n → AdeleQuotient R K :=
  LinearMap.compLeft ((w.asIdeal.quotientLinearMapEquivTorsionBySet (AdeleQuotient R K)).symm
    ⟨residueTorsionClass w π, residueTorsionClass_mem_torsionBySet hπ⟩) n

variable {n}

/-- If the {lean}`j`-th coordinate of $`x \in (R/w)^n` is the class of $`r \in R`, then the
{lean}`j`-th coordinate of {name}`residueTorsionMap` at {lean}`x` is {lean}`r` times the class of
the finite adele supported at {lean}`w` with component $`\pi^{-1}`. -/
theorem residueTorsionMap_apply {π : K} (hπ : w.valuation K π = WithZero.exp (-1))
    {x : n → R ⧸ w.asIdeal} {j : n} {r : R} (hr : Ideal.Quotient.mk w.asIdeal r = x j) :
    residueTorsionMap n hπ x j = r • residueTorsionClass w π := by
  rw [residueTorsionMap, LinearMap.compLeft_apply, Function.comp_apply, ← hr,
    quotientLinearMapEquivTorsionBySet_symm_apply_mk]

/-- The value of {name}`residueTorsionMap` at the class of $`c \in R^n` is the class of the vector
of finite adeles supported at {lean}`w` with components $`c(j) \cdot \pi^{-1}`. -/
@[simp]
theorem residueTorsionMap_mk {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) (c : n → R) :
    residueTorsionMap n hπ (Ideal.Quotient.mk w.asIdeal ∘ c) =
      Submodule.Quotient.mk ∘ fun j ↦ single K w
        ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
          (π : w.adicCompletion K)⁻¹) := by
  ext j
  rw [residueTorsionMap_apply hπ (Function.comp_apply ..).symm, smul_residueTorsionClass,
    Function.comp_apply]

/-- {name}`residueTorsionMap` is injective. -/
theorem residueTorsionMap_injective {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    Function.Injective (residueTorsionMap n hπ) := by
  rw [← LinearMap.ker_eq_bot, residueTorsionMap, LinearMap.ker_compLeft,
    ker_quotientLinearMapEquivTorsionBySet_symm_residueTorsionClass hπ, pi_univ_bot]

/-- Let $`\pi \in K` have {lean}`w`-adic valuation $`\exp (-1)`. An integral matrix
$`g \in M_{m \times n}(\hat{O})` kills the class of the vector of finite adeles supported at
{lean}`w` with components $`c(j) \cdot \pi^{-1}`, the value of {name}`residueTorsionMap` at the
class of $`c \in R^n`, exactly when every coordinate of $`g c` lies in $`w\hat{O}`, that is, when
the reduction of {lean}`g` modulo {lean}`w` kills the class of {lean}`c`. -/
theorem mk_comp_mulVec_single_mul_inv_eq_zero_iff {m : Type*} [Fintype n] {π : K}
    (hπ : w.valuation K π = WithZero.exp (-1)) (g : Matrix m n (integralAdeles R K)) (c : n → R) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘
        (g.map (↑) *ᵥ fun j ↦ single K w
          ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
            (π : w.adicCompletion K)⁻¹)) = 0 ↔
      ∀ i, (g *ᵥ (algebraMap R (integralAdeles R K) ∘ c)) i ∈ completedIdeal K w.asIdeal := by
  rw [mk_comp_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← single_mul_inv_mem_integralAdeles_iff hπ]
  -- Both vectors are supported at `w`, where they agree.
  suffices h : (g.map (↑) *ᵥ fun j ↦ single K w
      ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
        (π : w.adicCompletion K)⁻¹)) i =
      single K w (((g *ᵥ (algebraMap R (integralAdeles R K) ∘ c)) i : FiniteAdeleRing R K) w *
        (π : w.adicCompletion K)⁻¹) by
    rw [h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
    ← mul_single, ← mul_assoc, ← map_sum (single K w), ← Finset.sum_mul]
  congr 2
  push_cast
  simp only [← proj_apply, map_sum, map_mul]

/-- The image of {name}`residueTorsionMap` is killed by {lean}`w`. -/
theorem range_residueTorsionMap_le {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    LinearMap.range (residueTorsionMap n hπ) ≤
      torsionBySet R (n → AdeleQuotient R K) w.asIdeal := by
  rintro _ ⟨x, rfl⟩
  rw [mem_torsionBySet_iff]
  rintro ⟨a, ha⟩
  dsimp only
  ext j
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x j)
  rw [Pi.smul_apply, Pi.zero_apply, residueTorsionMap_apply hπ hr, smul_smul,
    ← mem_torsionOf_iff, torsionOf_residueTorsionClass hπ]
  exact w.asIdeal.mul_mem_right r ha

/-- Over the ring of integers $`\mathcal{O}_E` of a number field {lean}`E`, for a finite place
{lean}`w` and $`\pi \in E` of {lean}`w`-adic valuation $`\exp (-1)`, the image of
{name}`residueTorsionMap` is the {lean}`w`-torsion of $`(\mathbb{A}_f/\hat{O})^n`. -/
theorem range_residueTorsionMap {E : Type*} [Field E] [NumberField E]
    {w : HeightOneSpectrum (𝓞 E)} {π : E} (hπ : w.valuation E π = WithZero.exp (-1)) :
    LinearMap.range (residueTorsionMap n hπ) =
      torsionBySet (𝓞 E) (n → AdeleQuotient (𝓞 E) E) w.asIdeal := by
  -- Both sides are products over `n`, so it suffices to treat one coordinate. The instances are
  -- given explicitly: instance search for `∀ i : n, Module (𝓞 E) (AdeleQuotient (𝓞 E) E)` does
  -- not succeed.
  rw [residueTorsionMap, LinearMap.range_compLeft, @torsionBySet_pi _ _ _
    (fun _ : n ↦ AdeleQuotient (𝓞 E) E) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)]
  congr 1
  funext
  -- One coordinate: the image is contained in the `w`-torsion and both have `N(w)` elements.
  have := finite_torsionBySet_adeleQuotient (E := E) w.ne_bot
  refine SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientLinearMapEquivTorsionBySet_symm_apply_mk]
    exact smul_mem _ r (residueTorsionClass_mem_torsionBySet hπ)
  · rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe, natCard_torsionBySet_adeleQuotient_eq_absNorm,
      Ideal.absNorm_apply, cardQuot_apply]
    exact (Nat.card_congr (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp
      (ker_quotientLinearMapEquivTorsionBySet_symm_residueTorsionClass hπ))).toEquiv).le

end IsDedekindDomain.FiniteAdeleRing
