/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Rename
import Mathlib.Data.Finsupp.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.MvPowerSeries.DiagonalSum
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.Topology.Algebra.Nonarchimedean.ZeroAtFilter
import scripts.DocRoles

set_option doc.verso true

/-!
# $`A\langle X, Y\rangle` modulo $`1 - XY`

Let $`A` be a nonarchimedean ring and write $`j_1, j_2 : A\langle Z\rangle \to A\langle X, Y\rangle`
for the maps of restricted power series sending $`Z` to $`X` and to $`Y`
({name}`TauCeti.Huber.weightedRename` along {name}`Fin.castSuccEmb` and {lean}`Fin.succEmb 1`). In
the proof of Lemma 8.33 Wedhorn considers the row

```
0 → A → A⟨ζ⟩ × A⟨η⟩ → A⟨ζ, ζ⁻¹⟩ → 0,        λ(g, h) = g(ζ) - h(ζ⁻¹),
```

and in (8.2.1) writes the ring of the overlap as
$`A\langle\zeta, \eta\rangle / (f - \zeta, 1 - \zeta\eta) = A\langle\zeta, \zeta^{-1}\rangle / (f - \zeta)`.
Read in $`A\langle\zeta, \zeta^{-1}\rangle = A\langle X, Y\rangle / (1 - XY)`, $`\lambda` is induced
by $`j_1 - j_2`, and the two facts about the row that the proof uses become statements about
$`A\langle X, Y\rangle`:

* $`A\langle\zeta, \zeta^{-1}\rangle = A\langle\zeta\rangle + \zeta^{-1} A\langle\zeta^{-1}\rangle`:
  every $`u \in A\langle X, Y\rangle` is $`j_1 a + Y \cdot j_2 b + (1 - XY) \cdot w` with $`a, b, w`
  restricted, when $`A` is complete and separated;
* $`\operatorname{im} \iota = \ker \lambda`: if $`j_1 a - j_2 b = (1 - XY) \cdot w` with $`w`
  restricted, then $`a` and $`b` are the same constant, when $`A` is separated.

In the second statement $`w` ranges over $`A\langle X, Y\rangle`, not over all of $`A[[X, Y]]`,
where $`1 - XY` is a unit.

The same decomposition, read on coefficients rather than in $`A\langle X, Y\rangle`, is
{name (scope := "TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Basic")}`TauCeti.Huber.twoSidedRestrictedSubmodule_eq_sup`
for two-sided restricted series.

## Main results

* {forward}`TauCeti.Huber.exists_eq_weightedRename_add_weightedX_mul_weightedRename_add_one_sub_mul`:
  the decomposition, hence the surjectivity of $`\lambda`.
* {forward}`TauCeti.Huber.exists_eq_weightedC_of_weightedRename_sub_weightedRename_eq_one_sub_mul`:
  the kernel of $`\lambda` is the image of $`A`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), (8.2.1) and the proof of
  Lemma 8.33, p. 84.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[37bbdaeb9][AINTLIB-37bbdae], the file LaurentCoverExact.lean in the directory
projects/AdicSpaces/Adic spaces, states both facts for its LaurentTateAlgebra, defined as
$`\operatorname{TateAlgebra}_2(A) / (XY - 1)`:
[ker\_lambdaMap\_le\_range\_iotaHom][AINTLIB-977] (the kernel, with the diagonal-constancy
argument used here) and [lambdaMap\_surjective][AINTLIB-1510] (the decomposition by diagonal
sums, in the variant $`j_1 a + j_2 b` with $`b` having zero constant term). The statements here are
about $`A\langle X, Y\rangle` itself rather than a quotient, over this repository's
{name}`TauCeti.Huber.weightedRestrictedSubring`, and the decomposition is stated in the variant
$`j_1 a + X_1 \cdot j_2 b + (1 - X_0X_1) w` with no condition on the constant term of $`b`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-977]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/LaurentCoverExact.lean#L977
[AINTLIB-1510]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/LaurentCoverExact.lean#L1510
-/

public section

open Filter Topology Finsupp MvPowerSeries

namespace TauCeti.Huber

variable {A : Type*} [CommRing A]

/-! ### Sums along a diagonal -/

section DiagonalSum

variable {σ : Type*}

end DiagonalSum

/-! ### Coefficients in two variables -/

/-- The multi-index of $`XY`. -/
private noncomputable abbrev diagStep : Fin 2 →₀ ℕ := single 0 1 + single 1 1

private theorem index_cases (ν : Fin 2 →₀ ℕ) :
    (∃ μ, ν = μ + diagStep) ∨ (∃ s : Fin 1 →₀ ℕ, ν = embDomain Fin.castSuccEmb s) ∨
      ∃ s : Fin 1 →₀ ℕ, ν = embDomain (Fin.succEmb 1) s + single 1 1 := by
  simp only [Finsupp.ext_iff, Fin.forall_fin_two]
  rcases ν 1 with _ | k
  · -- on the `X`-axis
    exact .inr (.inl ⟨single 0 (ν 0), by simp⟩)
  rcases ν 0 with _ | m
  · -- on the `Y`-axis, away from the origin
    exact .inr (.inr ⟨single 0 k, by simp⟩)
  · -- off both axes
    exact .inl ⟨single 0 m + single 1 k, by simp⟩

private theorem coeff_one_sub_X_mul_X_mul (w : MvPowerSeries (Fin 2) A) (ν : Fin 2 →₀ ℕ) :
    coeff ν ((1 - X 0 * X 1) * w) =
      coeff ν w - if diagStep ≤ ν then coeff (ν - diagStep) w else 0 := by
  simp [sub_mul, X_def, monomial_mul_monomial, coeff_monomial_mul]

private theorem coeff_X_one_mul_rename_succEmb_eq_zero (p : MvPowerSeries (Fin 1) A)
    {ν : Fin 2 →₀ ℕ} (hν : ν 0 ≠ 0) : coeff ν (X 1 * rename (Fin.succEmb 1) p) = 0 := by
  rw [X_def, coeff_monomial_mul, one_mul, ite_eq_right_iff]
  exact fun _ ↦ coeff_rename_eq_zero_of_apply_ne_zero (j := 0) _ p (by simp) (by simpa using hν)

private theorem coeff_add_single_X_one_mul (q : MvPowerSeries (Fin 2) A) (μ : Fin 2 →₀ ℕ) :
    coeff (μ + single 1 1) (X 1 * q) = coeff μ q := by
  rw [add_comm, X_def, coeff_add_monomial_mul, one_mul]

private theorem coeff_add_diagStep_one_sub_X_mul_X_mul (w : MvPowerSeries (Fin 2) A)
    (μ : Fin 2 →₀ ℕ) :
    coeff (μ + diagStep) ((1 - X 0 * X 1) * w) = coeff (μ + diagStep) w - coeff μ w := by
  rw [coeff_one_sub_X_mul_X_mul, ite_eq_left le_add_self, add_tsub_cancel_right]

private theorem coeff_one_sub_X_mul_X_mul_of_eq_zero (w : MvPowerSeries (Fin 2) A) {ν : Fin 2 →₀ ℕ}
    (hν : ν 0 = 0 ∨ ν 1 = 0) : coeff ν ((1 - X 0 * X 1) * w) = coeff ν w := by
  rw [coeff_one_sub_X_mul_X_mul, ite_eq_right, sub_zero]
  rcases hν with hν | hν <;> simp [Finsupp.le_def, Fin.forall_fin_two, hν]

/-! ### The two statements for power series -/

private theorem eq_rename_add_X_mul_rename_add_one_sub_mul_of_coeff_eq
    {u w : MvPowerSeries (Fin 2) A} {a b : MvPowerSeries (Fin 1) A} {S : (Fin 2 →₀ ℕ) → A}
    (hS : ∀ ν, S ν = coeff ν u + S (ν + diagStep))
    (ha : ∀ s, coeff s a = S (embDomain Fin.castSuccEmb s))
    (hb : ∀ s, coeff s b = S (embDomain (Fin.succEmb 1) s + single 1 1))
    (hw : ∀ ν, coeff ν w = -S (ν + diagStep)) :
    u = rename Fin.castSuccEmb a + X 1 * rename (Fin.succEmb 1) b + (1 - X 0 * X 1) * w := by
  ext ν
  rw [map_add, map_add]
  rcases index_cases ν with ⟨μ, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · -- off both axes, only `w` contributes
    rw [coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) (by simp),
      coeff_X_one_mul_rename_succEmb_eq_zero _ (by simp),
      coeff_add_diagStep_one_sub_X_mul_X_mul, hw, hw]
    linear_combination -hS (μ + diagStep)
  · -- on the `X`-axis, `a` and `w` contribute
    rw [coeff_embDomain_rename,
      X_dvd_iff.mp (dvd_mul_right _ _) _ (by simp [embDomain_of_notMem_range]),
      coeff_one_sub_X_mul_X_mul_of_eq_zero _ (.inr (by simp [embDomain_of_notMem_range])), ha, hw]
    linear_combination -hS (embDomain Fin.castSuccEmb s)
  · -- on the `Y`-axis away from the origin, `b` and `w` contribute
    rw [coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) (by simp),
      coeff_add_single_X_one_mul,
      coeff_embDomain_rename,
      coeff_one_sub_X_mul_X_mul_of_eq_zero _ (.inl (by simp [embDomain_of_notMem_range])), hb, hw]
    linear_combination -hS (embDomain (Fin.succEmb 1) s + single 1 1)

private theorem exists_eq_rename_add_X_mul_rename_add_one_sub_mul [UniformSpace A]
    [IsUniformAddGroup A] [NonarchimedeanAddGroup A] [CompleteSpace A] [T0Space A]
    {u : MvPowerSeries (Fin 2) A} (hu : Tendsto (coeff · u) cofinite (𝓝 0)) :
    ∃ a b : MvPowerSeries (Fin 1) A, ∃ w : MvPowerSeries (Fin 2) A,
      Tendsto (coeff · a) cofinite (𝓝 0) ∧ Tendsto (coeff · b) cofinite (𝓝 0) ∧
      Tendsto (coeff · w) cofinite (𝓝 0) ∧
      u = rename Fin.castSuccEmb a + X 1 * rename (Fin.succEmb 1) b + (1 - X 0 * X 1) * w := by
  -- `S ν` sums the coefficients of `u` along the diagonal ray from `ν`; `a` reads `S` on the
  -- `X`-axis, `b` on the `Y`-axis past the origin, and `-w` one diagonal step further on
  set S : (Fin 2 →₀ ℕ) → A := fun ν ↦ ∑' n : ℕ, coeff (ν + n • diagStep) u
  have hSt : Tendsto S cofinite (𝓝 0) := u.tendsto_tsum_coeff_add_nsmul hu diagStep
  exact ⟨fun s ↦ S (embDomain Fin.castSuccEmb s),
    fun s ↦ S (embDomain (Fin.succEmb 1) s + single 1 1), fun ν ↦ -S (ν + diagStep),
    hSt.comp (embDomain_injective _).tendsto_cofinite,
    hSt.comp ((add_left_injective _).comp (embDomain_injective _)).tendsto_cofinite,
    ZeroAtFilter.neg (hSt.comp (add_left_injective diagStep).tendsto_cofinite),
    eq_rename_add_X_mul_rename_add_one_sub_mul_of_coeff_eq (u.tsum_coeff_add_nsmul_eq hu (by simp))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

private theorem eq_zero_of_rename_sub_rename_eq_one_sub_mul [TopologicalSpace A] [T1Space A]
    {a b : MvPowerSeries (Fin 1) A} {w : MvPowerSeries (Fin 2) A}
    (hw : Tendsto (coeff · w) cofinite (𝓝 0))
    (h : rename Fin.castSuccEmb a - rename (Fin.succEmb 1) b = (1 - X 0 * X 1) * w) : w = 0 := by
  -- off both axes the series in `X` and in `Y` vanish, so the coefficients of `w` are constant
  -- along every diagonal
  have hstep : Function.Periodic (coeff · w) diagStep := fun μ ↦ sub_eq_zero.mp <| by
    rw [← coeff_add_diagStep_one_sub_X_mul_X_mul, ← h, map_sub,
      coeff_rename_eq_zero_of_apply_ne_zero (j := 1) _ _ (by simp) (by simp),
      coeff_rename_eq_zero_of_apply_ne_zero (j := 0) _ _ (by simp) (by simp),
      sub_zero]
  ext μ
  -- along the diagonal through `μ` they also tend to zero, so in the T1 space `A` they are zero
  simpa using tendsto_const_nhds_iff.mp
    ((w.tendsto_coeff_add_nsmul hw (by simp) μ).congr fun n ↦ hstep.nsmul n μ)

private theorem exists_eq_C_of_rename_sub_rename_eq_one_sub_mul [TopologicalSpace A] [T1Space A]
    {a b : MvPowerSeries (Fin 1) A} {w : MvPowerSeries (Fin 2) A}
    (hw : Tendsto (coeff · w) cofinite (𝓝 0))
    (h : rename Fin.castSuccEmb a - rename (Fin.succEmb 1) b = (1 - X 0 * X 1) * w) :
    ∃ c : A, a = C c ∧ b = C c := by
  -- `w = 0`, and a series in `X` that is also a series in `Y` is constant
  rw [eq_zero_of_rename_sub_rename_eq_one_sub_mul hw h, mul_zero, sub_eq_zero] at h
  exact ⟨_, eq_C_of_rename_eq_rename (by decide) h, right_eq_C_of_rename_eq_rename (by decide) h⟩

/-! ### The two statements in $`A\langle X, Y\rangle` -/

/-- *Every element of $`A\langle X, Y\rangle` is $`a(X) + Y \cdot b(Y)` modulo $`1 - XY`*, with
$`a, b \in A\langle Z\rangle` and the multiple of $`1 - XY` restricted, when {lean}`A` is complete
and separated. This is Wedhorn's
$`A\langle\zeta, \zeta^{-1}\rangle = A\langle\zeta\rangle + \zeta^{-1} A\langle\zeta^{-1}\rangle` in
the proof of Lemma 8.33, the surjectivity of $`\lambda`; its kernel is
{forward}`TauCeti.Huber.exists_eq_weightedC_of_weightedRename_sub_weightedRename_eq_one_sub_mul`. -/
theorem exists_eq_weightedRename_add_weightedX_mul_weightedRename_add_one_sub_mul [UniformSpace A]
    [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]
    (u : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    ∃ (a b : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight)
      (w : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight),
      u = weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
            (fun _ ↦ subset_rfl) a +
          weightedX _ isWeightFamily_one_weight 1 *
            weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
              (fun _ ↦ subset_rfl) b +
          (1 - weightedX _ isWeightFamily_one_weight 0 * weightedX _ isWeightFamily_one_weight 1) *
            w := by
  obtain ⟨a, b, w, ha, hb, hw, h⟩ := exists_eq_rename_add_X_mul_rename_add_one_sub_mul
    (isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp u.property))
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨w, ?_⟩, Subtype.ext <| by simpa using h⟩ <;>
    simpa [isWeightedRestricted_one_weight_iff]

/-- *A series in {name}`X` and a series in $`Y` that agree modulo $`1 - XY` in
$`A\langle X, Y\rangle` are the same constant*: if $`a(X) - b(Y) = (1 - XY) \cdot w` with
$`a, b \in A\langle Z\rangle` and $`w \in A\langle X, Y\rangle`, then $`a = b = c` for some
$`c \in A`, when {lean}`A` is separated. This is the inclusion
$`\ker \lambda \subseteq \operatorname{im} \iota` in the proof of Wedhorn's Lemma 8.33; the other
inclusion follows from {name}`TauCeti.Huber.weightedRename_weightedC`. -/
theorem exists_eq_weightedC_of_weightedRename_sub_weightedRename_eq_one_sub_mul [TopologicalSpace A]
    [NonarchimedeanRing A] [T0Space A]
    {a b : weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight}
    {w : weightedRestrictedSubring (fun _ : Fin 2 ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (h : weightedRename Fin.castSuccEmb isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) a -
        weightedRename (Fin.succEmb 1) isWeightFamily_one_weight isWeightFamily_one_weight
          (fun _ ↦ subset_rfl) b =
      (1 - weightedX _ isWeightFamily_one_weight 0 * weightedX _ isWeightFamily_one_weight 1) * w) :
    ∃ c : A, a = weightedC _ isWeightFamily_one_weight c ∧
      b = weightedC _ isWeightFamily_one_weight c := by
  obtain ⟨c, ha, hb⟩ := exists_eq_C_of_rename_sub_rename_eq_one_sub_mul (a := a) (b := b)
    (isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp w.property))
    (by simpa using congrArg Subtype.val h)
  exact ⟨c, Subtype.ext (by simp [ha]), Subtype.ext (by simp [hb])⟩

end TauCeti.Huber
