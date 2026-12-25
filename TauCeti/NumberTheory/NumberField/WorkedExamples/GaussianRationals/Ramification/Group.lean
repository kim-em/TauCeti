/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Ramification.Basic
public import TauCeti.RingTheory.Ideal.RamificationGroup
import TauCeti.RingTheory.Ideal.Inertia
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The dyadic ramification groups of $`\mathbb{Q}(i)`

For $`K` generated over $`\mathbb{Q}` by an algebraic integer $`\theta` with
$`\operatorname{minpoly}(\mathbb{Z}, \theta) = X^2 + 1`, let $`\mathfrak{p}` be the prime of
$`\mathcal{O} K` above $`2`, and let $`G_i` be its ramification groups in
$`\operatorname{Gal}(K/\mathbb{Q})`, the elements acting trivially on
$`\mathcal{O} K / \mathfrak{p}^{i + 1}`. This file computes the whole filtration:

$`G_0 = G_1 = \operatorname{Gal}(K/\mathbb{Q}) \cong \mathbb{Z}/2`, and $`G_i = 1` for $`i \ge 2`.

Every automorphism sends $`\theta` to a square root of $`-1`, so to $`\theta` or $`-\theta`
({name}`TauCeti.NumberField.smul_gen_eq_or_eq_neg`), and $`\mathcal{O} K = \mathbb{Z}[\theta]`, so
by Serre's criterion ({name}`TauCeti.Ideal.mem_inertia_iff_of_adjoin_singleton_eq_top`) an
automorphism $`\sigma` lies in $`G_i` exactly when
$`\sigma \theta - \theta \in \mathfrak{p}^{i + 1}`. For the conjugation
$`\sigma \theta - \theta = -2\theta` generates $`(2) = \mathfrak{p}^2`, which lies in
$`\mathfrak{p}^2` but not in $`\mathfrak{p}^3`.

The two nontrivial groups $`G_0` and $`G_1` contribute $`1` each to Hilbert's formula
$`v_{\mathfrak{p}}(\mathfrak{d}) = \sum_{i \ge 0} (\#G_i - 1)`, which gives back the different
exponent $`v_{\mathfrak{p}}(\mathfrak{d}) = 2`
({name}`TauCeti.NumberField.GaussianRationals.multiplicity_differentIdeal_eq_two`). The jump of the
filtration is at $`1`, not $`0`: the prime is wildly ramified, so $`G_1`, a $`2`-group, is not
trivial.

## Main results

* {forward}`TauCeti.NumberField.GaussianRationals.mem_ramificationGroup_iff`: $`\sigma \in G_i`
  exactly when $`\sigma = 1` or $`i \le 1`.
* {forward}`TauCeti.NumberField.GaussianRationals.ramificationGroup_eq_top` and
  {forward (full := TauCeti.NumberField.GaussianRationals.ramificationGroup_eq_bot)}`ramificationGroup_eq_bot`:
  $`G_i = \operatorname{Gal}(K/\mathbb{Q})` for $`i \le 1`, and $`G_i = 1` for $`i \ge 2`.
* {forward}`TauCeti.NumberField.GaussianRationals.card_ramificationGroup_eq_two_of_le_one`:
  $`\#G_0 = \#G_1 = 2`.
* {forward}`TauCeti.NumberField.GaussianRationals.finsum_card_ramificationGroup_sub_one_eq_two`: the
  sum $`\sum_{i \ge 0} (\#G_i - 1)` of Hilbert's formula equals $`2`, the known different exponent.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §1.
-/

public section

open Polynomial NumberField Ideal
open scoped NumberField

namespace TauCeti.NumberField.GaussianRationals

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 2 + 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
  (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] [𝔭.LiesOver (span {(2 : ℤ)})]

include hmin hgen

/-- $`2` lies in $`\mathfrak{p}^n` exactly when $`n \le 2`, since $`(2) = \mathfrak{p}^2`. -/
private theorem two_mem_pow_iff {n : ℕ} : (2 : 𝓞 K) ∈ 𝔭 ^ n ↔ n ≤ 2 := by
  have hsq : 𝔭 ^ 2 = span {2} := by
    rw [← map_span_two_eq_sq hmin hgen 𝔭, map_span, Set.image_singleton, map_ofNat]
  have h2 : (2 : 𝓞 K) ∈ 𝔭 ^ 2 := hsq ▸ mem_span_singleton_self 2
  have htwo : span {(2 : ℤ)} ≠ ⊥ := span_singleton_eq_bot.not.mpr two_ne_zero
  have h𝔭 : 𝔭 ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot htwo 𝔭
  refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_right h h2⟩
  by_contra hn
  have hle : 𝔭 ^ 2 ≤ 𝔭 ^ 3 := by
    rw [hsq, span_singleton_le_iff_mem]
    exact pow_le_pow_right (by omega) h
  exact (pow_succ_lt_pow h𝔭 2).not_ge hle

/-- *The dyadic ramification filtration of $`\mathbb{Q}(i)`.* An automorphism {lean}`σ` lies in the
{lean}`i`-th ramification group of the prime above $`2` exactly when $`\sigma = 1` or $`i \le 1`.

Use {tactic}`simp [mem_ramificationGroup_iff hmin hgen 𝔭]` to simplify membership. The generator
{lean}`θ` does not occur in the membership expression, so {tactic}`simp` cannot infer it to apply
this theorem as a global rule, regardless of priority. -/
theorem mem_ramificationGroup_iff {i : ℕ} {σ : K ≃ₐ[ℚ] K} :
    σ ∈ 𝔭.ramificationGroup (K ≃ₐ[ℚ] K) i ↔ σ = 1 ∨ i ≤ 1 := by
  -- Instance search does not find that the Galois action on `𝓞 K` commutes with `ℤ`.
  have : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun σ n x ↦ map_zsmul (DistribSMul.toAddMonoidHom (𝓞 K) σ) n x⟩
  rw [ramificationGroup_def,
    TauCeti.Ideal.mem_inertia_iff_of_adjoin_singleton_eq_top (R := ℤ) (adjoin_eq_top hmin hgen)]
  rcases smul_gen_eq_or_eq_neg (minpoly_eq_X_sq_sub_C hmin) σ with h | h
  · -- `σ` fixes the generator `θ` of `K`, so it is the identity
    have hθ : σ (θ : K) = θ := congrArg ((↑) : 𝓞 K → K) h
    have hσ : σ = 1 := AlgEquiv.ext <| AlgHom.congr_fun <|
      AlgHom.ext_of_adjoin_eq_top (φ₁ := σ.toAlgHom) (φ₂ := AlgHom.id ℚ K) hgen fun x hx ↦ by
        rw [Set.mem_singleton_iff.1 hx]
        exact hθ
    rw [h, sub_self]
    simp only [zero_mem, hσ, true_or]
  · -- `σ θ - θ = -2θ`, and `θ` is a unit, so this is a question about `2`
    have hσ : σ ≠ 1 := by
      rintro rfl
      have h2 : (2 : 𝓞 K) * θ = 0 := by linear_combination h - one_smul (K ≃ₐ[ℚ] K) θ
      exact (isUnit hmin).ne_zero ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hsub : -θ - θ = (-θ) * 2 := by ring
    rw [h, hsub, unit_mul_mem_iff_mem _ (isUnit hmin).neg,
      two_mem_pow_iff hmin hgen 𝔭]
    simp only [hσ, false_or]
    omega

/-- *The ramification groups $`G_0` and $`G_1` of the prime above $`2` are the whole Galois group
of $`\mathbb{Q}(i)`.* -/
theorem ramificationGroup_eq_top {i : ℕ} (hi : i ≤ 1) :
    𝔭.ramificationGroup (K ≃ₐ[ℚ] K) i = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (mem_ramificationGroup_iff hmin hgen 𝔭).2 (.inr hi)

/-- *The ramification groups $`G_i` of the prime above $`2` in $`\mathbb{Q}(i)` are trivial for
$`i \ge 2`.* -/
theorem ramificationGroup_eq_bot {i : ℕ} (hi : 2 ≤ i) :
    𝔭.ramificationGroup (K ≃ₐ[ℚ] K) i = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ hσ ↦
    ((mem_ramificationGroup_iff hmin hgen 𝔭).1 hσ).resolve_right (by omega)

/-- *$`G_0 = G_1 \cong \mathbb{Z}/2`*: the ramification groups $`G_0` and $`G_1` of the prime above
$`2` in $`\mathbb{Q}(i)` have order $`2`. -/
theorem card_ramificationGroup_eq_two_of_le_one {i : ℕ} (hi : i ≤ 1) :
    Nat.card (𝔭.ramificationGroup (K ≃ₐ[ℚ] K) i) = 2 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_eq_two hmin hgen⟩
  rw [ramificationGroup_eq_top hmin hgen 𝔭 hi, Subgroup.card_top, IsGalois.card_aut_eq_finrank,
    finrank_eq_two hmin hgen]

/-- *Hilbert's different formula, checked in $`\mathbb{Q}(i)`*: the sum
$`\sum_{i \ge 0} (\#G_i - 1)` over the ramification groups of the prime above $`2` is the different
exponent $`v_{\mathfrak{p}}(\mathfrak{d}) = 2`, as the general
{name (full := IsDedekindDomain.HeightOneSpectrum.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one)}`multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one`
predicts. -/
theorem finsum_card_ramificationGroup_sub_one_eq_two :
    ∑ᶠ i : ℕ, (Nat.card (𝔭.ramificationGroup (K ≃ₐ[ℚ] K) i) - 1) = 2 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_eq_two hmin hgen⟩
  have htwo : span {(2 : ℤ)} ≠ ⊥ := span_singleton_eq_bot.not.mpr two_ne_zero
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨𝔭, inferInstance, ne_bot_of_liesOver_of_ne_bot htwo 𝔭⟩
  have h := w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := ℚ)
  rw [differentIdeal_ringOfIntegers_rat_eq_int, multiplicity_differentIdeal_eq_two hmin hgen 𝔭]
    at h
  exact_mod_cast h.symm

end TauCeti.NumberField.GaussianRationals
