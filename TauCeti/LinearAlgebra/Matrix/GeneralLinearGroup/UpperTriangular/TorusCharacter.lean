/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Step
public import TauCeti.RingTheory.Valuation.Discrete.Order

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Modulus-normalized characters of the diagonal torus of $`\operatorname{GL}_m`

For a finite preordered index type $`m`, a commutative monoid $`G`, a commutative group $`A`, and a
base character $`\delta`, a monoid homomorphism from $`G` to $`A`, the equivalence
{forward}`TauCeti.normalizedTorusChar` $`\delta` from families $`m \to (G \to A)` of monoid
homomorphisms to monoid homomorphisms $`(m \to G) \to A` sends $`\theta` to
$`t \mapsto \prod_{i : m} \theta(i)(t(i)) \cdot \delta(t(i))^{\#\{j \mid i < j\}}`, matching the
upper-triangular modulus shift for pro-$`p` Iwahori exponents of $`\operatorname{GL}_m`.

## Main definitions

* {forward}`TauCeti.normalizedTorusChar`: an equivalence from $`m`-indexed families of monoid
  homomorphisms $`G \to A` to monoid homomorphisms $`(m \to G) \to A` twisted by
  $`i \mapsto \delta^{\#\{j \mid i < j\}}`.

## Main results

* {forward}`TauCeti.normalizedTorusChar_apply`, {forward}`TauCeti.normalizedTorusChar_mulSingle`,
  {forward}`TauCeti.normalizedTorusChar_symm_apply`,
  {forward}`TauCeti.normalizedTorusChar_mulSingle_fin`,
  {forward}`TauCeti.normalizedTorusChar_comp_perm`,
  {forward}`TauCeti.normalizedTorusChar_comp_swap`,
  {forward}`TauCeti.normalizedTorusChar_comp_swap_stepTorus`,
  {forward}`TauCeti.normalizedTorusChar_comp_swap_stepTorus_ne`,
  {forward}`TauCeti.normalizedTorusChar_stepTorus_comp_swap_ne`.
* {forward}`TauCeti.normalizedTorusChar_powChar_eq_prod_of_valuation_eq_one`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC): the source's torus character, its evaluation lemma on single-coordinate elements
([src/Lib/LocalGL/Iwahori/ParahoricStructure.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean))
and the source's lemma on composing the torus character with a swap
([src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/SortedExponents.lean)).
-/

public section

namespace TauCeti

open scoped Finset

section NormalizedTorusChar

variable {m G A : Type*} [Fintype m] [Preorder m] [DecidableEq m] [DecidableLT m]
  [CommMonoid G] [CommGroup A]

/-- Bijection from coordinate character families {lean}`m → G →* A` to characters of $`m \to G`,
twisted by $`i \mapsto \delta^{\#\{j \mid i < j\}}`. -/
def normalizedTorusChar (δ : G →* A) : (m → G →* A) ≃ ((m → G) →* A) :=
  (Equiv.mulRight fun i : m ↦ δ ^ #(Finset.univ.filter (i < ·))).trans
    (Pi.monoidHomMulEquiv (fun _ : m ↦ G) A).symm.toEquiv

@[simp]
theorem normalizedTorusChar_apply (δ : G →* A) (θ : m → G →* A) (t : m → G) :
    normalizedTorusChar δ θ t =
      ∏ i : m, θ i (t i) * δ (t i) ^ #(Finset.univ.filter (i < ·)) := by
  simp [normalizedTorusChar, Pi.monoidHomMulEquiv]

theorem normalizedTorusChar_mulSingle (δ : G →* A) (θ : m → G →* A) (i : m) (x : G) :
    normalizedTorusChar δ θ (Pi.mulSingle i x) = θ i x * δ x ^ #(Finset.univ.filter (i < ·)) := by
  rw [normalizedTorusChar_apply, Finset.prod_eq_single i]
  · simp
  · exact fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp]
theorem normalizedTorusChar_symm_apply (δ : G →* A) (ξ : (m → G) →* A) (i : m) (x : G) :
    (normalizedTorusChar δ).symm ξ i x =
      ξ (Pi.mulSingle i x) / δ x ^ #(Finset.univ.filter (i < ·)) := by
  simp [normalizedTorusChar, Pi.monoidHomMulEquiv, div_eq_mul_inv]

/-- Permuting {lean}`θ` by {lean}`σ : Equiv.Perm m` pulls back to {lean}`t ∘ σ.symm` up to the
modulus coboundary
{lean}`∏ a : m, δ (t a) ^ ((#(Finset.univ.filter (a < ·)) : ℤ) - #(Finset.univ.filter (σ a < ·)))`.
-/
theorem normalizedTorusChar_comp_perm (δ : G →* A) (θ : m → G →* A) (σ : Equiv.Perm m)
    (t : m → G) :
    normalizedTorusChar δ (θ ∘ σ) t =
      normalizedTorusChar δ θ (t ∘ σ.symm) *
        ∏ a : m,
          δ (t a) ^ ((#(Finset.univ.filter (a < ·)) : ℤ) - #(Finset.univ.filter (σ a < ·))) := by
  rw [normalizedTorusChar_apply, normalizedTorusChar_apply,
    ← Equiv.prod_comp σ fun b ↦
      θ b ((t ∘ σ.symm) b) * δ ((t ∘ σ.symm) b) ^ #(Finset.univ.filter (b < ·)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply, mul_assoc, ← zpow_natCast, ← zpow_add]
  congr 2; omega

end NormalizedTorusChar

section AdjacentSwap

variable {m G A : Type*} [Fintype m] [LinearOrder m] [CommMonoid G] [CommGroup A]

/-- Swapping two adjacent indices {lean}`i ⋖ j` in a finite linear order {lean}`m` swaps the
corresponding entries of {lean}`t` in {name}`normalizedTorusChar` up to the ratio
{lean}`δ (t i) / δ (t j)`. -/
theorem normalizedTorusChar_comp_swap (δ : G →* A) (θ : m → G →* A) {i j : m} (hcov : i ⋖ j)
    (t : m → G) :
    normalizedTorusChar δ (θ ∘ Equiv.swap i j) t =
      normalizedTorusChar δ θ (t ∘ Equiv.swap i j) * (δ (t i) / δ (t j)) := by
  have hfilter : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hix ↦ eq_or_lt_of_le' (hcov.ge_of_gt hix),
      fun h ↦ h.elim (fun hxj ↦ hxj ▸ hcov.lt) hcov.lt.trans⟩
  have hcard : #(Finset.univ.filter (i < ·)) = #(Finset.univ.filter (j < ·)) + 1 := by
    rw [hfilter, Finset.card_insert_of_notMem (by simp)]
  rw [normalizedTorusChar_comp_perm, Equiv.symm_swap, Finset.prod_eq_mul i j hcov.ne]
  · simp [hcard, div_eq_mul_inv]
  · exact fun a _ ⟨hai, haj⟩ ↦ by simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Evaluating {lean}`normalizedTorusChar δ (θ ∘ Equiv.swap i j)` at {lean}`stepTorus ϖ j` for a
covering pair {lean}`i ⋖ j` multiplies {lean}`normalizedTorusChar δ θ (stepTorus ϖ j)` by
{lean}`θ j ϖ / θ i ϖ` (written fraction-free). -/
theorem normalizedTorusChar_comp_swap_stepTorus {m G A : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommGroup A] (δ : G →* A) (θ : m → G →* A) {i j : m} (hcov : i ⋖ j) (ϖ : G) :
    normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) * θ i ϖ =
      normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ := by
  have hw_swap : stepTorus ϖ j ∘ Equiv.swap i j =
      stepTorus ϖ j * Pi.mulSingle j ϖ * Pi.mulSingle i ϖ⁻¹ := by
    ext a
    simp only [Function.comp_apply, Pi.mul_apply, stepTorus_apply, Pi.mulSingle_apply]
    by_cases hai : a = i
    · subst hai; simp [hcov.lt, hcov.ne]
    · by_cases haj : a = j
      · subst haj; simp [hcov.lt, hcov.ne']
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]; simp [hai, haj]
  have hcard : #(Finset.univ.filter (i < ·)) = #(Finset.univ.filter (j < ·)) + 1 := by
    have hf : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (hcov.ge_of_gt h).eq_or_lt.imp Eq.symm id,
        fun h ↦ h.elim (· ▸ hcov.lt) (hcov.lt.trans ·)⟩
    rw [hf, Finset.card_insert_of_notMem (by simp)]
  rw [normalizedTorusChar_comp_swap δ θ hcov, stepTorus_of_lt _ hcov.lt,
    stepTorus_of_not_lt _ (lt_irrefl j), map_one, div_one, hw_swap, map_mul, map_mul,
    normalizedTorusChar_mulSingle, normalizedTorusChar_mulSingle, hcard]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow, map_inv, pow_succ, smul_neg]
  abel

private theorem normalizedTorusChar_comp_swap_stepTorus_ne_mul {m G R : Type*} [Fintype m]
    [LinearOrder m] [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m}
    (hcov : i ⋖ j) (ϖ : G) {c : R} (hne : (θ i ϖ : R) * c ≠ θ j ϖ) :
    (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) ≠
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * c := by
  intro heq
  have hmul : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) * (θ i ϖ : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (θ j ϖ : R) := by
    exact_mod_cast congrArg Units.val (normalizedTorusChar_comp_swap_stepTorus δ θ hcov ϖ)
  rw [heq] at hmul
  have h0 : (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * ((θ i ϖ : R) * c - θ j ϖ) = 0 := by
    linear_combination hmul
  exact hne (sub_eq_zero.mp
    ((normalizedTorusChar δ θ (stepTorus ϖ j)).isUnit.mul_right_eq_zero.mp h0))

/-- If {lean}`(θ i ϖ : R) ≠ θ j ϖ` for a covering pair {lean}`i ⋖ j`, then the swapped normalized
torus character differs from the original one at {lean}`stepTorus ϖ j`. -/
theorem normalizedTorusChar_comp_swap_stepTorus_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j) (ϖ : G)
    (hne : (θ i ϖ : R) ≠ θ j ϖ) :
    (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  simpa only [mul_one] using
    normalizedTorusChar_comp_swap_stepTorus_ne_mul δ θ hcov ϖ (c := 1) (by simpa only [mul_one])

/-- If {lean}`q * (δ ϖ : R) = 1` and {lean}`(θ i ϖ : R) ≠ q * θ j ϖ` for a covering pair
{lean}`i ⋖ j`, then {lean}`normalizedTorusChar δ θ` takes distinct values at
$`\operatorname{stepTorus}(\varpi, j) \circ \operatorname{swap}(i, j)` and {lean}`stepTorus ϖ j`. -/
theorem normalizedTorusChar_stepTorus_comp_swap_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j)
    (ϖ : G) (q : R) (hδ : q * (δ ϖ : R) = 1) (hne : (θ i ϖ : R) ≠ q * θ j ϖ) :
    (normalizedTorusChar δ θ (stepTorus ϖ j ∘ Equiv.swap i j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  intro heq
  have h1 : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (δ ϖ : R) := by
    have h := congrArg Units.val (normalizedTorusChar_comp_swap δ θ hcov (stepTorus ϖ j))
    simpa only [stepTorus_of_lt _ hcov.lt, stepTorus_of_not_lt _ (lt_irrefl j), map_one, div_one,
      Units.val_mul, heq] using h
  refine normalizedTorusChar_comp_swap_stepTorus_ne_mul δ θ hcov ϖ (c := (δ ϖ : R)) (fun h2 ↦ ?_) h1
  exact hne (by linear_combination congrArg (q * ·) h2 - (θ i ϖ : R) * hδ)

/-- On {lean}`Fin N`, the modulus exponent {lean}`#(Finset.univ.filter (i < ·))` at index {lean}`i`
is {lean}`i.rev.val`. -/
theorem normalizedTorusChar_mulSingle_fin {N : ℕ} (δ : G →* A) (θ : Fin N → G →* A)
    (i : Fin N) (x : G) :
    normalizedTorusChar δ θ (Pi.mulSingle i x) = θ i x * δ x ^ i.rev.val := by
  have hcard : #(Finset.univ.filter (i < ·)) = i.rev.val := by
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi, Fin.val_rev]; omega
  rw [normalizedTorusChar_mulSingle, hcard]

end AdjacentSwap

/-- On a tuple $`t : m \to R^x` of valuation-$`1` units, the modulus twist drops out. -/
theorem normalizedTorusChar_powChar_eq_prod_of_valuation_eq_one {m R A : Type*}
    [Fintype m] [Preorder m] [DecidableEq m] [DecidableLT m] [CommRing R] [CommGroup A]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (u : A) (θ : m → Rˣ →* A) {t : m → Rˣ}
    (ht : ∀ i : m, v (t i : R) = 1) :
    normalizedTorusChar (v.powChar u) θ t = ∏ i : m, θ i (t i) := by
  simp [ht]

end TauCeti
