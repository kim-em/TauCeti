/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import TauCeti.NumberTheory.Padics.NormUnitPartCharacter
public import TauCeti.Order.Preorder.Finite
public import TauCeti.RingTheory.AlgebraicCharacter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights and twists of the locally analytic principal series of $`\operatorname{GL}_n`

Let $`L` be a finite extension of $`\mathbb{Q}_p` and $`E` a coefficient field receiving all
$`[L : \mathbb{Q}_p]` embeddings $`\sigma : L \to E`. Ding's description of the locally analytic
principal series of $`\operatorname{GL}_n(L)` attached to smooth characters $`\varphi = (\varphi_i)`
of $`L^x` and Hodge–Tate–Sen weights $`h = (h_{i,\sigma})` uses the following weights and characters
of the diagonal torus $`T(L) = (L^x)^n`, indexed here from $`0`:

* the shift $`\theta = (0, -1, \ldots, 1 - n)` ({forward}`TauCeti.weightShift`), and for a standard
  parabolic $`P` with Levi blocks of sizes $`n_1, \ldots, n_r` the shift $`\theta^P`, constant on
  each block and equal to $`-(n_1 + \cdots + n_{k-1})` on the $`k`-th one
  ({forward}`TauCeti.blockShift`); $`\theta^B = \theta`;
* the weight $`\lambda = h - \theta`, $`\lambda_{i,\sigma} = h_{i,\sigma} + i`
  ({forward}`TauCeti.shiftedWeight`), which is dominant exactly when $`h` is strictly dominant,
  since the weights are integers;
* the twist
  $`\eta = 1 \boxtimes |\cdot|_L \boxtimes \cdots \boxtimes |\cdot|_L^{n-1} = |\cdot|_L^{-1} \circ \theta`
  ({forward}`TauCeti.principalSeriesTwist`), where $`|\cdot|_L = |N_{L/\mathbb{Q}_p}(\cdot)|_p` is
  {name}`TauCeti.normAbsCharacter`.

The algebraic character $`z^{\mu}` of $`T(L)` is the tuple of the algebraic characters
$`x \mapsto \prod_{\sigma} \sigma(x)^{\mu}_{i,\sigma}` of $`L^x`
({name}`TauCeti.algebraicCharacter`). The main result is the identity of characters of $`T(L)`

```
η z^λ = z^h (ε⁻¹ ∘ θ),       ε = N_{L/ℚ_p} · |·|_L,
```

({forward}`TauCeti.principalSeriesTwist_mul_algebraicCharacter_shiftedWeight`), which rewrites the
inducing character $`\varphi \eta z^\lambda` of the principal series in terms of the Hodge–Tate–Sen
weights $`h` and the cyclotomic character $`\varepsilon` ({name}`TauCeti.normUnitPartCharacter`). It
rests on the norm being the algebraic character with exponent $`1` at every embedding
({name}`TauCeti.algebraicCharacter_one`), which needs $`E` to receive all embeddings of $`L`. Its
coordinatewise form, $`(|\cdot|_L^{-1})^c z^{k - c} = z^k (\varepsilon^{-1})^c` for an integer $`c`
({forward}`TauCeti.inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub`), also gives the block
twists $`\varepsilon^{-1} \circ \theta^P`.

## References

* Y. Ding, _p-adic Hodge parameters in the crystabelline representations of $`\operatorname{GL}_n`_,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.1.1–3.1.2.
-/

public section

noncomputable section

namespace TauCeti

section Shift

variable {ι κ : Type*} [Fintype ι] [Preorder κ] [DecidableLT κ]

/-- The shift $`\theta^P` of a parabolic with blocks given by $`b : \iota \to \kappa`: its value at
{lean}`i` is minus the number of indices in blocks strictly before the block of {lean}`i`, the
strict rank {lean}`TauCeti.strictRank b i`. For the standard parabolic of $`\operatorname{GL}_n`
with Levi blocks of sizes $`n_1, \ldots, n_r`, read through the monotone block map, it is
$`-(n_1 + \cdots + n_{k-1})` on the $`k`-th block. -/
def blockShift (b : ι → κ) (i : ι) : ℤ :=
  -(strictRank b i : ℤ)

/-- The value of $`\theta^P` at {lean}`i` is minus the number of indices in earlier blocks. -/
theorem blockShift_apply (b : ι → κ) (i : ι) :
    blockShift b i = -(strictRank b i : ℤ) :=
  (rfl)

/-- $`\theta^P` is constant on each block. -/
theorem blockShift_eq_of_eq {b : ι → κ} {i j : ι} (h : b i = b j) :
    blockShift b i = blockShift b j := by
  simp only [blockShift_apply, strictRank_def, h]

/-- For a single block, the parabolic of $`G` itself, $`\theta^G = 0`. -/
@[simp]
theorem blockShift_of_subsingleton [Subsingleton κ] (b : ι → κ) : blockShift b = 0 := by
  ext i
  simp [blockShift_apply, strictRank_def, Subsingleton.elim (b _) (b i)]

end Shift

section WeightShift

variable {n : ℕ}

/-- Ding's shift $`\theta = (0, -1, \ldots, 1 - n)` for $`\operatorname{GL}_n`, indexed from $`0`:
$`\theta_i = -i`. -/
def weightShift (n : ℕ) (i : Fin n) : ℤ :=
  -(i : ℤ)

/-- $`\theta_i = -i`. -/
@[simp]
theorem weightShift_apply (i : Fin n) : weightShift n i = -(i : ℤ) :=
  (rfl)

/-- The shift $`\theta^B` of the Borel subgroup, whose blocks are the single positions, is
$`\theta`. -/
@[simp]
theorem blockShift_id : blockShift (id : Fin n → Fin n) = weightShift n := by
  ext i
  rw [blockShift_apply, weightShift_apply, strictRank_def]
  simp only [id_eq]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The entries of $`\theta` add up to $`-n(n-1)/2`. -/
theorem sum_weightShift (n : ℕ) : ∑ i, weightShift n i = -(n.choose 2 : ℤ) := by
  simp only [weightShift_apply, Finset.sum_neg_distrib, neg_inj]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (i : ℤ)) n, ← Nat.cast_sum, Finset.sum_range_id,
    Nat.choose_two_right]

end WeightShift

section ShiftedWeight

variable {n : ℕ} {ι : Type*}

/-- The weight $`\lambda = h - \theta` attached to the Hodge–Tate–Sen weights $`h = (h_{i,\sigma})`:
$`\lambda_{i,\sigma} = h_{i,\sigma} - \theta_i`, the highest weight of the algebraic representation
in the locally algebraic representation attached to {lean}`h`. -/
def shiftedWeight (h : Fin n → ι → ℤ) (i : Fin n) (σ : ι) : ℤ :=
  h i σ - weightShift n i

/-- $`\lambda_{i,\sigma} = h_{i,\sigma} + i`. -/
@[simp]
theorem shiftedWeight_apply (h : Fin n → ι → ℤ) (i : Fin n) (σ : ι) :
    shiftedWeight h i σ = h i σ + i := by
  rw [shiftedWeight, weightShift_apply, sub_neg_eq_add]

/-- *$`\lambda = h - \theta` is dominant exactly when {lean}`h` is strictly dominant.* At each
embedding {lean}`σ`, $`\lambda_{\cdot,\sigma}` is antitone if and only if $`h_{\cdot,\sigma}` is
strictly antitone: for integers, $`h_{i+1,\sigma} < h_{i,\sigma}` means
$`h_{i+1,\sigma} + (i + 1) \le h_{i,\sigma} + i`. Read backwards, $`h = \lambda + \theta` is the
sequence
{name (scope := "TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight")}`TauCeti.DominantWeight.rhoShift`
of the dominant weight $`\lambda`. -/
theorem antitone_shiftedWeight_iff {h : Fin n → ι → ℤ} {σ : ι} :
    Antitone (fun i ↦ shiftedWeight h i σ) ↔ StrictAnti fun i ↦ h i σ := by
  rcases n with _ | n
  · exact ⟨fun _ i ↦ i.elim0, fun _ i ↦ i.elim0⟩
  rw [Fin.antitone_iff_succ_le, Fin.strictAnti_iff_succ_lt]
  refine forall_congr' fun i ↦ ?_
  simp only [shiftedWeight_apply, Fin.val_succ, Fin.val_castSucc]
  push_cast
  omega

/-- At each embedding the entries of $`\lambda = h - \theta` add up to those of {lean}`h` plus
$`n(n-1)/2`. -/
theorem sum_shiftedWeight (h : Fin n → ι → ℤ) (σ : ι) :
    ∑ i, shiftedWeight h i σ = ∑ i, h i σ + (n.choose 2 : ℤ) := by
  simp only [shiftedWeight, Finset.sum_sub_distrib, sum_weightShift, sub_neg_eq_add]

end ShiftedWeight

section Twist

variable (p : ℕ) [Fact p.Prime] (L E : Type*) [Ring L] [Algebra ℚ_[p] L] [CommRing E]
  [Algebra ℚ_[p] E]

/-- The twist $`\eta = 1 \boxtimes |\cdot|_L \boxtimes \cdots \boxtimes |\cdot|_L^{n-1}` of the
diagonal torus of $`\operatorname{GL}_n(L)`, indexed from $`0`, with
$`|\cdot|_L = |N_{L/\mathbb{Q}_p}(\cdot)|_p`. It is $`|\cdot|_L^{-1} \circ \theta`
({forward}`TauCeti.principalSeriesTwist_eq_zpow_weightShift`). -/
def principalSeriesTwist (n : ℕ) (i : Fin n) : Lˣ →* Eˣ :=
  normAbsCharacter p L E ^ (i : ℕ)

variable {p L E}

/-- $`\eta_i = |\cdot|_L^i`. -/
@[simp]
theorem principalSeriesTwist_apply {n : ℕ} (i : Fin n) :
    principalSeriesTwist p L E n i = normAbsCharacter p L E ^ (i : ℕ) :=
  (rfl)

/-- $`\eta = |\cdot|_L^{-1} \circ \theta`: $`\eta_i = (|\cdot|_L^{-1})^{\theta_i}`. -/
theorem principalSeriesTwist_eq_zpow_weightShift {n : ℕ} (i : Fin n) :
    principalSeriesTwist p L E n i = (normAbsCharacter p L E)⁻¹ ^ weightShift n i := by
  refine MonoidHom.ext fun x ↦ ?_
  simp [principalSeriesTwist_apply]

end Twist

section Characters

variable {p : ℕ} [Fact p.Prime] {L E : Type*} [Field L] [Algebra ℚ_[p] L] [Field E]
  [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] L] [Fintype (L →ₐ[ℚ_[p]] E)]

/-- *The norm twist of an algebraic character.* If {lean}`E` receives all $`[L : \mathbb{Q}_p]`
embeddings of {lean}`L`, then for exponents {lean}`k` and an integer {lean}`c`,
$`(|\cdot|_L^{-1})^c z^{k - c} = z^k (\varepsilon^{-1})^c`, where
$`\varepsilon = N_{L/\mathbb{Q}_p} \cdot |\cdot|_L`: the norm is the algebraic character with every
exponent $`1`. -/
theorem inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub
    (hE : Fintype.card (L →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] L)
    (k : (L →ₐ[ℚ_[p]] E) → ℤ) (c : ℤ) :
    (normAbsCharacter p L E)⁻¹ ^ c * algebraicCharacter ℚ_[p] L E (fun σ ↦ k σ - c) =
      algebraicCharacter ℚ_[p] L E k * (normUnitPartCharacter p L E)⁻¹ ^ c := by
  rw [normUnitPartCharacter_eq_mul_normAbsCharacter, ← algebraicCharacter_one hE]
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  simp [algebraicCharacter_apply, zpow_sub, mul_zpow, Finset.prod_mul_distrib, Finset.prod_zpow]
  ring

/-- *$`\eta z^\lambda = z^h (\varepsilon^{-1} \circ \theta)`.* If {lean}`E` receives all
$`[L : \mathbb{Q}_p]` embeddings of {lean}`L`, then for Hodge–Tate–Sen weights {lean}`h` and
$`\lambda = h - \theta`, the characters $`\eta z^\lambda` and $`z^h (\varepsilon^{-1} \circ \theta)`
of the diagonal torus of $`\operatorname{GL}_n(L)` agree at every coordinate {lean}`i`:
$`\eta_i z^{\lambda_i} = z^{h_i} (\varepsilon^{-1})^{\theta_i}`, with
$`\varepsilon = N_{L/\mathbb{Q}_p} \cdot |\cdot|_L`. -/
theorem principalSeriesTwist_mul_algebraicCharacter_shiftedWeight
    (hE : Fintype.card (L →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] L) {n : ℕ}
    (h : Fin n → (L →ₐ[ℚ_[p]] E) → ℤ) (i : Fin n) :
    principalSeriesTwist p L E n i * algebraicCharacter ℚ_[p] L E (shiftedWeight h i) =
      algebraicCharacter ℚ_[p] L E (h i) * (normUnitPartCharacter p L E)⁻¹ ^ weightShift n i := by
  rw [principalSeriesTwist_eq_zpow_weightShift]
  exact inv_normAbsCharacter_zpow_mul_algebraicCharacter_sub hE (h i) (weightShift n i)

end Characters

end TauCeti
