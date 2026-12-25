/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.LinearAlgebra.Matrix.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal-power frames, entry bounds, and coordinate conjugation

This file develops the matrix algebra for diagonal-power factorizations
$`B Q = P \operatorname{diag}(t^{k(i)})` and
$`\operatorname{map}(U, \mathrm{fRK}) \cdot Y = \operatorname{map}(W, \mathrm{fRK}) \cdot \operatorname{diag}(d)`
arising in the construction of period matrices from Hodge frames:

- *Inversion and entry bounds*
  ({forward}`Matrix.GeneralLinearGroup.inv_mul_eq_mul_diagonal_neg_zpow`,
  {forward}`Matrix.apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow`,
  {forward}`Matrix.GeneralLinearGroup.inv_apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow`):
  inverting $`M Y = W \operatorname{diag}(t^{k(i)})` gives
  $`M^{-1} W = Y \operatorname{diag}(t^{-k(i)})`; when $`P` has entries in $`R`,
  $`Q \in \operatorname{GL}_{\iota}(R)`, $`t : K^x` lies in the image of $`R`, and $`s \le k i` for
  all $`i`, every entry of $`B` lies in $`R \cdot (t^s : K)`, and dually $`k i \le b` places every
  entry of $`M^{-1}` in $`R \cdot (t^{-b} : K)`.
- *Coordinatewise conjugation through a diagonal frame*
  ({forward}`Matrix.mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal`,
  {forward}`Matrix.dvd_mulVec_apply_of_mul_eq_mul_diagonal`): if
  $`U : \operatorname{Matrix}(\iota, \iota, R)` satisfies
  $`\operatorname{map}(U, \mathrm{fRK}) \cdot Y = \operatorname{map}(W, \mathrm{fRK}) \cdot \operatorname{diag}(d)`
  ($`W \in \operatorname{GL}_{\iota}(R)`, $`Y \in \operatorname{GL}_{\iota}(K)`, $`\mathrm{fRK}`, a
  ring homomorphism from $`R` to $`K`, injective) and $`v v' : \iota \to R` satisfy that each
  coordinate $`(Y^{-1} \mathbin{*_v} (\mathrm{fRK} \circ v'))(l)` equals
  $`\mathrm{fRK}(s(l)) \cdot (Y^{-1} \mathbin{*_v} (\mathrm{fRK} \circ v))(l)`, then
  $`(W \operatorname{diag}(s) W^{-1}) \mathbin{*_v} (U \mathbin{*_v} v) = U \mathbin{*_v} v'`,
  preserving entrywise divisibility by any $`e : R`.

## References

* Adapted and generalized from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis] (the source's
  lemma on membership in the Hodge filtration from a Hodge-matrix factorization, the source's chart
  lemma producing a power-scaled map from invariant columns, the source's chart lemma on the
  extension to the B-plus ring of a matrix-vector product through a Hodge frame, the source's chart
  lemma giving a scalar multiple of the extended matrix-vector product).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
-/

public section

namespace Matrix

/-- Inverting a diagonal-power factorization $`M Y = W \operatorname{diag}(t^{k(i)})` gives
$`M^{-1} W = Y \operatorname{diag}(t^{-k(i)})`. -/
theorem GeneralLinearGroup.inv_mul_eq_mul_diagonal_neg_zpow
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]
    {M : GeneralLinearGroup ι K} {W Y : Matrix ι ι K} {t : Kˣ} {k : ι → ℤ}
    (hM : M.val * Y = W * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    M⁻¹.val * W = Y * Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K) := by
  have hdiag : (Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *
      (Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) = 1 := by
    simp [Matrix.diagonal_mul_diagonal, ← Units.val_mul]
  have h1 := congrArg (fun X ↦ M⁻¹.val * X * Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) hM
  simpa [Matrix.mul_assoc, hdiag] using h1.symm

section DiagonalZPow

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [Semiring K]
  [Algebra R K]

/-- If $`B Q = P \operatorname{diag}(t^{k(i)})` over {lean}`K` with {lean}`P` over {lean}`R`,
$`Q \in \operatorname{GL}_{\iota}(R)`, $`t : K^x` in the image of {lean}`R`, and $`s \le k i` for
all {lean}`i`, then every entry of {lean}`B` lies in $`R \cdot (t^s : K)`. -/
theorem apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow
    {ρ : Type*} {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t)
    {B : Matrix ρ ι K} {P : Matrix ρ ι R} {Q : GeneralLinearGroup ι R} {k : ι → ℤ} {s : ℤ}
    (hk : ∀ i, s ≤ k i)
    (hB : B * Q.val.map (algebraMap R K) =
      P.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (i : ρ) (l : ι) :
    B i l ∈ Submodule.span R {((t ^ s : Kˣ) : K)} := by
  have hB' : B = P.map (algebraMap R K) * (Matrix.diagonal fun m ↦ ((t ^ k m : Kˣ) : K)) *
      Q⁻¹.val.map (algebraMap R K) := by
    simpa [Matrix.mul_assoc, ← Matrix.map_mul] using congrArg (· * Q⁻¹.val.map (algebraMap R K)) hB
  have htu : IsUnit (algebraMap R K t₀) := ht ▸ t.isUnit
  have hteq : t = htu.unit := Units.ext ht.symm
  refine Submodule.mem_span_singleton.mpr
    ⟨∑ m : ι, P i m * t₀ ^ (k m - s).toNat * Q⁻¹.val m l, ?_⟩
  rw [hB', Algebra.smul_def, map_sum, Finset.sum_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.map_apply, hteq,
    htu.val_unit_zpow_eq_mul_algebraMap_pow_of_le (hk m), map_mul]
  rw [mul_assoc, Algebra.commutes (Q⁻¹.val m l), ← mul_assoc,
    mul_assoc (algebraMap R K (P i m)), Algebra.commutes (t₀ ^ (k m - s).toNat)]

/-- If $`M Y = W \operatorname{diag}(t^{k(i)})` with $`M \in \operatorname{GL}_{\iota}(K)`,
$`W \in \operatorname{GL}_{\iota}(R)`, {lean}`Y` over {lean}`R`, $`t : K^x` in the image of
{lean}`R`, and {lean}`k i ≤ b` for all {lean}`i`, then every entry of $`M^{-1}` lies in
$`R \cdot (t^{-b} : K)`. -/
theorem GeneralLinearGroup.inv_apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow
    {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t)
    {M : GeneralLinearGroup ι K} {W : GeneralLinearGroup ι R} {Y : Matrix ι ι R}
    {k : ι → ℤ} {b : ℤ} (hk : ∀ i, k i ≤ b)
    (hM : M.val * Y.map (algebraMap R K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (i l : ι) :
    M⁻¹.val i l ∈ Submodule.span R {((t ^ (-b) : Kˣ) : K)} :=
  apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow ht (fun j ↦ neg_le_neg (hk j))
    (GeneralLinearGroup.inv_mul_eq_mul_diagonal_neg_zpow hM) i l

end DiagonalZPow

section DiagonalConjugation

open scoped Matrix

/-- If {lean}`U : Matrix ι ι R` satisfies
$`\operatorname{map}(U, \mathrm{fRK}) \cdot Y = \operatorname{map}(W, \mathrm{fRK}) \cdot \operatorname{diag}(d)`
with $`W \in \operatorname{GL}_{\iota}(R)`, $`Y \in \operatorname{GL}_{\iota}(K)`, and
{lean}`fRK : R →+* K` injective, and $`v v' : \iota \to R` satisfy that each coordinate
$`(Y^{-1} \mathbin{*_v} (\mathrm{fRK} \circ v'))(l)` equals
$`\mathrm{fRK}(s(l)) \cdot (Y^{-1} \mathbin{*_v} (\mathrm{fRK} \circ v))(l)`, then
$`(W \operatorname{diag}(s) W^{-1}) \mathbin{*_v} (U \mathbin{*_v} v) = U \mathbin{*_v} v'`. -/
theorem mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal
    {ι R K : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [CommSemiring K]
    {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι R} {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hU : U.map fRK * Y.val = W.val.map fRK * Matrix.diagonal d)
    {v v' s : ι → R}
    (hs : ∀ l : ι, (Y⁻¹.val *ᵥ (fRK ∘ v')) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ v)) l) :
    (W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (U *ᵥ v) = U *ᵥ v' := by
  have hU' : U.map fRK = W.val.map fRK * Matrix.diagonal d * Y⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * Y⁻¹.val) hU
  have hrows : Y⁻¹.val *ᵥ (fRK ∘ v') = Matrix.diagonal (fRK ∘ s) *ᵥ (Y⁻¹.val *ᵥ (fRK ∘ v)) :=
    funext fun l ↦ by simpa [Matrix.mulVec_diagonal] using hs l
  have hW : W⁻¹.val.map fRK * W.val.map fRK = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one fRK (map_zero fRK) (map_one fRK)]
  -- Cancel `W⁻¹ * W` and commute the two diagonal matrices over `K`.
  have hmat : (W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *
      (W.val.map fRK * Matrix.diagonal d * Y⁻¹.val) =
      W.val.map fRK * Matrix.diagonal d * (Matrix.diagonal (fRK ∘ s) * Y⁻¹.val) := by
    calc (W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *
          (W.val.map fRK * Matrix.diagonal d * Y⁻¹.val)
        = W.val.map fRK * Matrix.diagonal (fRK ∘ s) *
          ((W⁻¹.val.map fRK * W.val.map fRK) * Matrix.diagonal d * Y⁻¹.val) := by
            simp only [Matrix.mul_assoc]
      _ = W.val.map fRK * (Matrix.diagonal (fRK ∘ s) * Matrix.diagonal d) * Y⁻¹.val := by
            simp only [hW, Matrix.one_mul, Matrix.mul_assoc]
      _ = W.val.map fRK * Matrix.diagonal d * (Matrix.diagonal (fRK ∘ s) * Y⁻¹.val) := by
            rw [(Matrix.commute_diagonal (fRK ∘ s) d).eq]
            simp only [Matrix.mul_assoc]
  refine funext fun i ↦ hfRK ?_
  have hlhs : fRK (((W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (U *ᵥ v)) i) =
      ((W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *ᵥ
        (U.map fRK *ᵥ (fRK ∘ v))) i := by
    simp [Function.comp_def, Matrix.map_mul, Matrix.diagonal_map (map_zero fRK), fRK.map_mulVec]
  have hrhs : fRK ((U *ᵥ v') i) = (U.map fRK *ᵥ (fRK ∘ v')) i :=
    fRK.map_mulVec U v' i
  rw [hlhs, hrhs, hU', Matrix.mulVec_mulVec, hmat]
  simp only [← Matrix.mulVec_mulVec, hrows]

/-- Under the hypotheses of {name}`mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal`, any common
divisor $`e : R` of the entries of {lean}`U *ᵥ v` also divides every entry of {lean}`U *ᵥ v'`. -/
theorem dvd_mulVec_apply_of_mul_eq_mul_diagonal
    {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring K]
    {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι R} {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hU : U.map fRK * Y.val = W.val.map fRK * Matrix.diagonal d)
    {v v' s : ι → R}
    (hs : ∀ l : ι, (Y⁻¹.val *ᵥ (fRK ∘ v')) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ v)) l)
    {e : R} (hv : ∀ l : ι, e ∣ (U *ᵥ v) l) (i : ι) :
    e ∣ (U *ᵥ v') i :=
  congrFun (mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal hfRK hU hs) i ▸
    Matrix.dvd_mulVec_apply hv _ i

end DiagonalConjugation

end Matrix
