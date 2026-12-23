/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.HilbertBasis
public import TauCeti.Analysis.Fredholm.Pow
public import TauCeti.Data.Nat.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Fredholm indices of Toeplitz operators with monomial symbols

For $`m \ge 0`, the Toeplitz operator $`T_{e_m}` of the Fourier monomial $`e_m = \exp(2\pi i m t)`
is multiplication by $`e_m`, an isometry of Hardy space, and it is the $`m`th power of the forward
shift $`S = T_{e_1}` ({name}`TauCeti.toeplitz_fourierLp_natCast`).

The range of $`S` is the orthogonal complement of the constant function $`e_0`: a Hardy function
$`g` with $`\hat{g}(0) = 0` is $`S (e_{-1} g)`. Since $`S` is an isometry, it is an injective
Fredholm operator with one-dimensional cokernel, so its index is $`-1`. Both facts are the case
{forward_lean}`f = Nat.succ` of the shifts $`b(i) \mapsto c(f(i))` along Hilbert bases in
{module}`TauCeti.Analysis.Fredholm.HilbertBasis`. Taking powers, and adjoints through
$`T_{e_{-m}} = T_{e_m}^\dagger`, the Toeplitz operator of every Fourier monomial is Fredholm with

$`\operatorname{index}(T_{e_k}) = -k` for every $`k : \mathbb{Z}`.

These monomials are the models for the index theorem
$`\operatorname{index}(T_a) = -\operatorname{wind}(a, 0)` for continuous nowhere-vanishing symbols
$`a`, and they fix its sign: a symbol of winding number $`k` is homotopic, through nowhere-vanishing
symbols, to $`e_k`.

## Main results

* {forward}`TauCeti.range_toeplitz_fourierLp_one`: the range of the forward shift is
  $`(\mathbb{C} \cdot e_0)^\perp`.
* {forward}`TauCeti.isFredholm_toeplitz_fourierLp`: $`T_{e_k}` is a Fredholm operator for every
  $`k : \mathbb{Z}`.
* {forward}`TauCeti.index_toeplitz_fourierLp`: $`\operatorname{index}(T_{e_k}) = -k`.

## References

* J. B. Conway, _A Course in Functional Analysis_, second edition, for the forward shift on
  Hardy space.
* E. Park, _Toeplitz operators_, for the index of Toeplitz operators with continuous symbols.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-- The range of the forward shift $`S = T_{e_1}` is the orthogonal complement of the constant
function $`e_0`: the Hardy functions with vanishing zeroth Fourier coefficient. -/
theorem range_toeplitz_fourierLp_one :
    LinearMap.range (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) : HardySpace →ₗ[ℂ] HardySpace) =
      (ℂ ∙ hardyBasis 0)ᗮ := by
  ext g
  rw [LinearMap.mem_range, Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← HilbertBasis.repr_apply_apply, hardyBasis_repr, Nat.cast_zero]
  constructor
  · rintro ⟨f, rfl⟩
    rw [ContinuousLinearMap.coe_coe, coe_toeplitz_fourierLp_one_apply,
      fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero f (by norm_num)
  · intro hg
    -- The preimage is `e_{-1} g`, which lies in Hardy space because `ĝ(0) = 0`.
    have hmem : (AddCircle.fourierLp (T := 1) ∞ (-1) • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
        1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmodule := by
      rw [mem_hardySubmodule_iff]
      intro n hn
      rw [fourierCoeff_fourierLp_smul]
      rcases (by omega : n - -1 < 0 ∨ n - -1 = 0) with h | h
      · exact HardySpace.fourierCoeff_eq_zero g h
      · rw [h, hg]
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [ContinuousLinearMap.coe_coe, coe_toeplitz_fourierLp_one_apply,
      fourierLp_smul_fourierLp_smul, add_neg_cancel, fourierLp_zero_smul]

/-- The forward shift $`S = T_{e_1}` is the isometry sending {name}`hardyBasis` $`n` to
{name}`hardyBasis` $`(n + 1)` along the Hilbert basis of Hardy space. -/
private theorem toeplitz_fourierLp_one_eq_linearIsometryOfOrthonormal :
    toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) = (hardyBasis.linearIsometryOfOrthonormal
      (hardyBasis.orthonormal.comp Nat.succ Nat.succ_injective)).toContinuousLinearMap :=
  hardyBasis.eq_linearIsometryOfOrthonormal _ toeplitz_fourierLp_one_hardyBasis

/-- The forward shift $`S = T_{e_1}` on Hardy space is a Fredholm operator. -/
private theorem isFredholm_toeplitz_fourierLp_one :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).IsFredholm := by
  rw [toeplitz_fourierLp_one_eq_linearIsometryOfOrthonormal]
  exact hardyBasis.isFredholm_linearIsometryOfOrthonormal_comp hardyBasis Nat.succ_injective
    (Nat.compl_range_succ ▸ Set.finite_singleton 0)

/-- The forward shift $`S = T_{e_1}` on Hardy space has Fredholm index $`-1`: it is injective, and
its range has codimension one. -/
private theorem index_toeplitz_fourierLp_one :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).index = -1 := by
  rw [toeplitz_fourierLp_one_eq_linearIsometryOfOrthonormal,
    hardyBasis.index_linearIsometryOfOrthonormal_comp hardyBasis Nat.succ_injective
      (Nat.compl_range_succ ▸ Set.finite_singleton 0), Nat.compl_range_succ, Set.ncard_singleton,
    Nat.cast_one]

/-- The Toeplitz operator of every Fourier monomial $`e_k`, $`k : \mathbb{Z}`, is a Fredholm
operator. -/
theorem isFredholm_toeplitz_fourierLp (k : ℤ) :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ k)).IsFredholm := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [toeplitz_fourierLp_natCast]
    exact isFredholm_toeplitz_fourierLp_one.pow m
  · rw [toeplitz_fourierLp_neg, toeplitz_fourierLp_natCast]
    exact (isFredholm_toeplitz_fourierLp_one.pow m).adjoint

/-- *Index of monomial Toeplitz operators.* The Toeplitz operator of the Fourier monomial
$`e_k = \exp(2\pi i k t)` has Fredholm index $`-k`: for $`k \ge 0` it is the {lean}`k`th power of
the forward shift, and for $`k < 0` it is the adjoint of the $`(-k)`th power. -/
@[simp]
theorem index_toeplitz_fourierLp (k : ℤ) :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ k)).index = -k := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [toeplitz_fourierLp_natCast, ContinuousLinearMap.index_pow _
      isFredholm_toeplitz_fourierLp_one, index_toeplitz_fourierLp_one, mul_neg_one]
  · rw [toeplitz_fourierLp_neg, ContinuousLinearMap.index_adjoint _
      (isFredholm_toeplitz_fourierLp m), toeplitz_fourierLp_natCast,
      ContinuousLinearMap.index_pow _ isFredholm_toeplitz_fourierLp_one,
      index_toeplitz_fourierLp_one, mul_neg_one]

end TauCeti
