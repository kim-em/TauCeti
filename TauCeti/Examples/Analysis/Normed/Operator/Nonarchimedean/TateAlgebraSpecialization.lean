/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Matrix.CharPowerSeries.Diagonal
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.BaseChange
public import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal
public import TauCeti.RingTheory.PowerSeries.TateAlgebra.EvalAt
public import TauCeti.RingTheory.PowerSeries.TateAlgebra.PseudoUniformizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Specialising a diagonal operator over the Tate algebra

Let $`K` be a complete nontrivially normed ultrametric field, $`K\langle X\rangle` its Tate algebra
of power series restricted at radius one, with the Gauss norm, and $`\varpi \in K` with
$`\|\varpi\| < 1`. The diagonal operator $`u = \operatorname{diag}(\varpi^i X^i)` on
$`C_0(\mathbb{N}, K\langle X\rangle)` has entries of norm $`\|\varpi\|^i`, so it is row compact, and
its Fredholm series over the coefficient ring $`K\langle X\rangle` is the infinite product

$`\det(1 - T u) = \prod_i (1 - \varpi^i X^i T)`,

converging in every Gauss norm in $`T`. Setting $`X = 0`, that is the evaluation homomorphism
{name}`PowerSeries.IsRestricted.evalAtHom` at the point $`0`, is a bounded ring homomorphism
$`K\langle X\rangle \to K`. Extending the coefficients of $`u` along it gives
$`\operatorname{diag}(1, 0, 0, \ldots)`, whose Fredholm series is $`1 - T`. This agrees with the
image of $`\det(1 - T(u))` under $`X \mapsto 0`, as coefficientwise base change of Fredholm series
requires: only the factor $`i = 0` survives the specialisation. The coefficient ring
$`K\langle X\rangle` is not a field, so the infinite product and the base change are statements over
a Banach–Tate ring, not over its points.

For $`K = \mathbb{Q}_p` and $`\varpi = p` this is the operator $`\operatorname{diag}(p^i X^i)` over
$`\mathbb{Q}_p\langle X\rangle`; the last section checks this case.

## Main results

* {forward}`TauCeti.TateSpecializationExample.isRowCompact_diagonalCLM_diagonalEntries`: $`u` is row
  compact.
* {forward}`TauCeti.TateSpecializationExample.hasProd_charPowerSeries`: the Fredholm series of $`u`
  is $`\prod_i (1 - \varpi^i X^i T)`.
* {forward}`TauCeti.TateSpecializationExample.mapCoeffs_evalAtHom`: setting $`X = 0` in the
  coefficients of $`u` gives $`\operatorname{diag}(1, 0, 0, \ldots)`.
* {forward}`TauCeti.TateSpecializationExample.charPowerSeries_mapCoeffs_evalAtHom` and
  {forward}`TauCeti.TateSpecializationExample.map_charPowerSeries`: the specialised operator has
  Fredholm series $`1 - T`, which is the specialisation of the Fredholm series of $`u`.

## References

* J.-P. Serre, _Endomorphismes complètement continus des espaces de Banach p-adiques_,
  Publ. Math. IHÉS *12* (1962), 69–85, §5.
* R. Coleman, _p-adic Banach spaces and families of modular forms_, Invent. Math. *127* (1997),
  417–479, Appendix A.
-/

public section

open Filter Topology Polynomial ContinuousLinearMap ZeroAtInftyContinuousMap
open PowerSeries (IsEntire)
open scoped ZeroAtInfty BoundedContinuousFunction PowerSeries NNReal

namespace TauCeti.TateSpecializationExample

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "K⟨X⟩" => PowerSeries.IsRestricted.subring (R := K) (1 : ℝ)

/-- The monomial $`\varpi^i X^i` of the Tate algebra $`K\langle X\rangle`. -/
noncomputable def diagonalEntry (ϖ : K) (i : ℕ) : K⟨X⟩ :=
  ⟨PowerSeries.monomial i (ϖ ^ i), PowerSeries.isRestricted_monomial 1 i _⟩

@[simp]
theorem coe_diagonalEntry (ϖ : K) (i : ℕ) :
    (diagonalEntry ϖ i : K⟦X⟧) = PowerSeries.monomial i (ϖ ^ i) := (rfl)

@[simp]
theorem norm_diagonalEntry (ϖ : K) (i : ℕ) : ‖diagonalEntry ϖ i‖ = ‖ϖ‖ ^ i := by
  simp [diagonalEntry, TauCeti.PowerSeries.norm_monomial]

/-- The family $`(\varpi^i X^i)_i` of entries of the diagonal operator, bounded by one when
$`\|\varpi\| \le 1`. -/
noncomputable def diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ ≤ 1) : ℕ →ᵇ K⟨X⟩ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (diagonalEntry ϖ) 1 fun i ↦ by
    simpa using pow_le_one₀ (norm_nonneg ϖ) hϖ

@[simp]
theorem diagonalEntries_apply {ϖ : K} (hϖ : ‖ϖ‖ ≤ 1) (i : ℕ) :
    diagonalEntries hϖ i = diagonalEntry ϖ i := (rfl)

/-- The entries $`\varpi^i X^i` tend to zero when $`\|\varpi\| < 1`. -/
theorem tendsto_diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    Tendsto (diagonalEntries hϖ.le) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ϖ) hϖ

/-- $`\operatorname{diag}(\varpi^i X^i)` is row compact: its row norms $`\|\varpi\|^i` tend to zero.
-/
theorem isRowCompact_diagonalCLM_diagonalEntries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    (diagonalCLM (diagonalEntries hϖ.le)).IsRowCompact :=
  isRowCompact_diagonalCLM (tendsto_diagonalEntries hϖ)

variable [CompleteSpace K]

/-- Setting the variable of the Tate algebra to zero, `f ↦ f(0)`: evaluation at the point `0` of
the closed unit disc. -/
local notation "ev₀" =>
  PowerSeries.IsRestricted.evalAtHom K (c := (1 : ℝ)) (b := (0 : K))
    (norm_zero.trans_le zero_le_one)

/-- Setting $`X = 0` is a bounded ring homomorphism $`K\langle X\rangle \to K`, in the form
coefficient extension of operators requires; in fact $`\|f(0)\| \le \|f\|`, so the constant can be
taken to be $`1`. -/
theorem exists_norm_evalAtHom_le : ∃ C : ℝ≥0, ∀ f : K⟨X⟩, ‖ev₀ f‖ ≤ C * ‖f‖ :=
  ⟨1, fun f ↦ by
    simpa using PowerSeries.IsRestricted.norm_evalAtHom_le (A := K) (b := 0)
      (norm_zero.trans_le zero_le_one) f⟩

/-- Setting $`X = 0` sends $`\varpi^i X^i` to $`1` if $`i = 0` and to $`0` otherwise. -/
theorem evalAtHom_diagonalEntry (ϖ : K) (i : ℕ) :
    ev₀ (diagonalEntry ϖ i) = if i = 0 then 1 else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial, hi.symm, hi]

/-- *The Fredholm series of $`\operatorname{diag}(\varpi^i X^i)` over $`K\langle X\rangle`* is the
infinite product $`\prod_i (1 - \varpi^i X^i T)` of entire series over $`K\langle X\rangle`,
converging in every Gauss norm. -/
theorem hasProd_charPowerSeries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    HasProd (fun i ↦ IsEntire.polynomialHom (1 - C (diagonalEntry ϖ i) * X))
      (⟨(diagonalCLM (diagonalEntries hϖ.le)).matrixCoeff.charPowerSeries, IsEntire.mem_subring.2
        (isRowCompact_diagonalCLM_diagonalEntries hϖ).isEntire_charPowerSeries⟩ :
        IsEntire.subring K⟨X⟩) := by
  convert Matrix.hasProd_charPowerSeries_diagonal (tendsto_diagonalEntries hϖ) using 2
  · simp
  · rw [matrixCoeff_diagonalCLM]

/-- *Specialisation at $`X = 0`.* Extending the coefficients of $`\operatorname{diag}(\varpi^i X^i)`
along $`X \mapsto 0` gives $`\operatorname{diag}(1, 0, 0, \ldots)`, the diagonal operator of the
unit vector $`e_0`. -/
theorem mapCoeffs_evalAtHom {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    (diagonalCLM (diagonalEntries hϖ.le)).mapCoeffs ev₀ exists_norm_evalAtHom_le =
      diagonalCLM (single 0 (1 : K)).toBCF := by
  rw [eq_comm, eq_mapCoeffs_iff, matrixCoeff_diagonalCLM, matrixCoeff_diagonalCLM,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext i
  rw [diagonalEntries_apply, evalAtHom_diagonalEntry]
  rcases eq_or_ne i 0 with rfl | hi <;> simp [*]

/-- The specialised operator $`\operatorname{diag}(1, 0, 0, \ldots)` has Fredholm series $`1 - T`.
-/
theorem charPowerSeries_mapCoeffs_evalAtHom {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    ((diagonalCLM (diagonalEntries hϖ.le)).mapCoeffs ev₀
        exists_norm_evalAtHom_le).matrixCoeff.charPowerSeries = 1 - PowerSeries.X := by
  rw [mapCoeffs_evalAtHom hϖ, matrixCoeff_diagonalCLM,
    Matrix.charPowerSeries_diagonal_of_support_subset {0} fun i hi ↦ ?_]
  · simp
  · by_contra h
    exact hi (by simp [show i ≠ 0 by simpa using h])

/-- *Fredholm series commute with specialisation.* The image of the Fredholm series
$`\prod_i (1 - \varpi^i X^i T)` of $`\operatorname{diag}(\varpi^i X^i)` under $`X \mapsto 0` is
$`1 - T`, the Fredholm series of the specialised operator $`\operatorname{diag}(1, 0, 0, \ldots)`.
-/
theorem map_charPowerSeries {ϖ : K} (hϖ : ‖ϖ‖ < 1) :
    PowerSeries.map ev₀
        (diagonalCLM (diagonalEntries hϖ.le)).matrixCoeff.charPowerSeries = 1 - PowerSeries.X := by
  rw [← (isRowCompact_diagonalCLM_diagonalEntries hϖ).charPowerSeries_map ev₀
    exists_norm_evalAtHom_le]
  exact charPowerSeries_mapCoeffs_evalAtHom hϖ

/-! ### The case $`K = \mathbb{Q}_p`, $`\varpi = p` -/

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Over `ℚ_p⟨X⟩`, the Fredholm series of `diag (p ^ i X ^ i)` is `∏ i, (1 - p ^ i X ^ i T)`. -/
example :
    HasProd (fun i ↦ IsEntire.polynomialHom (1 - C (diagonalEntry (p : ℚ_[p]) i) * X))
      (⟨Matrix.charPowerSeries
          (diagonalCLM (diagonalEntries (Padic.norm_p_lt_one (p := p)).le)).matrixCoeff,
        IsEntire.mem_subring.2
        (isRowCompact_diagonalCLM_diagonalEntries Padic.norm_p_lt_one).isEntire_charPowerSeries⟩ :
        IsEntire.subring (PowerSeries.IsRestricted.subring (R := ℚ_[p]) (1 : ℝ))) :=
  hasProd_charPowerSeries Padic.norm_p_lt_one

/-- Over `ℚ_p⟨X⟩`, specialising the Fredholm series of `diag (p ^ i X ^ i)` at `X = 0` gives
`1 - T`, the Fredholm series of `diag (1, 0, 0, …)`. -/
example :
    PowerSeries.map (PowerSeries.IsRestricted.evalAtHom ℚ_[p] (c := (1 : ℝ)) (b := (0 : ℚ_[p]))
        (norm_zero.trans_le zero_le_one)) (Matrix.charPowerSeries
        (diagonalCLM (diagonalEntries (Padic.norm_p_lt_one (p := p)).le)).matrixCoeff) =
      1 - PowerSeries.X :=
  map_charPowerSeries Padic.norm_p_lt_one

end Padic

end TauCeti.TateSpecializationExample
