/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Analysis.Fourier.Multiplier.L2
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Normed.Operator.HomogeneousBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Level norms of Fourier multipliers on Schatten-valued $`L^p`

For $`k \ge 1` let $`F_k` be the space of $`k \times k` complex matrices with the Frobenius inner
product. A bounded scalar symbol $`m \in L^{\infty}(V)` acts entrywise on $`L^2(V; F_k)` by the
Fourier multiplier $`T_m^{(k)}` = {name}`MeasureTheory.Lp.fourierMultiplierCLM` applied to $`F_k`
and $`m`. Measure a matrix-valued function by its norm in $`L^p(V; S_p^k)`,

$`\|f\|_{L^p(S_p^k)} = \left(\int \|f(x)\|_{S_p^k}^p \, dx\right)^{1/p}`

({forward}`TauCeti.lpSchattenNorm`), where $`\|\cdot\|_{S_p^k}` is the Schatten $`p`-norm of the
matrix acting on $`\mathbb{C}^k`. The _level-$`k` norm_ $`\|T_m^{(k)}\|_p` is the supremum of
$`\|T_m^{(k)} f\|_{L^p(S_p^k)}` over the square-integrable $`f` with $`\|f\|_{L^p(S_p^k)} \le 1`
({forward}`TauCeti.fourierMultiplierLevelNorm`), and the _completely bounded norm_ $`\|T_m\|_{cb,p}`
is the supremum of the level norms over all $`k` ({forward}`TauCeti.fourierMultiplierCbNorm`).
Completely bounded Fourier multipliers are the Fourier side of Fourier–Schur transference.

At level one the Schatten norm of a $`1 \times 1` matrix is the modulus of its entry
({forward}`TauCeti.lpSchattenNorm_fin_one_eq_eLpNorm`), and for $`1 \le p < \infty` the level-one
norm is the scalar Fourier multiplier norm of $`m` on Bochner $`L^p(V; \mathbb{C})`
({forward}`TauCeti.fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm`). The proof passes
through the comparison of $`L^2` multipliers with Bochner multiplier bounds on Hilbert-space fibres
({name}`TauCeti.fourierMultiplierNorm_smul_id_eq_iSup`), applied to the fibre of $`1 \times 1`
matrices. Consequently the scalar multiplier norm is at most the completely bounded norm
({forward}`TauCeti.fourierMultiplierNorm_le_fourierMultiplierCbNorm`).

## References

* M. Caspers and M. de la Salle, *Schur and Fourier multipliers of an amenable group acting on
  non-commutative Lᵖ-spaces*, Trans. Amer. Math. Soc. 367 (2015), 6997–7013.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_,
  Springer, 2016, Section 5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The norm $`\|f\|_{L^p(S_p^k)} = \left(\int \|f(x)\|_{S_p^k}^p \, dx\right)^{1/p}` (the essential
supremum at $`p = \infty`) of a square-integrable $`k \times k`-matrix-valued function, where
$`\|a\|_{S_p^k}` is the Schatten {lean}`p`-norm of the operator {name}`Matrix.toEuclideanLin` of
$`a` on $`\mathbb{C}^k`. -/
def lpSchattenNorm {k : ℕ} (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    ℝ≥0∞ :=
  eLpNorm (fun x ↦ UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin k))
    (EuclideanSpace ℂ (Fin k)) p (f x).toEuclideanLin) p volume

/-- Unfolding {name}`TauCeti.lpSchattenNorm`. -/
theorem lpSchattenNorm_def {k : ℕ} (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p f = eLpNorm (fun x ↦ UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin k)) p (f x).toEuclideanLin) p volume :=
  (rfl)

/-- The $`L^p(S_p^k)` norm is absolutely homogeneous. -/
theorem lpSchattenNorm_const_smul {k : ℕ} (c : ℂ)
    (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p (c • f) = ‖c‖ₑ * lpSchattenNorm p f := by
  rw [lpSchattenNorm, lpSchattenNorm, ← eNorm_norm c, ← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ ?_)
  simp [hx, map_smul_eq_mul]

/-- The $`L^p(S_p^k)` norm is definite. -/
@[simp]
theorem lpSchattenNorm_eq_zero_iff {k : ℕ}
    {f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)} :
    lpSchattenNorm p f = 0 ↔ f = 0 := by
  rw [lpSchattenNorm, eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne',
    Lp.eq_zero_iff_ae_eq_zero]
  exact Filter.eventually_congr (.of_forall fun x ↦ by simp)

/-- The level-{lean}`k` norm $`\|T_m^{(k)}\|_p` of the Fourier multiplier with symbol
$`m \in L^{\infty}(V)`: the supremum of $`\|T_m f\|_{L^p(S_p^k)}` over the $`f \in L^2(V; F_k)` with
$`\|f\|_{L^p(S_p^k)} \le 1`, where $`T_m` acts entrywise on $`k \times k` matrices. -/
def fourierMultiplierLevelNorm (k : ℕ) (m : Lp ℂ ∞ (volume : Measure V)) : ℝ≥0∞ :=
  ⨆ (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) (_ : lpSchattenNorm p f ≤ 1),
    lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f)

/-- Unfolding {name}`TauCeti.fourierMultiplierLevelNorm`. -/
theorem fourierMultiplierLevelNorm_def (k : ℕ) (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p k m =
      ⨆ (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) (_ : lpSchattenNorm p f ≤ 1),
        lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) :=
  (rfl)

/-- A bound on the level-{lean}`k` norm is a bound on the unit ball of $`L^p(S_p^k)`. -/
theorem fourierMultiplierLevelNorm_le_iff {k : ℕ} {m : Lp ℂ ∞ (volume : Measure V)}
    {C : ℝ≥0∞} : fourierMultiplierLevelNorm p k m ≤ C ↔
      ∀ f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V), lpSchattenNorm p f ≤ 1 →
        lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) ≤ C :=
  iSup₂_le_iff

/-- *The level-{lean}`k` norm bounds the multiplier.* For every $`f \in L^2(V; F_k)` of finite
$`L^p(S_p^k)` norm, $`\|T_m f\|_{L^p(S_p^k)} \le \|T_m^{(k)}\|_p \|f\|_{L^p(S_p^k)}`. -/
theorem lpSchattenNorm_fourierMultiplierCLM_le {k : ℕ} (m : Lp ℂ ∞ (volume : Measure V))
    {f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)} (hf : lpSchattenNorm p f ≠ ∞) :
    lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) ≤
      fourierMultiplierLevelNorm p k m * lpSchattenNorm p f :=
  (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m).toLinearMap.le_mul_of_forall_le_one
    (lpSchattenNorm_const_smul p) (fun _ ↦ (lpSchattenNorm_eq_zero_iff p).1)
    (lpSchattenNorm_const_smul p) ((fourierMultiplierLevelNorm_le_iff p).1 le_rfl) hf

/-- The completely bounded norm $`\|T_m\|_{cb,p}` of the Fourier multiplier with symbol
$`m \in L^{\infty}(V)`: the supremum over all $`k` of the level-$`k` norms. -/
def fourierMultiplierCbNorm (m : Lp ℂ ∞ (volume : Measure V)) : ℝ≥0∞ :=
  ⨆ k, fourierMultiplierLevelNorm p k m

/-- Unfolding {name}`TauCeti.fourierMultiplierCbNorm`. -/
theorem fourierMultiplierCbNorm_def (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierCbNorm p m = ⨆ k, fourierMultiplierLevelNorm p k m :=
  (rfl)

/-- Each level norm is at most the completely bounded norm. -/
theorem fourierMultiplierLevelNorm_le_fourierMultiplierCbNorm (k : ℕ)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p k m ≤ fourierMultiplierCbNorm p m :=
  le_iSup (fun k ↦ fourierMultiplierLevelNorm p k m) k

/-- A bound on the completely bounded norm is a bound on every level norm. -/
theorem fourierMultiplierCbNorm_le_iff {m : Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0∞} :
    fourierMultiplierCbNorm p m ≤ C ↔ ∀ k, fourierMultiplierLevelNorm p k m ≤ C :=
  iSup_le_iff

/-- At level one the $`L^p(S_p^1)` norm is the $`L^p` norm for the Frobenius norm, which is the
modulus of the single entry. -/
@[simp]
theorem lpSchattenNorm_fin_one_eq_eLpNorm
    (f : Lp (Matrix (Fin 1) (Fin 1) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p f = eLpNorm f p volume := by
  have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by simp
  have h (a : Matrix (Fin 1) (Fin 1) ℂ) : UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ (Fin 1)) (EuclideanSpace ℂ (Fin 1)) p a.toEuclideanLin = ‖a‖ := by
    rw [UnitarilyInvariantSeminorm.schatten_eq_opNorm_of_finrank_eq_one p hE,
      ← UnitarilyInvariantSeminorm.schatten_eq_opNorm_of_finrank_eq_one 2 hE,
      UnitarilyInvariantSeminorm.schatten_two, Matrix.frobenius_toEuclideanLin]
  simp only [lpSchattenNorm, h]
  exact eLpNorm_norm _ (Lp.aestronglyMeasurable f)

/-- *The level-one norm is the scalar Fourier multiplier norm.* For $`1 \le p < \infty` and a
bounded symbol {lean}`m`, the level-one norm $`\|T_m^{(1)}\|_p`, defined through the $`L^2`
multiplier on $`1 \times 1`-matrix-valued functions, is the multiplier norm of {lean}`m` on Bochner
$`L^p(V; \mathbb{C})`. -/
theorem fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p 1 m =
      fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) := by
  -- A `1 × 1` matrix is isometrically its entry.
  let e : Matrix (Fin 1) (Fin 1) ℂ ≃ₗᵢ[ℂ] ℂ :=
    { Matrix.uniqueLinearEquiv with norm_map' := fun a ↦ by simp }
  rw [fourierMultiplierLevelNorm_def, fourierMultiplierNorm_smul_id_congr e,
    fourierMultiplierNorm_smul_id_eq_iSup hp]
  simp only [lpSchattenNorm_fin_one_eq_eLpNorm]
  -- The two sides differ only in the instance path of the topology on matrices: the product
  -- topology and the Frobenius one, which `Matrix.frobeniusNormedAddCommGroup` keeps
  -- definitionally equal by construction.
  rfl

/-- *The completely bounded norm bounds the scalar multiplier norm.* For $`1 \le p < \infty` and a
bounded symbol {lean}`m`, the multiplier norm of {lean}`m` on Bochner $`L^p(V; \mathbb{C})` is at
most $`\|T_m\|_{cb,p}`. -/
theorem fourierMultiplierNorm_le_fourierMultiplierCbNorm (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) ≤
      fourierMultiplierCbNorm p m :=
  (fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm p hp m).symm.trans_le
    (fourierMultiplierLevelNorm_le_fourierMultiplierCbNorm p 1 m)

end TauCeti
