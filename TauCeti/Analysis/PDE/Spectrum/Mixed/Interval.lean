/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.PDE.Spectrum.CompleteFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# The Neumann and mixed eigenvalues of $`-\Delta` on an interval, listed by min–max

On a bounded open interval $`(a, b)`, realized as {forward_lean}`TauCeti.PDE.intervalDomain a b` on
the Euclidean line, this file computes the min–max mixed eigenvalues $`\lambda_k(\Gamma)` of
$`-\Delta` ({name}`TauCeti.PDE.mixedEigenvalue`), counted from $`k = 0` with multiplicity, for the
boundary parts $`\Gamma = \emptyset` and $`\Gamma = \{a\}` (the case $`\Gamma = \{b\}` is symmetric
and not stated here):

* with no Dirichlet part, $`\Gamma = \emptyset`, the Neumann eigenvalues are
  $`\lambda_k(\emptyset) = (k \pi / (b - a))^2`;
* with the Dirichlet part $`\Gamma = \{a\}` and the Neumann condition at $`b`, the mixed eigenvalues
  are $`\lambda_k(\{a\}) = ((2k + 1) \pi / (2 (b - a)))^2`.

Together with the Dirichlet eigenvalues $`\lambda_k(\partial\Omega) = ((k + 1) \pi / (b - a))^2`
({name}`TauCeti.PDE.dirichletEigenvalue_laplacian_intervalDomain`) they interlace strictly,

$`\lambda_k(\emptyset) < \lambda_k(\{a\}) < \lambda_k(\partial\Omega)` for every $`k`,

refining the monotonicity in the boundary part ({name}`TauCeti.PDE.mixedEigenvalue_laplacian_mono`).
At $`k = 0` on $`(0, 1)` this reads $`0 < \pi^2 / 4 < \pi^2`, and at $`k = 1` the second Neumann
eigenvalue is $`\pi^2`, attained by $`\cos(\pi(x))`.

The sets of weak eigenvalues are already known: the cosine modes and the quarter-wave sine modes are
weak eigenfunctions ({name}`TauCeti.PDE.exists_value_ae_eq_cos_and_inner_gradient_eq`,
{name}`TauCeti.PDE.exists_value_ae_eq_sin_two_mul_add_one_and_inner_gradient_eq`), and each system
is complete in $`L^2(a, b)` ({name}`TauCeti.PDE.eq_zero_of_forall_setIntegral_mul_cos_eq_zero`,
{name}`TauCeti.PDE.eq_zero_of_forall_setIntegral_mul_sin_two_mul_add_one_eq_zero`). Their
eigenvalues are distinct and increase with $`k`, so the eigenfunctions are pairwise orthogonal, and
the min–max principle for a complete family of eigenfunctions
({name}`TauCeti.PDE.mixedEigenvalue_laplacian_eq_of_complete`) identifies the $`k`-th eigenvalue of
the family with $`\lambda_k(\Gamma)`.

## Main declarations

* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_empty`:
  $`\lambda_k(\emptyset) = (k \pi / (b - a))^2`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_left`:
  $`\lambda_k(\{a\}) = ((2k + 1) \pi / (2 (b - a)))^2`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_empty_lt_left` and
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_left_lt_dirichletEigenvalue`: the
  strict interlacing of the Neumann, mixed and Dirichlet eigenvalues.

## References

* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1–§2 (the
  min–max characterization with natural boundary conditions, and the comparison of boundary
  conditions).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Section 8.6
  and §8.4, Example 5 (the Sturm–Liouville problem with a boundary condition at one endpoint).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set
open scoped Real

variable {a b : ℝ}

/-- *The Neumann eigenvalues of $`-\Delta` on an interval, listed by min–max.* On $`(a, b)` with no
Dirichlet part, the {lean}`k`-th mixed eigenvalue $`\lambda_k(\emptyset)` of
{name}`TauCeti.PDE.mixedEigenvalue`, counted from $`k = 0` with multiplicity, is
$`(k \pi / (b - a))^2`, with eigenfunction $`x \mapsto \cos (k \pi (x - a) / (b - a))`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_empty (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) ∅ (fun _ => 1) 0 0 k = (k * π / (b - a)) ^ 2 := by
  choose w hwv hw using exists_value_ae_eq_cos_and_inner_gradient_eq hab
  have := sub_pos.2 hab
  refine mixedEigenvalue_laplacian_eq_of_complete (kappas := fun j : ℕ => (j * π / (b - a)) ^ 2)
    (fun i j hij => by dsimp only; gcongr)
    (fun (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) => Real.cos (j * π * (x 0 - a) / (b - a))) w hwv
    (fun j => value_ne_zero_of_value_ae_eq_cos_intervalDomain hab (hwv j))
    (fun i j hij => inner_value_eq_zero_of_forall_inner_gradient_eq
      (sq_natCast_mul_pi_div_ne hab hij) (hw i) (hw j))
    hw eq_zero_of_forall_setIntegral_mul_cos_eq_zero k

/-- The eigenvalues $`((2k + 1) \pi / (2 (b - a)))^2` of the quarter-wave sine modes of $`(a, b)`
increase strictly with $`k`. -/
private theorem strictMono_sq_two_mul_add_one_mul_pi_div (hab : a < b) :
    StrictMono fun k : ℕ => ((2 * k + 1) * π / (2 * (b - a))) ^ 2 := fun i j hij => by
  have := sub_pos.2 hab
  have hij : (i : ℝ) < j := Nat.cast_lt.2 hij
  dsimp only
  gcongr

/-- *The mixed eigenvalues of $`-\Delta` on an interval with one Dirichlet endpoint, listed by
min–max.* On $`(a, b)` with the Dirichlet part $`\Gamma = \{a\}` and the Neumann condition at
{lean}`b`, the {lean}`k`-th mixed eigenvalue $`\lambda_k(\Gamma)` of
{name}`TauCeti.PDE.mixedEigenvalue`, counted from $`k = 0` with multiplicity, is
$`((2k + 1) \pi / (2 (b - a)))^2`, with eigenfunction
$`x \mapsto \sin ((2k + 1) \pi (x - a) / (2 (b - a)))`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_left (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k =
      ((2 * k + 1) * π / (2 * (b - a))) ^ 2 := by
  choose w hwv hw using exists_value_ae_eq_sin_two_mul_add_one_and_inner_gradient_eq hab
  have hmono := strictMono_sq_two_mul_add_one_mul_pi_div hab
  refine mixedEigenvalue_laplacian_eq_of_complete
    (kappas := fun j : ℕ => ((2 * j + 1) * π / (2 * (b - a))) ^ 2) hmono.monotone
    (fun (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) =>
      Real.sin ((2 * j + 1) * π * (x 0 - a) / (2 * (b - a)))) w hwv
    (fun j => value_ne_zero_of_value_ae_eq_sin_two_mul_add_one_intervalDomain hab (hwv j))
    (fun i j hij => inner_value_eq_zero_of_forall_inner_gradient_eq (hmono.injective.ne hij)
      (hw i) (hw j))
    hw eq_zero_of_forall_setIntegral_mul_sin_two_mul_add_one_eq_zero k

/-- *The Neumann eigenvalues of an interval lie strictly below the mixed ones.* On $`(a, b)`,
$`\lambda_k(\emptyset) = (k \pi / (b - a))^2 < ((2k + 1) \pi / (2 (b - a)))^2 = \lambda_k(\{a\})`
for every {lean}`k`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_empty_lt_left (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) ∅ (fun _ => 1) 0 0 k <
      mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k := by
  have := sub_pos.2 hab
  rw [mixedEigenvalue_laplacian_intervalDomain_empty hab,
    mixedEigenvalue_laplacian_intervalDomain_left hab,
    show (k : ℝ) * π / (b - a) = 2 * k * π / (2 * (b - a)) by field_simp]
  gcongr
  linarith

/-- *The mixed eigenvalues of an interval lie strictly below the Dirichlet ones.* On $`(a, b)`,
$`\lambda_k(\{a\}) = ((2k + 1) \pi / (2 (b - a)))^2 < ((k + 1) \pi / (b - a))^2`, the {lean}`k`-th
Dirichlet eigenvalue, for every {lean}`k`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_left_lt_dirichletEigenvalue (hab : a < b)
    (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k <
      dirichletEigenvalue volume (intervalDomain a b) (fun _ => 1) 0 0 k := by
  have := sub_pos.2 hab
  rw [mixedEigenvalue_laplacian_intervalDomain_left hab,
    dirichletEigenvalue_laplacian_intervalDomain hab.le,
    show ((k : ℝ) + 1) * π / (b - a) = (2 * k + 2) * π / (2 * (b - a)) by field_simp]
  gcongr
  linarith

end PDE

end TauCeti
