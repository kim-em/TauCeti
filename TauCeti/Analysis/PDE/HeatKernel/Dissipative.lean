/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Generator
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Dissipative.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian is m-dissipative on $`L^p`

Let $`E` be a finite-dimensional real inner product space, $`F` a real Banach space and
$`1 \le p < \infty`. The distributional Laplacian $`\Delta` on $`L^p(E; F)`, with domain
$`\{f \in L^p : \Delta f \in L^p\}` ({name}`TauCeti.weakLaplacianLp`), is the generator of the heat
semigroup ({name}`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`). This file records what this
says about $`\Delta` from the point of view of the Lumer–Phillips theorem.

* $`\Delta` is densely defined ({forward}`TauCeti.dense_domain_weakLaplacianLp`) and *m-dissipative*
  ({forward}`TauCeti.isMDissipative_weakLaplacianLp`): $`\lambda \|u\| \le \|\lambda u - \Delta u\|`
  for $`\lambda > 0` and $`u` in the domain, and $`\lambda - \Delta` maps the domain onto $`L^p`.
* The contraction semigroup that the Lumer–Phillips theorem builds from $`\Delta`, the limit of the
  exponentials of the Yosida approximations, is the heat semigroup
  ({forward}`TauCeti.yosidaLimitSemigroup_weakLaplacianLp_eq_heatSemigroup`).
* For functions with values in a real inner product space, dissipativity takes its classical
  integral form: every $`u` in the domain satisfies

  $`\int \|u\|^{p - 2} \langle u, \Delta u \rangle \le 0`

  ({forward}`TauCeti.integral_norm_rpow_sub_two_mul_inner_weakLaplacianLp_nonpos`), where
  $`\|u\|^{p - 2} u` vanishes where $`u` does. For real-valued $`u` this is
  $`\int |u|^{p - 2} u \, \Delta u \le 0`; for $`p = 2` it is $`\int u \, \Delta u \le 0`, the
  nonnegativity of $`-\Delta`, and for $`p = 1` it is
  $`\int \operatorname{sign}(u) \, \Delta u \le 0`. This is the case of the heat semigroup of the
  same inequality for the generator of any contraction semigroup on $`L^p`
  ({name}`TauCeti.Semigroups.ContractionSemigroup.integral_norm_rpow_sub_two_mul_inner_generator_nonpos`).

## References

* K.-J. Engel and R. Nagel, _One-Parameter Semigroups for Linear Evolution Equations_,
  Example II.3.26 and Theorem II.3.15 (dissipativity on $`L^p` and the Lumer–Phillips theorem).
* A. Pazy, _Semigroups of Linear Operators and Applications to Partial Differential Equations_,
  Chapter 7, §7.3 (the Laplacian is m-dissipative on $`L^p`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Semigroups

open scoped ENNReal InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The domain $`\{f \in L^p : \Delta f \in L^p\}` of the distributional Laplacian is dense in
$`L^p` for $`1 \le p < \infty`. -/
theorem dense_domain_weakLaplacianLp (hp : p ≠ ∞) :
    Dense ((weakLaplacianLp E F p).domain : Set (Lp F p (volume : Measure E))) := by
  rw [← generator_heatSemigroup_eq_weakLaplacianLp hp,
    StronglyContinuousSemigroup.generator_domain]
  exact (heatSemigroup hp).toStronglyContinuousSemigroup.dense_domain

/-- *The Laplacian is m-dissipative on $`L^p`*, $`1 \le p < \infty`:
$`\lambda \|u\| \le \|\lambda u - \Delta u\|` for every $`\lambda > 0` and every $`u \in L^p` with
$`\Delta u \in L^p`, and $`\lambda - \Delta` maps this domain onto $`L^p`. -/
theorem isMDissipative_weakLaplacianLp (hp : p ≠ ∞) :
    IsMDissipative (weakLaplacianLp E F p) :=
  generator_heatSemigroup_eq_weakLaplacianLp (E := E) (F := F) hp ▸
    (heatSemigroup hp).isMDissipative_generator

/-- *The Lumer–Phillips semigroup of the Laplacian is the heat semigroup.* The contraction
semigroup on $`L^p` that the Lumer–Phillips theorem builds from the densely defined m-dissipative
Laplacian, the limit of the exponentials of its Yosida approximations, is the heat semigroup
$`e^{t\Delta}`. -/
theorem yosidaLimitSemigroup_weakLaplacianLp_eq_heatSemigroup (hp : p ≠ ∞) :
    (isMDissipative_weakLaplacianLp (E := E) (F := F) hp).yosidaLimitSemigroup
      (dense_domain_weakLaplacianLp hp) = heatSemigroup hp :=
  ContractionSemigroup.eq_of_generator_eq
    (((isMDissipative_weakLaplacianLp (E := E) (F := F) hp).yosidaLimitSemigroup_generator
      (dense_domain_weakLaplacianLp hp)).trans (generator_heatSemigroup_eq_weakLaplacianLp hp).symm)

/-- *Dissipativity of the Laplacian on $`L^p` in integral form.* For $`1 \le p < \infty`, every
$`u \in L^p` with values in a real inner product space whose distributional Laplacian lies in $`L^p`
satisfies $`\int \|u\|^{p - 2} \langle u, \Delta u \rangle \le 0`. Here $`\|u\|^{p - 2} u` vanishes
where {lean}`u` does; for real-valued {lean}`u` this is $`\int |u|^{p - 2} u \, \Delta u \le 0`,
which for $`p = 2` is $`\int u \, \Delta u \le 0` and for $`p = 1` is
$`\int \operatorname{sign}(u) \, \Delta u \le 0`. -/
theorem integral_norm_rpow_sub_two_mul_inner_weakLaplacianLp_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hp : p ≠ ∞)
    (u : (weakLaplacianLp E H p).domain) :
    ∫ x, ‖(u : Lp H p (volume : Measure E)) x‖ ^ (p.toReal - 2) *
      ⟪(u : Lp H p (volume : Measure E)) x, weakLaplacianLp E H p u x⟫_ℝ ≤ 0 :=
  (generator_heatSemigroup_eq_weakLaplacianLp (E := E) (F := H) hp ▸
    (heatSemigroup hp).integral_norm_rpow_sub_two_mul_inner_generator_nonpos hp :
    ∀ u : (weakLaplacianLp E H p).domain, ∫ x, ‖(u : Lp H p (volume : Measure E)) x‖ ^
      (p.toReal - 2) * ⟪(u : Lp H p (volume : Measure E)) x, weakLaplacianLp E H p u x⟫_ℝ ≤ 0) u

end TauCeti
