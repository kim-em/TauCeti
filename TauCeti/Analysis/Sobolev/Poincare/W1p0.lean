/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Poincare.Slab
public import TauCeti.Analysis.Sobolev.W1p.Zero
import scripts.DocRoles

set_option doc.verso true

/-!
# The Poincaré inequality on $`W^{1,p}_0(\Omega)`

This file proves the *Poincaré inequality* on $`W^{1,p}_0(\Omega)`: for $`1 \le p \le \infty` and a
domain $`\Omega \subseteq \mathbb{R}^{n+1}` trapped between two parallel hyperplanes at distance
$`b - a`,

$`\|u\|_p \le (b - a) \|\nabla u\|_p` for every $`u \in W^{1,p}_0(\Omega)`.

Here $`W^{1,p}_0(\Omega)` is the closure of compactly supported smooth functions in
$`W^{1,p}(\Omega)`, including at $`p = \infty`.

The estimate for a single test function is
{name}`TauCeti.eLpNorm_le_eLpNorm_fderiv_of_support_subset_slab`. The set
$`\{u \mid \|u\|_p \le C \|\nabla u\|_p\}` is closed and contains every test-function jet, so
{name}`TauCeti.w1p0Submodule_subset_of_isClosed` passes the estimate to their closure.

The slab hypothesis is load-bearing: no such inequality holds on the whole space, by
{name (scope := "TauCeti.Analysis.Sobolev.Poincare.WholeSpace")}`TauCeti.not_exists_eLpNorm_le_const_mul_eLpNorm_fderiv`.
So is the boundary condition: the constant function $`1` on a nonempty bounded open $`\Omega` lies
in $`W^{1,p}(\Omega)` with zero gradient, and not in $`W^{1,p}_0(\Omega)`
({forward}`TauCeti.W1p.const_notMem_w1p0Submodule`).

## Main declarations

* {forward}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab`: Poincaré on a
  slab-contained domain.
* {forward}`TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball`: the bounded-ball corollary.
* {forward}`TauCeti.W1p.const_notMem_w1p0Submodule`: on a nonempty bounded domain, nonzero constants
  do not lie in $`W^{1,p}_0(\Omega)`.
* {forward}`TauCeti.W1p0.not_surjective_valueL`: consequently the value map
  $`W^{1,p}_0(\Omega) \to L^p(\Omega)` is not onto.

## References

L. C. Evans, _Partial Differential Equations_, Sections 5.2 and 5.6.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The $`L^p` norm of a test function on $`\Omega` is computed by the ambient Lebesgue measure: the
function vanishes outside $`\Omega`, so restricting the measure changes nothing. -/
private theorem norm_testFunctionLp_eq (phi : 𝓓(Omega, ℝ)) :
    ‖testFunctionLp (mu := volume) p phi‖ = (eLpNorm (phi : _ → ℝ) p volume).toReal := by
  rw [Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm]

omit [Fact (1 ≤ p)] in
/-- The $`L^p` norm of the gradient of a test function on $`\Omega`, computed by the ambient
Lebesgue measure and expressed through the Fréchet derivative. -/
private theorem norm_gradientTestFunctionLp_eq (phi : 𝓓(Omega, ℝ)) :
    ‖gradientTestFunctionLp (mu := volume) p phi‖ =
      (eLpNorm (fderiv ℝ (phi : _ → ℝ)) p volume).toReal := by
  rw [Lp.norm_def, ← Lp.eNorm_def, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]

/-- The Poincaré inequality for a single test function whose domain lies in a slab. -/
private theorem norm_testFunctionLp_le_of_subset_slab {i : Fin (n + 1)} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    (phi : 𝓓(Omega, ℝ)) :
    ‖testFunctionLp (mu := volume) p phi‖ ≤
      (b - a) * ‖gradientTestFunctionLp (mu := volume) p phi‖ := by
  rcases lt_or_ge b a with hba | hab
  · have hempty : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hba.not_ge ((hOmega x hx).1.trans (hOmega x hx).2)
    have hbot : ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) = ⊥ :=
      ae_eq_bot.2 (by rw [hempty, Measure.restrict_empty])
    have hvalue : testFunctionLp (mu := volume) p phi = 0 :=
      Lp.ext (by rw [hbot]; exact Filter.eventually_bot)
    have hgradient : gradientTestFunctionLp (mu := volume) p phi = 0 :=
      Lp.ext (by rw [hbot]; exact Filter.eventually_bot)
    simp [hvalue, hgradient]
  have hfinite : eLpNorm (fderiv ℝ (phi : _ → ℝ)) p volume ≠ ∞ :=
    ((phi.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (phi.hasCompactSupport.fderiv ℝ)).eLpNorm_ne_top
  have hslab := eLpNorm_le_eLpNorm_fderiv_of_support_subset_slab (i := i) (p := p)
    (phi.contDiff.of_le (by simp))
    (fun x hx => hOmega x (phi.tsupport_subset (subset_tsupport _ hx))) Fact.out
  rw [norm_testFunctionLp_eq, norm_gradientTestFunctionLp_eq,
    ← ENNReal.toReal_ofReal (sub_nonneg.2 hab), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hfinite) hslab

/-- *The Poincaré inequality on $`W^{1,p}_0(\Omega)`.* If $`1 \le p \le \infty` and the domain
$`\Omega \subseteq \mathbb{R}^{n+1}` is trapped between the hyperplanes $`x_i = a` and $`x_i = b`,
then every $`u \in W^{1,p}_0(\Omega)` satisfies $`\|u\|_p \le (b - a) \|\nabla u\|_p`.

Only the width of the slab enters, so $`\Omega` need not be bounded; boundedness in one direction is
enough. The endpoints may be in either order: reversed endpoints force $`\Omega` to be empty. -/
theorem W1p.norm_value_le_mul_norm_gradient_of_subset_slab {i : Fin (n + 1)}
    {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {u : W1p volume Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    ‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖ := by
  have hclosedL : IsClosed {v : W1p volume Omega p |
      ‖W1p.value v‖ ≤ (b - a) * ‖W1p.gradient v‖} :=
    isClosed_le (W1p.value (mu := volume) (Omega := Omega) (p := p)).continuous.norm
      ((W1p.gradient (mu := volume) (Omega := Omega) (p := p)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : W1p volume Omega p |
      ‖W1p.value v‖ ≤ (b - a) * ‖W1p.gradient v‖} := by
    exact hclosedL
  refine w1p0Submodule_subset_of_isClosed hclosed (fun phi => ?_) hu
  simpa using norm_testFunctionLp_le_of_subset_slab hOmega phi

/-- *The Poincaré inequality on $`W^{1,p}_0(\Omega)` for a bounded domain.* If $`1 \le p \le \infty`
and $`\Omega \subseteq \mathbb{R}^{n+1}` is contained in a ball of radius {lean}`R`, then
$`\|u\|_p \le 2R \|\nabla u\|_p` for every $`u \in W^{1,p}_0(\Omega)`.

The constant $`2R` is not sharp, but it is explicit and independent of the centre. -/
theorem W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    {u : W1p volume Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    ‖W1p.value u‖ ≤ 2 * R * ‖W1p.gradient u‖ := by
  have hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x (0 : Fin (n + 1)) ∈ Icc (c 0 - R) (c 0 + R) :=
    fun x hx => by
      rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
      exact (PiLp.dist_apply_le x c 0).trans (Metric.mem_ball.1 (hOmega hx)).le
  have hwidth : (c 0 + R) - (c 0 - R) = 2 * R := by ring
  simpa only [hwidth] using W1p.norm_value_le_mul_norm_gradient_of_subset_slab
    hslab hu

/-- *Nonzero constants have nonzero boundary values.* On a nonempty bounded open
$`\Omega \subseteq \mathbb{R}^{n+1}`, the constant function $`c \ne 0` lies in $`W^{1,p}(\Omega)`
but not in $`W^{1,p}_0(\Omega)`: its gradient vanishes, so the Poincaré inequality would force it to
vanish. -/
theorem W1p.const_notMem_w1p0Submodule
    [IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) {c : ℝ}
    (hc : c ≠ 0) : (W1p.const c : W1p volume Omega p) ∉ w1p0Submodule volume Omega p := by
  intro hmem
  obtain ⟨R, -, hball⟩ := hbdd.subset_ball_lt 0 0
  have h := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hmem
  rw [W1p.gradient_const, norm_zero, mul_zero] at h
  exact W1p.value_const_ne_zero hne hc (norm_le_zero_iff.1 h)

/-- *The value map of $`W^{1,p}_0(\Omega)` is not onto $`L^p(\Omega)`* for a nonempty bounded open
$`\Omega \subseteq \mathbb{R}^{n+1}` and every {lean}`p`: the constant $`1` lies in $`L^p(\Omega)`,
since $`\Omega` has finite volume, but is not the value of a function in $`W^{1,p}_0(\Omega)`
({name}`TauCeti.W1p.const_notMem_w1p0Submodule`). -/
theorem W1p0.not_surjective_valueL
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty) :
    ¬ Function.Surjective (W1p0.valueL (mu := volume) (Omega := Omega) (p := p)) := by
  intro hsurj
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  obtain ⟨v, hv⟩ := hsurj ((memLp_const (1 : ℝ)).toLp _)
  rw [W1p0.valueL_apply] at hv
  have hconst : (v : W1p volume Omega p) = W1p.const 1 :=
    W1p.ext_value (Lp.ext ((hv ▸ MemLp.coeFn_toLp _).trans (W1p.value_const_ae 1).symm))
  exact W1p.const_notMem_w1p0Submodule hne hOmega one_ne_zero (hconst ▸ v.property)

end TauCeti
