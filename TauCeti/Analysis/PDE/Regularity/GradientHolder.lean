/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder continuity of the gradient for $`-\Delta u = -\operatorname{div} G`

Let $`u \in H^1(\Omega)` be a weak solution of $`-\Delta u = -\operatorname{div} G` in an open set
$`\Omega \subseteq \mathbb{R}^{n+1}`, that is

$`\int_{\Omega} \langle\nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi` on $`\Omega`,

and let $`0 < \alpha < 1`. This file proves that $`\nabla u` is as regular as $`G` in the interior:
if the open $`R`-thickening $`S_R` of a set $`S` lies in $`\Omega` and $`G` is $`\alpha`-Hölder on
$`S_R` with constant $`K`, then the precise representative of $`\nabla u` is $`\alpha`-Hölder on
$`S` with constant $`C (K + R^{-(n+1)/2-\alpha} \|\nabla u\|_{L^2(\Omega)})`, where $`C` depends
only on $`n` and $`\alpha`. This is the interior Schauder estimate for the Laplacian in divergence
form,
$`[\nabla u]_{\alpha, S} \le C ([G]_{\alpha, S_R} + R^{-(n+1)/2-\alpha} \|\nabla u\|_{L^2(\Omega)})`.

It is the case $`a = 1` of the estimate for divergence-form equations with Hölder coefficients,
{name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`:
the identity matrix is uniformly elliptic with $`\lambda = \Lambda = 1` and, being constant, is
$`\alpha`-Hölder with constant $`0`, so the constant there depends only on $`n` and $`\alpha`.

## Main declarations

* {forward}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient`: the interior Hölder
  estimate for $`\nabla u`, with explicit dependence on $`K`, $`R` and
  $`\|\nabla u\|_{L^2(\Omega)}`.

## References

* S. Campanato, _Equazioni ellittiche del II ordine e spazi $`\mathcal{L}^{(2,\lambda)}`_, Ann. Mat.
  Pura Appl. 69 (1965), 321–381.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
* Q. Han, F. Lin, _Elliptic Partial Differential Equations_, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Metric TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- *Interior Hölder continuity of the gradient for $`-\Delta u = -\operatorname{div} G`.* Let
$`0 < \alpha < 1`. There is a constant $`C`, depending only on {lean}`n` and {lean}`α`, such that
the following holds. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open and let $`u \in H^1(\Omega)`
be a weak solution of $`-\Delta u = -\operatorname{div} G` in $`\Omega`, that is
$`\int_{\Omega} \langle\nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle`
for every test function $`\varphi`, where $`G` is {lean}`α`-Hölder with constant $`K` on the open
$`R`-thickening of $`S` (the points at distance less than $`R` from $`S`), which lies in $`\Omega`.
Then the precise representative of $`\nabla u` is {lean}`α`-Hölder on $`S`, with constant
$`C (K + R^{-(n+1)/2-\alpha} \|\nabla u\|_{L^2(\Omega)})`.

The precise representative agrees with $`\nabla u` almost everywhere on $`\Omega`
({name}`TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative`). The exponent of $`G` passes to
$`\nabla u` without loss; this is false for $`\alpha = 1`, which is why $`\alpha < 1` is assumed. -/
theorem exists_holderOnWith_preciseRepresentative_gradient {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {K : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ},
      HolderOnWith K α G (thickening R S) →
      (∀ φ : 𝓓(Omega, ℝ),
        energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
          ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      0 < R → thickening R S ⊆ Omega →
        HolderOnWith (C * (K + R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖)).toNNReal α
          (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα hα1 (lam := 1) (Lam := 1) (M := 0)
  refine ⟨C, hC, fun hG hu hR hRS => ?_⟩
  refine h (uniformlyEllipticOn_const_one_one _)
    ((holderWith_zero_iff.2 fun _ _ => rfl).holderOnWith _) hG (by simp) hu hR hRS

end PDE

end TauCeti
