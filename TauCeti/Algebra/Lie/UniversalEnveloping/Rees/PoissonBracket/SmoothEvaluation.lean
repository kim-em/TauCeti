/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.PoissonBracket.Evaluation
public import TauCeti.Geometry.Manifold.Algebra.SymmetricAlgebra.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth Kirillov–Kostant–Souriau evaluation of the PBW Rees zero-fibre bracket

For a finite-dimensional Lie algebra $`L` identified with a normed vector space $`E` via a
$`\mathbb{k}`-linear equivalence $`e : L \simeq_{\mathbb{k}} E` over a complete nontrivially normed
field $`\mathbb{k}`, every element $`r \in \operatorname{SymmetricAlgebra}(\mathbb{k}, E)` evaluates
to a $`C^n` polynomial function $`\operatorname{contMDiffEval}(\mathbb{k}, E, n, r)` on
$`\operatorname{StrongDual}(\mathbb{k}, E)`.

Combining the algebraic linear Poisson evaluation formula
{name (full := TauCeti.UniversalEnvelopingAlgebra.lift_reesZeroFiberBracket_apply)}`lift_reesZeroFiberBracket_apply`
with gradient naturality and the Fréchet derivative identification
{name}`SymmetricAlgebra.inclusionInDoubleDualEquiv_symm_fderiv_contMDiffEval` expresses the smooth
evaluation of $`\operatorname{reesZeroFiberBracket}(\mathbb{k}, L, p, q)` at
$`\xi \in \operatorname{StrongDual}(\mathbb{k}, E)` directly in terms of the two Fréchet derivatives
at $`\xi` transported back to $`L` through finite-dimensional continuous biduality
$`\operatorname{inclusionInDoubleDualEquiv}(\mathbb{k}, E)`, without defining a bracket on all
smooth functions.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.contMDiffEval_reesZeroFiberBracket_apply`: smooth KKS
  differential formula for
  {forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesZeroFiberBracket` on
  $`\operatorname{StrongDual}(\mathbb{k}, E)`.

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer
  (1999), §10.1 (functional derivatives and the Lie–Poisson bracket on $`\mathfrak{g}^*`).
* S. Gutt, _Deformation Quantization and Symmetries_, Lecture 1, slide 14 (2019), for the sign
  convention $`\{p, q\}(\xi) = \xi([dp_{\xi}, dq_{\xi}])`.
-/

public section

open scoped ContDiff

namespace TauCeti.UniversalEnvelopingAlgebra

section SmoothPoissonEvaluation

/-- *Smooth KKS differential comparison for {name}`reesZeroFiberBracket`.* Identifying a
finite-dimensional Lie algebra {lean}`L` over a complete nontrivially normed field {lean}`𝕜` with a
normed space {lean}`E` via {lean}`e : L ≃ₗ[𝕜] E`, evaluating {lean}`reesZeroFiberBracket 𝕜 L p q` as
a smooth function at {lean}`ξ : StrongDual 𝕜 E` equals $`\xi(e([dp_{\xi}, dq_{\xi}]))`, where
$`dp_{\xi}` and $`dq_{\xi}` are the Fréchet derivatives of the smooth evaluations of {lean}`p` and
{lean}`q` at {lean}`ξ` transported back to {lean}`L` through finite-dimensional continuous
biduality. -/
theorem contMDiffEval_reesZeroFiberBracket_apply
    {𝕜 L E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [LieRing L] [LieAlgebra 𝕜 L]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (e : L ≃ₗ[𝕜] E) (n : ℕ∞ω) (p q : SymmetricAlgebra 𝕜 L) (ξ : StrongDual 𝕜 E) :
    SymmetricAlgebra.contMDiffEval 𝕜 E n
        (SymmetricAlgebra.map 𝕜 e.toLinearMap (reesZeroFiberBracket 𝕜 L p q)) ξ =
      ξ (e ⁅e.symm ((TauCeti.inclusionInDoubleDualEquiv 𝕜 E).symm
          (fderiv 𝕜 (⇑(SymmetricAlgebra.contMDiffEval 𝕜 E n
            (SymmetricAlgebra.map 𝕜 e.toLinearMap p))) ξ)),
        e.symm ((TauCeti.inclusionInDoubleDualEquiv 𝕜 E).symm
          (fderiv 𝕜 (⇑(SymmetricAlgebra.contMDiffEval 𝕜 E n
            (SymmetricAlgebra.map 𝕜 e.toLinearMap q))) ξ))⁆) := by
  rw [SymmetricAlgebra.contMDiffEval_apply, SymmetricAlgebra.lift_map_apply,
    lift_reesZeroFiberBracket_apply L p q (ξ.toLinearMap ∘ₗ e.toLinearMap),
    SymmetricAlgebra.inclusionInDoubleDualEquiv_symm_fderiv_contMDiffEval n
      (SymmetricAlgebra.map 𝕜 e.toLinearMap p) ξ,
    SymmetricAlgebra.inclusionInDoubleDualEquiv_symm_fderiv_contMDiffEval n
      (SymmetricAlgebra.map 𝕜 e.toLinearMap q) ξ,
    SymmetricAlgebra.gradient_map e.toLinearMap p ξ.toLinearMap,
    SymmetricAlgebra.gradient_map e.toLinearMap q ξ.toLinearMap]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

end SmoothPoissonEvaluation

end TauCeti.UniversalEnvelopingAlgebra
