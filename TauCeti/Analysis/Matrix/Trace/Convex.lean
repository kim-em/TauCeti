/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Convexity of trace functions of Hermitian matrices

Let $`\varphi` be a real function convex on a convex set $`I \subseteq \mathbb{R}`. Then the trace
function $`A \mapsto \operatorname{Re} tr \varphi(A)` is convex on the Hermitian matrices with
spectrum in $`I`: for such $`A` and $`B` and weights $`a, b \ge 0` with $`a + b = 1`,

$`\operatorname{Re} tr \varphi(a \cdot A + b \cdot B) \le a \operatorname{Re} tr \varphi(A) + b \operatorname{Re} tr \varphi(B)`,

and the inequality reverses when $`\varphi` is concave on $`I`. Here $`\varphi(A)` is Mathlib's
continuous functional calculus $`\operatorname{cfc}(\varphi, A)`, and the trace is unnormalized.
Note that $`\varphi(a \cdot A + b \cdot B)` need not be bounded by
$`a \cdot \varphi(A) + b \cdot \varphi(B)` in the operator order (that is operator convexity, a much
stronger property, which fails for $`t \mapsto t^3`); only the traces compare.

Since $`\operatorname{Re} \operatorname{tr} \varphi(A) = \sum_i \varphi(\lambda_i(A))`, the trace
function is the spectral function of the symmetric function $`\mu \mapsto \sum_i \varphi(\mu_i)`,
which is convex on the box $`I^n`; the inequality is therefore the concavity of spectral functions,
{name}`Matrix.concaveOn_spectralFunction`, applied to $`\mu \mapsto -\sum_i \varphi(\mu_i)`.

For the real powers $`\varphi(t) = t^r` on $`[0, \infty)` this compares Schatten norms of convex
combinations of positive matrices; together with McCarthy's superadditivity
({module -checked}`TauCeti.Analysis.Matrix.Trace.Superadditive`) it gives Clarkson's inequalities
for the Schatten classes.

## Main results

* {forward}`Matrix.IsHermitian.re_trace_cfc_smul_add_smul_le`: convexity of
  $`A \mapsto \operatorname{Re} tr \varphi(A)` for $`\varphi` convex on $`I`.
* {forward}`Matrix.IsHermitian.le_re_trace_cfc_smul_add_smul`: concavity of
  $`A \mapsto \operatorname{Re} tr \varphi(A)` for $`\varphi` concave on $`I`.

## References

* A. S. Lewis, _Convex analysis on the Hermitian matrices_, SIAM J. Optim. *6* (1996),
  164–177.
* E. A. Carlen, _Trace inequalities and quantum entropy: an introductory course_, Contemp. Math.
  *529* (2010), §2 (convexity of trace functions).
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}
  {φ : ℝ → ℝ} {I : Set ℝ}

/-- *Convexity of trace functions.* If {lean}`φ` is convex on $`I \subseteq \mathbb{R}` and the
Hermitian matrices {lean}`A` and {lean}`B` have spectrum in {lean}`I`, then for $`a, b \ge 0` with
$`a + b = 1`,
$`\operatorname{Re} tr \varphi(a \cdot A + b \cdot B) \le a \operatorname{Re} tr \varphi(A) + b \operatorname{Re} tr \varphi(B)`.
-/
theorem IsHermitian.re_trace_cfc_smul_add_smul_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hφ : ConvexOn ℝ I φ) (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    RCLike.re (cfc φ (a • A + b • B)).trace ≤
      a * RCLike.re (cfc φ A).trace + b * RCLike.re (cfc φ B).trace := by
  set Γ : Set (Fin (Fintype.card ι) → ℝ) := Set.univ.pi fun _ ↦ I
  -- `μ ↦ ∑ᵢ φ(μᵢ)` is convex on the box `Γ = Iⁿ`, so its negative is concave there.
  have hf : ConcaveOn ℝ Γ fun μ ↦ -∑ i, φ (μ i) := by
    refine ConvexOn.neg ⟨convex_pi fun _ _ ↦ hφ.1, fun μ hμ ν hν s t hs ht hst ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hφ.2 (hμ i trivial) (hν i trivial) hs ht hst
  have hmem {C : Matrix ι ι 𝕜} (hC : C.IsHermitian) (hCI : spectrum ℝ C ⊆ I) :
      hC.eigenvalues₀ ∈ Γ := fun i _ ↦ hCI (hC.eigenvalues₀_mem_spectrum_real i)
  -- Read `A` and `B` in the real vector space of Hermitian matrices, where concavity of spectral
  -- functions applies.
  let A' : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) := ⟨A, hA.isSelfAdjoint⟩
  let B' : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜) := ⟨B, hB.isSelfAdjoint⟩
  have h := (concaveOn_spectralFunction (𝕜 := 𝕜) (Γ := Γ) (fun σ μ hμ i _ ↦ hμ (σ i) trivial)
    (fun σ μ _ ↦ congrArg Neg.neg (Equiv.sum_comp σ fun i ↦ φ (μ i))) hf).2
    (x := A') (hmem hA hAI) (y := B') (hmem hB hBI) ha hb hab
  have hc : ((a • A' + b • B' : selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) =
      a • A + b • B := by
    simp only [Submodule.coe_add, Submodule.coe_smul, A', B']
  rw [hA.trace_cfc_eq_sum_eigenvalues₀, hB.trace_cfc_eq_sum_eigenvalues₀, ← hc,
    (a • A' + b • B').property.isHermitian.trace_cfc_eq_sum_eigenvalues₀]
  simp only [map_sum, RCLike.ofReal_re]
  simp only [smul_eq_mul] at h
  linarith

/-- *Concavity of trace functions.* If {lean}`φ` is concave on $`I \subseteq \mathbb{R}` and the
Hermitian matrices {lean}`A` and {lean}`B` have spectrum in {lean}`I`, then for $`a, b \ge 0` with
$`a + b = 1`,
$`a \operatorname{Re} tr \varphi(A) + b \operatorname{Re} tr \varphi(B) \le \operatorname{Re} tr \varphi(a \cdot A + b \cdot B)`.
-/
theorem IsHermitian.le_re_trace_cfc_smul_add_smul (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hφ : ConcaveOn ℝ I φ) (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (cfc φ A).trace + b * RCLike.re (cfc φ B).trace ≤
      RCLike.re (cfc φ (a • A + b • B)).trace := by
  have h := hA.re_trace_cfc_smul_add_smul_le hB hφ.neg hAI hBI ha hb hab
  rw [cfc_neg'] at h
  simp only [Pi.neg_apply, trace_neg, map_neg] at h
  linarith

end Matrix
