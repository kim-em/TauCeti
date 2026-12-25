/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
public import TauCeti.NumberTheory.Padics.Frobenius.Norm
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The inert-prime bound for conjugate partner coefficients

Let $`K` be an imaginary quadratic field in which $`p` is inert, $`E = K(\zeta)` with $`\zeta` a
primitive $`m`th root of unity, $`n` odd, and $`\sigma` the $`K`-automorphism of $`E` with
$`\sigma \zeta = \zeta^{-p^n}`. The partner of an embedding $`f` of $`E` is
$`f \circ \sigma \circ \operatorname{conj}`, and the $`p^n`th power of $`f(x)` is within $`p^{-1}`
of the partner value whenever $`x` has a rational denominator prime to $`p`
({forward}`IsPrimitiveRoot.norm_pow_sub_apply_complexConj_le_of_inert`).

The coefficient comparison is the inert case of the source's partner-norm lemma in
[New/Derivatives/FormalGroup/ThetaProducts.lean](https://github.com/lsernau/grh-lean/blob/72fead1/New/Derivatives/FormalGroup/ThetaProducts.lean)
of lsernau/grh-lean (commit [72fead1](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207)). Adapted from Tau Ceti PR #48652 by sqrt-of-2.
-/

public section

open NumberField NumberField.IsCMField

namespace IsPrimitiveRoot

/-- Let {lean}`K` be an imaginary quadratic field in which {lean}`p` is inert (the inertia degree of
$`(p)` is $`2`), $`E = K(\zeta)` with {lean}`ζ` a primitive {lean}`m`th root of unity, {lean}`n`
odd, and {lean}`σ` the {lean}`K`-automorphism of {lean}`E` with $`\sigma \zeta = \zeta^{-p^n}`. If
$`c \cdot x` is integral for a natural number {lean}`c` prime to {lean}`p`, then for every ring hom
{lean}`f` from {lean}`E` to a normed field over $`\mathbb{Q}_p`,
$`\|f(x)^{p^n} - f(\sigma(\operatorname{conj}(x)))\| \le p^{-1}`. -/
theorem norm_pow_sub_apply_complexConj_le_of_inert {K E F : Type*}
    [Field K] [CharZero K] [IsCMField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E]
    {m p : ℕ} [NeZero m] [IsCyclotomicExtension {m} K E] [Fact p.Prime]
    [NormedField F] [NormedAlgebra ℚ_[p] F]
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) (hf : (Ideal.span {(p : 𝓞 K)}).inertiaDeg ℤ = 2)
    {n : ℕ} (hn : Odd n) (σ : E ≃ₐ[K] E) (hσ : σ ζ = (ζ ^ (p ^ n))⁻¹)
    (f : E →+* F) {x : E} {c : ℕ} {a : 𝓞 E} (ha : (c : E) * x = (a : E))
    (hc : p.Coprime c) :
    ‖f x ^ (p ^ n) - f (σ (complexConj E x))‖ ≤ (p : ℝ)⁻¹ := by
  have : IsScalarTower ℚ K E := .of_algebraMap_eq fun q ↦ by simp
  let τ := σ.restrictScalars ℚ * (complexConj E).restrictScalars ℚ
  refine f.norm_pow_sub_le_of_natCast_dvd (b := τ • a) ha ?_ hc
    (hζ.natCast_dvd_pow_sub_smul_complexConj_of_inert hf hn σ hσ a)
  simp [τ, ← ha]

end IsPrimitiveRoot
