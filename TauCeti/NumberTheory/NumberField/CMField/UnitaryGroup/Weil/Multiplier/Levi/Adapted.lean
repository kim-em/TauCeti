/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.WeilData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.Levi.Phase
import scripts.DocRoles

set_option doc.verso true

/-!
# Multipliers of Levi elements conjugated by an adapted point

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`, for a CM
field $`E` with Weil data $`W` containing primitive fourth and seventh roots of unity. There is a
point $`\gamma` adapted to $`D` at $`t = 1` such that the Weil multiplier of every conjugated adelic
Levi element is $`\Delta(\gamma^{-1} m(a, g_0) \gamma) = r \Delta(g_0)` with
$`r \upsilon(\det a) \ge 0`, where $`\upsilon` is the splitting character of $`W`. This fixes the
phase of the scalar by which $`m(a, g_0)` acts on the zero term.

## Main results

* {forward}`TauCeti.IsotropicSplitting.exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul`.

## References

Ported from the private
[New.Space.Splitting.exists_norm_sq_and_phase_of_zeroTerm_omega_levi][ThetaInvariance-337] in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[ThetaInvariance-337]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean#L337
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇ in
/-- There is an element $`\gamma` of the adelic unitary group adapted to {lean}`D` at $`t = 1` such
that the Weil multiplier of every conjugated Levi element is
$`\Delta(\gamma^{-1} m(a, g_0) \gamma) = r \Delta(g_0)` for some $`r` with
$`r \upsilon(\det a) \ge 0`, where $`\upsilon` is the splitting character of the Weil data and
$`\det a` the idele $`(\det a_{\infty}, \det a_f)`. Here {lean}`E` contains primitive fourth and
seventh roots of unity. -/
theorem exists_isAdapted_one_weilMultiplier_inv_mul_adelicLevi_mul :
    ∃ γ : adelicUnitaryGroup E s, D.IsAdapted γ 1 ∧
      ∀ x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀, ∃ r : ℂ,
        W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ) = r * W.weilMultiplier x.2 ∧
        0 ≤ r * (W.υ (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) : ℂ) := by
  -- The adapted point whose frame is `diag(x_H, 1)` for the hyperbolic space `H_p` of the
  -- integral pair `c`, `ε`; the factor `r` is the multiplier of the Levi element of `H_p`.
  obtain ⟨c, ε, hc, hε, hcO, hεO, γ, hγ, e, hs, hγ₁, hγ₂⟩ :=
    D.exists_isAdapted_of_isPrimitiveRoot W h₄ h₇ 1
  rw [adelicFramesAt_one_one] at hγ₁ hγ₂
  exact ⟨γ, hγ, fun x ↦ ⟨_, D.weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic W hc hε
    (FramedHermitianSpace.standard E Empty) hs hγ₁ hγ₂ x,
    weilMultiplier_adelicLevi_hyperbolic_mul_upsilon_nonneg hc hε _ W hcO hεO x.1⟩⟩

end TauCeti.IsotropicSplitting
