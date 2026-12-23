/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import scripts.DocRoles

set_option doc.verso true

/-!
# The real period of an elliptic curve over $`\mathbb{Q}` under an isogeny

Let $`\varphi : E_1 \to E_2` be an isogeny of elliptic curves over $`\mathbb{Q}`, pulling the
invariant differential back as $`\varphi^*\omega_2 = c\,\omega_1` with $`c \in \mathbb{Q}`. The real
period $`\Omega(E)` that enters the Birch–Swinnerton-Dyer quotient is the real period of a global
minimal equation ({name}`WeierstrassCurve.minimalRealPeriod`), while $`E_1` and $`E_2` are arbitrary
equations. If $`C_1` and $`C_2` carry them to globally minimal equations, with scaling factors
$`u_1` and $`u_2`, then
$`|c u_2 / u_1| \, \Omega(E_1) \cdot [E_2(\mathbb{R}) : \varphi(E_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(E_2)`.
A change of variables with scaling factor $`u` pulls the invariant differential back to $`u` times
the invariant differential
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange")}`TauCeti.Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential`),
so $`c u_2 / u_1` is the constant of $`\varphi` read between the global minimal equations of $`E_1`
and $`E_2`.

## Main results

* {forward}`TauCeti.Isogeny.abs_mul_minimalRealPeriod_mul_index_eq_card_ker_mul`: *the real period
  of an elliptic curve over $`\mathbb{Q}` under an isogeny*,
  $`|c u_2 / u_1| \, \Omega(E_1) \cdot [E_2(\mathbb{R}) : \varphi(E_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(E_2)`.
* {forward}`TauCeti.Isogeny.abs_mul_minimalRealPeriod_mul_index_eq_card_ker_mul_of_isGlobalMinimal`:
  the same between globally minimal equations,
  $`|c| \, \Omega(E_1) \cdot [E_2(\mathbb{R}) : \varphi(E_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(E_2)`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.1, III.5 and
  VIII.8.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. reine angew. Math. 217 (1965), 180–199: the transformation of the real
  period under an isogeny, used in the isogeny invariance of the Birch–Swinnerton-Dyer quotient.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

variable {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]

/-- *The real period of an elliptic curve over $`\mathbb{Q}` under an isogeny.* Let
$`\varphi : E_1 \to E_2` be an isogeny over $`\mathbb{Q}` with $`\varphi^*\omega_2 = c\,\omega_1`,
and let {lean}`C₁`, {lean}`C₂` be changes of variables carrying {lean}`E₁`, {lean}`E₂` to globally
minimal equations, with scaling factors $`u_1`, $`u_2`. Then
$`|c u_2 / u_1| \, \Omega(E_1) \cdot [E_2(\mathbb{R}) : \varphi(E_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(E_2)`,
where $`\Omega` is the real period of a global minimal equation and the index and the kernel are
those of the base change of {lean}`φ` on real points. -/
theorem abs_mul_minimalRealPeriod_mul_index_eq_card_ker_mul (φ : Isogeny E₁.toAffine E₂.toAffine)
    {c : ℚ} (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    {C₁ C₂ : VariableChange ℚ} (hC₁ : IsGlobalMinimal ℤ (C₁ • E₁))
    (hC₂ : IsGlobalMinimal ℤ (C₂ • E₂)) :
    |((c * C₂.u / C₁.u : ℚ) : ℝ)| * E₁.minimalRealPeriod *
        (Hom.ofIsogeny (φ.baseChange ℝ)).pointMapHom.range.index =
      Nat.card (Hom.ofIsogeny (φ.baseChange ℝ)).pointMapHom.ker * E₂.minimalRealPeriod := by
  have h := abs_mul_realPeriod_mul_index_eq_card_ker_mul (φ.baseChange ℝ)
    (map_pullbackDifferential_invariantDifferential_eq_smul φ (algebraMap ℚ ℝ) hc)
  have hu₁ : ((C₁.u : ℚ) : ℝ) ≠ 0 := by exact_mod_cast C₁.u.ne_zero
  rw [E₁.minimalRealPeriod_eq_abs_mul hC₁, E₂.minimalRealPeriod_eq_abs_mul hC₂]
  rw [eq_ratCast] at h
  push_cast
  rw [abs_div, abs_mul]
  -- the scaling factor `|u₁|` cancels, and `|u₂|` multiplies both sides of the real formula
  calc _ = |((C₂.u : ℚ) : ℝ)| * (|(c : ℝ)| * ((E₁.baseChange ℝ).realPeriod) *
        (Hom.ofIsogeny (φ.baseChange ℝ)).pointMapHom.range.index) := by
        field_simp [abs_ne_zero.mpr hu₁]
    _ = _ := by rw [h]; ring

/-- *The real period of an elliptic curve over $`\mathbb{Q}` under an isogeny between global minimal
equations.* If $`\varphi : E_1 \to E_2` is an isogeny over $`\mathbb{Q}` between globally minimal
equations with $`\varphi^*\omega_2 = c\,\omega_1`, then
$`|c| \, \Omega(E_1) \cdot [E_2(\mathbb{R}) : \varphi(E_1(\mathbb{R}))] = \#\ker \varphi(\mathbb{R}) \cdot \Omega(E_2)`.
-/
theorem abs_mul_minimalRealPeriod_mul_index_eq_card_ker_mul_of_isGlobalMinimal
    (φ : Isogeny E₁.toAffine E₂.toAffine) {c : ℚ}
    (hc : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      c • invariantDifferential E₁.toAffine)
    (h₁ : IsGlobalMinimal ℤ E₁) (h₂ : IsGlobalMinimal ℤ E₂) :
    |(c : ℝ)| * E₁.minimalRealPeriod *
        (Hom.ofIsogeny (φ.baseChange ℝ)).pointMapHom.range.index =
      Nat.card (Hom.ofIsogeny (φ.baseChange ℝ)).pointMapHom.ker * E₂.minimalRealPeriod := by
  rw [h₁.minimalRealPeriod_eq, h₂.minimalRealPeriod_eq]
  simpa only [eq_ratCast] using abs_mul_realPeriod_mul_index_eq_card_ker_mul (φ.baseChange ℝ)
    (map_pullbackDifferential_invariantDifferential_eq_smul φ (algebraMap ℚ ℝ) hc)

end TauCeti.Isogeny

end
