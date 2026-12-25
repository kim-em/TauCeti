/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import scripts.DocRoles

set_option doc.verso true

/-!
# The transformation of $`\eta(\delta \tau)`

For a positive integer $`\delta` and
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})` with
$`\delta \mid c`, the matrix
$`\gamma_{\delta} = \begin{pmatrix} a & \delta b \\ c / \delta & d \end{pmatrix}` is the conjugate
{forward_lean}`TauCeti.conjScale δ γ (c / δ)` of $`\gamma` by $`\operatorname{diag}(\delta, 1)`. It
sends $`\delta \tau` to $`\delta \cdot \gamma \tau` ({name}`TauCeti.conjScale_smul_scaleGL_smul`)
and has the same automorphy factor $`c \tau + d` at $`\delta \tau` as $`\gamma` at $`\tau`
({name}`TauCeti.denom_conjScale_scaleGL_smul`), so the transformation law of $`\eta` at
$`\gamma_{\delta}` gives
$`\eta(\delta \cdot \gamma \tau) = \varepsilon(\gamma_{\delta}) \sqrt{c \tau + d} \eta(\delta \tau)`.

## Main results

* {forward}`TauCeti.ModularForm.eta_natCast_mul_smul`:
  $`\eta(\delta \cdot \gamma \tau) = \varepsilon(\gamma_{\delta}) \sqrt{c \tau + d} \eta(\delta \tau)`
  when $`\delta \mid c`.

## References

* T. M. Apostol, _Modular Functions and Dirichlet Series in Number Theory_, 2nd ed., GTM 41,
  Theorem 3.4, for the transformation law of $`\eta`.
-/

public section

open UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti.ModularForm

/-- *The transformation of $`\eta(\delta \tau)`*: if $`\delta > 0` divides the lower-left entry
$`c = \delta c'` of
$`\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`, then
$`\eta(\delta \cdot \gamma \tau) = \varepsilon(\gamma_{\delta}) \sqrt{c \tau + d} \eta(\delta \tau)`
on the upper half-plane, where
$`\gamma_{\delta} = \begin{pmatrix} a & \delta b \\ c' & d \end{pmatrix}` is the conjugate
{forward_lean}`conjScale δ γ c'` of {lean}`γ` by $`\operatorname{diag}(\delta, 1)`. -/
theorem eta_natCast_mul_smul {δ : ℕ} (hδ : 0 < δ) (γ : SL(2, ℤ)) {c : ℤ} (hc : γ 1 0 = δ * c)
    (τ : ℍ) :
    η (δ * (γ • τ : ℍ)) =
      etaMultiplier (conjScale δ γ c hc) * Complex.sqrt ((γ 1 0 : ℂ) * τ + γ 1 1) * η (δ * τ) := by
  have : NeZero δ := ⟨hδ.ne'⟩
  have hden : ((conjScale δ γ c hc 1 0 : ℤ) : ℂ) * (scaleGL δ • τ : ℍ) + conjScale δ γ c hc 1 1 =
      (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [← ModularGroup.denom_mapGL, ← ModularGroup.denom_mapGL, denom_conjScale_scaleGL_smul]
  have h := eta_smul (conjScale δ γ c hc) (scaleGL δ • τ)
  rwa [conjScale_smul_scaleGL_smul, hden, coe_scaleGL_smul, coe_scaleGL_smul] at h

end TauCeti.ModularForm
