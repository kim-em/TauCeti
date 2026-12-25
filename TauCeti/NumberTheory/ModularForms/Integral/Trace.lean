/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.NumberTheory.ModularForms.CuspComplementDescent

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral forms under restriction and trace

Let $`R \subseteq \mathbb{C}` be a subring. A modular form on $`\Gamma` is integral at every cusp
({name}`TauCeti.ModularForm.integralAtCusps`) when the $`q`-expansions of all its translates
$`f \mid \gamma`, $`\gamma \in \operatorname{SL}_2(\mathbb{Z})`, have coefficients in $`R`. This
notion does not depend on the group: for $`\Gamma' \le \Gamma`, the expansion at a cusp for
$`\Gamma'` is the expansion for $`\Gamma` in a power of $`q`, so a form is integral at every cusp
exactly when its restriction to $`\Gamma'` is
({name}`TauCeti.ModularForm.restrict_mem_integralAtCusps_iff`).

For $`\Gamma(N) \le \Gamma \le \operatorname{SL}_2(\mathbb{Z})`, the slashes $`f \mid \gamma` by
$`\gamma \in \operatorname{SL}_2(\mathbb{Z})` preserve the forms on $`\Gamma(N)` integral at every
cusp, since they only permute the cusp expansions. The trace from $`\Gamma(N)` to $`\Gamma`,
restricted back to $`\Gamma(N)`, is a sum of such slashes, so it carries integral forms to integral
forms ({forward}`TauCeti.ModularForm.traceₗ_mem_integralAtCusps`). Since the trace of the
restriction of a form on $`\Gamma` is that form times the index, spanning by integral forms passes
from $`\Gamma(N)` to $`\Gamma`
({forward}`TauCeti.ModularForm.span_integralAtCusps_eq_top_of_Gamma`).

This reduces the spanning statement that Deligne and Serre need for their lattice of forms integral
at every cusp, on $`\Gamma_1(N)`, to the principal congruence subgroup $`\Gamma(N)`, where the
rationality of $`q`-expansions at all cusps is classically stated.

## Main results

* {name}`TauCeti.ModularForm.restrict_mem_integralAtCusps_iff`: restriction to a smaller arithmetic
  subgroup preserves and reflects integrality at every cusp.
* {forward}`TauCeti.ModularForm.gammaSlashₗ_mem_integralAtCusps`: slashing by
  $`\operatorname{SL}_2(\mathbb{Z})` preserves the forms on $`\Gamma(N)` integral at every cusp.
* {forward}`TauCeti.ModularForm.traceₗ_mem_integralAtCusps`: the trace from $`\Gamma(N)` to
  $`\Gamma \supseteq \Gamma(N)` preserves integrality at every cusp.
* {forward}`TauCeti.ModularForm.mem_span_integralAtCusps_of_restrict_mem`: a form on $`\Gamma` whose
  restriction to $`\Gamma(N)` is in the span of the integral forms is in the span of the integral
  forms on $`\Gamma`.
* {forward}`TauCeti.ModularForm.span_integralAtCusps_eq_top_of_Gamma`,
  {forward}`TauCeti.ModularForm.cuspFormSubmodule_le_span_integralAtCusps_of_Gamma`: if the integral
  forms span $`M_k(\Gamma(N))`, or a space containing $`S_k(\Gamma(N))`, the same holds on
  $`\Gamma`.

## References

* P. Deligne and J.-P. Serre, _Formes modulaires de poids 1_, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.7.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Theorem 3.52.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularForm

variable {R : Subring ℂ} {k : ℤ}

variable {N : ℕ} [NeZero N]

/-- Slashing by $`\gamma \in \operatorname{SL}_2(\mathbb{Z})` preserves the forms on $`\Gamma(N)`
integral at every cusp: the expansion of $`f \mid \gamma` at the cusp $`\delta` is the expansion of
{lean}`f` at the cusp $`\gamma \delta`. -/
theorem gammaSlashₗ_mem_integralAtCusps (γ : SL(2, ℤ)) {f : ModularForm Γ(N) k}
    (hf : f ∈ integralAtCusps R Γ(N) k) : gammaSlashₗ γ f ∈ integralAtCusps R Γ(N) k := by
  rw [mem_integralAtCusps_iff_qExpansion_coeff_mem le_rfl] at hf ⊢
  intro δ n
  have hslash : ⇑(translate (gammaSlashₗ γ f) (mapGL ℝ δ)) = translate f (mapGL ℝ (γ * δ)) := by
    rw [coe_translate, coe_translate, coe_gammaSlashₗ, map_mul, SlashAction.slash_mul]
  rw [hslash]
  exact hf _ n

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

/-- *The trace preserves integrality at every cusp.* For
$`\Gamma(N) \le \Gamma \le \operatorname{SL}_2(\mathbb{Z})`, the trace to {lean}`Γ` of a form on
$`\Gamma(N)` integral at every cusp is integral at every cusp: restricted back to $`\Gamma(N)`, it
is a sum of slashes of the form by elements of {lean}`Γ`. -/
theorem traceₗ_mem_integralAtCusps (hΓ : Gamma N ≤ Γ) {f : ModularForm Γ(N) k}
    (hf : f ∈ integralAtCusps R Γ(N) k) :
    traceₗ (Γ : Subgroup (GL (Fin 2) ℝ)) f ∈ integralAtCusps R Γ k := by
  rw [← restrict_mem_integralAtCusps_iff (Subgroup.map_mono hΓ)]
  exact restrict_traceₗ_mem (E := integralAtCusps R Γ(N) k)
    (fun γ _ _ hg ↦ gammaSlashₗ_mem_integralAtCusps γ hg) hΓ hf

/-- *Integral spans descend from $`\Gamma(N)` to {lean}`Γ`.* For
$`\Gamma(N) \le \Gamma \le \operatorname{SL}_2(\mathbb{Z})`, if the restriction to $`\Gamma(N)` of a
form {lean}`f` on {lean}`Γ` is a $`\mathbb{C}`-linear combination of forms integral at every cusp,
then so is {lean}`f`, now with forms on {lean}`Γ`: {lean}`f` is the trace of its restriction,
divided by the index. -/
theorem mem_span_integralAtCusps_of_restrict_mem (hΓ : Gamma N ≤ Γ) {f : ModularForm Γ k}
    (hf : ModularForm.restrict (Subgroup.map_mono hΓ) f ∈
      Submodule.span ℂ (integralAtCusps R Γ(N) k : Set (ModularForm Γ(N) k))) :
    f ∈ Submodule.span ℂ (integralAtCusps R Γ k : Set (ModularForm Γ k)) := by
  have hle : (Submodule.span ℂ (integralAtCusps R Γ(N) k : Set (ModularForm Γ(N) k))).map
      (traceₗ (Γ : Subgroup (GL (Fin 2) ℝ))) ≤
        Submodule.span ℂ (integralAtCusps R Γ k : Set (ModularForm Γ k)) := by
    rw [Submodule.map_span_le]
    exact fun g hg ↦ Submodule.subset_span (traceₗ_mem_integralAtCusps hΓ hg)
  have htr := hle (Submodule.mem_map_of_mem hf)
  rw [traceₗ_restrict] at htr
  have hidx : (((Gamma N : Subgroup (GL (Fin 2) ℝ))).relIndex Γ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  rw [← inv_smul_smul₀ hidx f]
  exact Submodule.smul_mem _ _ htr

/-- *Spanning by integral forms passes from $`\Gamma(N)` to {lean}`Γ`.* For
$`\Gamma(N) \le \Gamma \le \operatorname{SL}_2(\mathbb{Z})`, if the forms on $`\Gamma(N)` whose
$`q`-expansions at every cusp have coefficients in {lean}`R` span $`M_k(\Gamma(N))` over
$`\mathbb{C}`, then the forms on {lean}`Γ` with this property span $`M_k(\Gamma)`. -/
theorem span_integralAtCusps_eq_top_of_Gamma (hΓ : Gamma N ≤ Γ)
    (h : Submodule.span ℂ (integralAtCusps R Γ(N) k : Set (ModularForm Γ(N) k)) = ⊤) :
    Submodule.span ℂ (integralAtCusps R Γ k : Set (ModularForm Γ k)) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_span_integralAtCusps_of_restrict_mem hΓ (h ▸ Submodule.mem_top)

/-- *Integral spans of cusp forms pass from $`\Gamma(N)` to {lean}`Γ`.* For
$`\Gamma(N) \le \Gamma \le \operatorname{SL}_2(\mathbb{Z})`, if the cusp forms on $`\Gamma(N)` lie
in the $`\mathbb{C}`-span of the forms integral at every cusp, then so do the cusp forms on
{lean}`Γ`, since restriction keeps cusp forms cuspidal. -/
theorem cuspFormSubmodule_le_span_integralAtCusps_of_Gamma (hΓ : Gamma N ≤ Γ)
    (h : cuspFormSubmodule Γ(N) k ≤
      Submodule.span ℂ (integralAtCusps R Γ(N) k : Set (ModularForm Γ(N) k))) :
    cuspFormSubmodule Γ k ≤ Submodule.span ℂ (integralAtCusps R Γ k : Set (ModularForm Γ k)) :=
  fun _ hf ↦ mem_span_integralAtCusps_of_restrict_mem hΓ
    (h (restrict_mem_cuspFormSubmodule (Subgroup.map_mono hΓ) hf))

end TauCeti.ModularForm
