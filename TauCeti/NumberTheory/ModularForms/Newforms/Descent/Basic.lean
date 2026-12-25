/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.QSupport

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent along a $`q`-support condition

A cusp form of level $`\Gamma_1(N)` whose period-one $`q`-expansion is supported on the multiples of
$`l` is $`\tau \mapsto f(l\tau)` for a function $`f` invariant under the weight-$`k` slash action of
$`T`.

This is the converse half of the Atkin–Lehner description of the old subspace:
{module}`TauCeti.NumberTheory.ModularForms.Newforms.QSupport` shows that a level-raise is
$`q`-supported on multiples of $`l`, and this file recovers a preimage from that support condition
alone. The preimage is only a function — its invariance under all of $`\Gamma_1(N/l)` is what the
conductor dichotomy goes on to establish — so the statement is about $`\mathbb{H} \to \mathbb{C}`,
and
{name (scope := "TauCeti.NumberTheory.ModularForms.Degeneracy")}`TauCeti.Degeneracy.smul_slash_scaleGL_eq`
is what phrases $`\tau \mapsto f(l\tau)` as the renormalised slash
$`l^{1-k} \cdot (f \mid_k \operatorname{diag}(l, 1))` that
{name (full := TauCeti.CuspForm.levelRaise)}`levelRaise` uses.

Invariance under $`T` is where the support condition is spent: translating by $`1 / l` multiplies
the $`n`-th $`q`-power by a primitive $`l`-th root of unity raised to $`n`, which is $`1` exactly on
the multiples of $`l`, and those are the only indices carrying a nonzero coefficient.

Neither the cusp condition nor the congruence level is used, and neither is the group. What the
argument asks of $`g` is exactly what {name}`UpperHalfPlane.hasSum_qExpansion` asks: that
{forward_lean (ns := TauCeti)}`g ∘ UpperHalfPlane.ofComplex` have period $`1`, that $`g` be
holomorphic, and that it be bounded at $`i\infty`. So the theorem is stated for a bare
$`g : \mathbb{H} \to \mathbb{C}` carrying those three hypotheses, and $`\Gamma_1(N)` enters only in
the cusp-form specialisation, which supplies them from the form class — period $`1` through
{name}`TauCeti.one_mem_strictPeriods_Gamma1_map`, and boundedness through the
$`\operatorname{Fact}(\operatorname{IsCusp}(\infty, \_))` that {name}`ModularFormClass.bdd_at_infty`
asks for.

## Main results

* {forward}`TauCeti.exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_isSupportedOnDvd`: the descent,
  for any period-one holomorphic function bounded at $`i\infty`.
* {forward}`CuspForm.exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_qExpansionSupportedOnDvd`: its
  $`\Gamma_1(N)` specialisation to cusp forms, in the shape the Atkin–Lehner old-subspace argument
  consumes.

## Provenance

Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Chris Birkbeck, Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f],
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Newforms.lean][Newforms] — the theorem
asserting that a level-raise preimage exists when the coefficient support lies on multiples and its
three private helpers. The source's $`\operatorname{levelRaiseMatrix}(l)` is this repository's
$`\operatorname{scaleGL}(l)` and its $`\operatorname{levelRaiseFun}(l, k, f)` is
$`l^{1-k} \cdot (f \mid_k \operatorname{scaleGL}(l))`, so neither is ported again. The source's
$`1 < l` and $`l \mid N` hypotheses are dropped: neither is used, as the underscores on them record.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.6.
* {cite "miyake1989"}[Miyake, _Modular forms_], §4.6.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[Newforms]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Newforms.lean
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularForm

open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

variable {l : ℕ} [NeZero l]

/-- The scaled-down function is $`T`-invariant, by uniqueness of the $`q`-expansion sum. -/
private lemma slash_T_eq_of_support (k : ℤ) {g : ℍ → ℂ}
    (hper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff g)
    (hbdd : IsBoundedAtImInfty g)
    (hg : ∀ n : ℕ, ¬ l ∣ n → (qExpansion 1 g).coeff n = 0) :
    (fun τ ↦ g ((scaleGL l)⁻¹ • τ)) ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) =
      fun τ ↦ g ((scaleGL l)⁻¹ • τ) := by
  funext τ
  -- `slash_T_zpow_apply` is stated at a *power* of `T` inside `SL(2, ℤ)`, while the statement
  -- above names the generator in `GL (Fin 2) ℝ`; `T = T ^ 1` under `coe_GL_eq_mapGL` is the
  -- one rewrite that reconciles the two spellings, and no lemma states it at `T` itself.
  rw [show (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) =
      ((ModularGroup.T ^ (1 : ℤ) : SL(2, ℤ)) : GL (Fin 2) ℝ) by
        rw [zpow_one, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL],
    ← ModularForm.SL_slash, ModularForm.slash_T_zpow_apply, Int.cast_one,
    inv_scaleGL_smul_vadd]
  set σ : ℍ := (scaleGL l)⁻¹ • τ
  have key := UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd
  have Hσ' := key (((1 : ℝ) / (l : ℝ)) +ᵥ σ)
  rw [funext (smul_qParam_pow_shift_eq hg σ)] at Hσ'
  exact ((key σ).unique Hσ').symm

/-- *Descent along a $`q`-support condition.* A function whose period-one $`q`-expansion is
supported on the multiples of {lean}`l` is the renormalised slash by $`\operatorname{diag}(l, 1)` of
a function invariant under the weight-{lean}`k` slash action of $`T`.

The hypotheses are exactly the three that {name}`UpperHalfPlane.hasSum_qExpansion` needs — period
$`1` after {name}`ofComplex`, holomorphy, and boundedness at $`i\infty` — so no group, no slash
invariance beyond that single period, and no cusp condition enter. -/
theorem exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_isSupportedOnDvd (k : ℤ) {g : ℍ → ℂ}
    (hper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) 1) (hhol : MDiff g)
    (hbdd : IsBoundedAtImInfty g) (hg : PowerSeries.IsSupportedOnDvd l (qExpansion 1 g)) :
    ∃ f : ℍ → ℂ, g = (l : ℂ) ^ (1 - k) • (f ∣[k] scaleGL l) ∧
      f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f := by
  refine ⟨fun τ ↦ g ((scaleGL l)⁻¹ • τ), ?_,
    slash_T_eq_of_support k hper hhol hbdd (PowerSeries.isSupportedOnDvd_iff.1 hg)⟩
  rw [smul_slash_scaleGL_eq]
  funext τ
  rw [inv_smul_smul]

end TauCeti

namespace CuspForm

open TauCeti UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

variable {N l : ℕ} [NeZero l] {k : ℤ}

/-- *Descent along a $`q`-support condition, for cusp forms.* The specialisation of
{name}`TauCeti.exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_isSupportedOnDvd` at a
{name}`CuspForm` and this repository's {name}`QExpansionSupportedOnDvd`, which is the shape the
Atkin–Lehner old-subspace argument consumes. The three analytic hypotheses come from the form class,
period $`1` at $`\Gamma_1(N)` from {name}`TauCeti.one_mem_strictPeriods_Gamma1_map`. -/
theorem exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_qExpansionSupportedOnDvd
    (g : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hg : QExpansionSupportedOnDvd l g) :
    ∃ f : ℍ → ℂ, (⇑g : ℍ → ℂ) = (l : ℂ) ^ (1 - k) • (f ∣[k] scaleGL l) ∧
      f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f :=
  have h1 := one_mem_strictPeriods_Gamma1_map N
  have : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨((Gamma1 N).map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
  exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_isSupportedOnDvd k
    (SlashInvariantFormClass.periodic_comp_ofComplex g h1) (ModularFormClass.holo g)
    (ModularFormClass.bdd_at_infty g) (qExpansionSupportedOnDvd_iff.1 hg)

end CuspForm

end
