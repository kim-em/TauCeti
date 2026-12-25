/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Basic
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import scripts.DocRoles

set_option doc.verso true

/-!
# Cusp forms descend through the level-raising operator

{module}`TauCeti.NumberTheory.ModularForms.Degeneracy` has a Descent section, which answers the
question the conductor theorem asks: given only that the _level-raise_ $`V_d f` is a form, what can
be said about $`f` itself? Two of the three conditions a form must satisfy are answered there — the
transformation law by
{name (full := TauCeti.slash_conjScale_eq_smul_of_slash_scaleGL)}`slash_conjScale_eq_smul_of_slash_scaleGL`,
and holomorphy by
{name (full := TauCeti.mdifferentiable_of_comp_scaleGL_smul)}`mdifferentiable_of_comp_scaleGL_smul`.
The third, vanishing at the cusps, is not: the whole file mentions {name}`IsCusp` once. This file
supplies that missing third member, and then closes the loop: with all three conditions in hand,
$`f` itself bundles into a {name}`CuspForm` of the lowered level $`\Gamma_1(N / l)`.

## The one geometric input

Everything rests on the fact that $`\operatorname{diag}(d, 1)^{-1} \cdot A` carries $`\infty` to a
cusp, for any $`A \in \operatorname{SL}(2, \mathbb{Z})`. That is _not_ a computation: the matrix is
rational, and rational matrices carry cusps to cusps — {name}`IsCusp.smul_map_ratCast`, already in
{module}`TauCeti.NumberTheory.ModularForms.Cusps.Rat.Basic`. The matrix $`\operatorname{diag}(d, 1)`
over $`\mathbb{Q}` is {forward_lean}`HeckeRing.GLn.natDiagGL 2 ![d, 1]`, and
{module}`TauCeti.NumberTheory.ModularForms.Degeneracy` supplies its pushforward to
$`\operatorname{scaleGL}(d)`
({name (full := TauCeti.map_natDiagGL_d_one_eq_scaleGL)}`map_natDiagGL_d_one_eq_scaleGL`).

## Main results

* {forward}`TauCeti.isCusp_inv_scaleGL_mul_mapGL_smul_infty`:
  $`\operatorname{diag}(d, 1)^{-1} \cdot A` sends $`\infty` to a cusp of any arithmetic subgroup.
* {forward}`TauCeti.isZeroAtImInfty_slash_inv_scaleGL_mul_mapGL`: a cusp form therefore vanishes at
  $`i\infty` after slashing by $`\operatorname{diag}(d, 1)^{-1} \cdot A`.
* {forward}`TauCeti.isZeroAt_of_smul_slash_scaleGL_eq`: *vanishing at the cusps descends* — if the
  level-raise of $`f` is a cusp form for any arithmetic subgroup, then $`f` vanishes at every cusp
  of any arithmetic subgroup.
* {forward}`TauCeti.slash_scaleGL_mem_functionCharSpace_of_mem_cuspFormCharSpace`: the nebentypus
  relation of the level-raise, read off $`f \mid_k \operatorname{diag}(l, 1)` with the normalizing
  scalar cancelled, as membership in {name}`TauCeti.functionCharSpace`.
* {forward}`TauCeti.cuspFormOfSmulSlashScaleGL`, {forward}`TauCeti.coe_cuspFormOfSmulSlashScaleGL`:
  *the descent bundle* — $`f` as a cusp form of level $`\Gamma_1(N / l)`, and its underlying
  function.

## Provenance

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/Eigenforms/ConductorTheorem.lean][ConductorTheorem], Chris Birkbeck, Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]), lines 354–486 and 500–541, whose the
source's theorem that vanishing at the cusps descends from the level-raise (:471) and the source's
Case A cusp-form theorem of the conductor theorem (:511) are the two theorems this file is built
around.

Statements only, and four of the first window's nine declarations are not reproduced at all:

* the source's cuspWitnessLevelRaiseInv (:354), its private helper the source's lemma on the first
  column of that witness (:360) and the source's lemma that the gcd of the first column of the
  level-raise is nonzero build an explicit $`\operatorname{SL}(2, \mathbb{Z})` witness by
  {name}`Classical.choose` over {name}`IsCoprime.exists_SL2_col`, because the source proves the cusp
  condition through mathlib's {name}`isCusp_SL2Z_iff'` (the
  $`\operatorname{SL}(2, \mathbb{Z})`-orbit criterion). Mathlib also offers {name}`isCusp_SL2Z_iff`,
  which says the cusps of $`\operatorname{SL}(2, \mathbb{Z})` are exactly
  $`\mathbb{P}^1(\mathbb{Q})`, and {name}`isCusp_SL2Z_iff'` is _derived_ from it by manufacturing
  that witness internally. Routing through rationality instead — {name}`IsCusp.smul_map_ratCast` —
  discharges the cusp condition with no witness, no {name}`Classical.choose`, and no gcd arithmetic.
* the source's lemma characterizing vanishing at $`i\infty` after slashing in terms of the
  level-raise (:425) is one rewrite of what this repository already has as
  {name (full := TauCeti.slash_scaleGL_slash_mapGL)}`slash_scaleGL_slash_mapGL`, so it is inlined
  rather than named.

Of the second window's three declarations, one is likewise not reproduced:

* the source's lemma equating membership of a cusp form and of its underlying modular form in the
  character spaces (:500) moves the character-space hypothesis from the cusp form to its underlying
  modular form, because the source's transformation law is stated for a {name}`ModularForm`. This
  repository's
  {name (full := TauCeti.slash_mapGL_eq_self_of_mem_Gamma1_div)}`slash_mapGL_eq_self_of_mem_Gamma1_div`
  asks instead for the nebentypus relation of the bare function, membership in
  {forward_lean (ns := TauCeti)}`functionCharSpace`, so the bridge is the coercion
  {name (full := TauCeti.coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace)}`coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace`
  followed by a scalar cancellation, and it is
  {forward (full := TauCeti.slash_scaleGL_mem_functionCharSpace_of_mem_cuspFormCharSpace)}`slash_scaleGL_mem_functionCharSpace_of_mem_cuspFormCharSpace`
  below.

The source is phrased over its own levelRaiseFun and levelRaiseMatrix, neither of which exists here;
the statements below use {forward_lean (ns := TauCeti)}`scaleGL` and the hypothesis shape
$`g = d^{1 - k} \cdot (f \mid_k \operatorname{scaleGL}(d))` that
{name (full := TauCeti.smul_slash_scaleGL_eq)}`smul_slash_scaleGL_eq` was written to be rewritten
with. The source also carries its character as a Mathlib Dirichlet character $`\chi` modulo $`N`
with values in $`\mathbb{C}` and phrases Case A over $`\chi` factoring through modulus $`N / l`;
here the character is the units homomorphism
{forward_lean}`(ZMod N)ˣ →* ℂˣ` that {forward_lean (ns := TauCeti)}`cuspFormCharSpace` is indexed
by, and the descent hypothesis is triviality on the kernel of {name}`ZMod.unitsMap`, which is the
form
{name (full := TauCeti.slash_mapGL_eq_self_of_mem_Gamma1_div)}`slash_mapGL_eq_self_of_mem_Gamma1_div`
already takes.

## References

* {cite "miyake1989"}[Miyake, _Modular forms_], Theorem 4.6.4.

[ConductorTheorem]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup OnePoint

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {d : ℕ} [NeZero d]

/-- *$`\operatorname{diag}(d, 1)^{-1} \cdot A` carries $`\infty` to a cusp.* For any
$`A \in \operatorname{SL}(2, \mathbb{Z})` and any arithmetic subgroup, the point
$`(\operatorname{diag}(d, 1)^{-1} \cdot A) \cdot \infty` is a cusp.

The matrix is rational, and that is the whole proof: {name}`IsCusp.smul_map_ratCast` carries the
cusp $`\infty` along it. The source instead exhibits an explicit $`\operatorname{SL}(2, \mathbb{Z})`
matrix with the same first column; nothing here needs one. -/
lemma isCusp_inv_scaleGL_mul_mapGL_smul_infty (d : ℕ) [NeZero d] (A : SL(2, ℤ))
    (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] :
    IsCusp ((((scaleGL d)⁻¹ : GL (Fin 2) ℝ) * (mapGL ℝ A : GL (Fin 2) ℝ)) •
      (∞ : OnePoint ℝ)) Γ := by
  have hinfty : IsCusp (∞ : OnePoint ℝ) Γ :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mpr (isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩)
  have := hinfty.smul_map_ratCast
    ((HeckeRing.GLn.natDiagGL 2 ![d, 1])⁻¹ * (mapGL ℚ A : GL (Fin 2) ℚ))
  rwa [map_mul, map_inv, map_natDiagGL_d_one_eq_scaleGL, A.map_mapGL] at this

variable {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

/-- A cusp form vanishes at $`i\infty` after slashing by $`\operatorname{diag}(d, 1)^{-1} \cdot A`,
because that matrix sends $`\infty` to a cusp and {name}`CuspFormClass.zero_at_cusps` covers every
cusp.

Nothing here is specific to a level: the cusp condition above holds for _any_ arithmetic subgroup,
and {name (full := CuspFormClass.zero_at_cusps)}`zero_at_cusps` asks only that {lean}`g` be a cusp
form for the same one. Stated over {name}`CuspFormClass` so it applies to {name}`CuspForm` and to
anything else carrying that class. -/
lemma isZeroAtImInfty_slash_inv_scaleGL_mul_mapGL {Γ' : Subgroup (GL (Fin 2) ℝ)}
    [Γ'.IsArithmetic] [CuspFormClass F Γ' k] (d : ℕ) [NeZero d] (g : F) (A : SL(2, ℤ)) :
    IsZeroAtImInfty (⇑g ∣[k] (((scaleGL d)⁻¹ : GL (Fin 2) ℝ) * (mapGL ℝ A : GL (Fin 2) ℝ))) :=
  CuspFormClass.zero_at_cusps g (isCusp_inv_scaleGL_mul_mapGL_smul_infty d A Γ') _ rfl

/-- *Vanishing at the cusps descends through $`V_d`.* If the level-raise of {lean}`f` is a cusp form
— for _any_ arithmetic subgroup — then {lean}`f` vanishes at every cusp of any arithmetic subgroup.

The two subgroups are independent and neither is a level of {lean}`f`: {lean}`Γ'` is where {lean}`g`
is a cusp form, and {lean}`Γ` is where the cusp {lean}`c` lives. {lean}`f` itself is only a
function, which is the situation the conductor theorem is in.

With the transformation law ({name}`slash_conjScale_eq_smul_of_slash_scaleGL`) and holomorphy
({name}`mdifferentiable_of_comp_scaleGL_smul`) of
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.Degeneracy`'s Descent section, this is the
third and last condition needed to exhibit {lean}`f` as a cusp form of the lower level. -/
theorem isZeroAt_of_smul_slash_scaleGL_eq {Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ'.IsArithmetic]
    [CuspFormClass F Γ' k] (d : ℕ) [NeZero d] (f : ℍ → ℂ) (g : F)
    (hg : ⇑g = (d : ℂ) ^ (1 - k) • (f ∣[k] scaleGL d))
    (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] {c : OnePoint ℝ} (hc : IsCusp c Γ) :
    IsZeroAt c f k := by
  have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mp hc
  rw [isZeroAt_iff_exists_SL2Z hcSL]
  obtain ⟨A, hA⟩ := isCusp_SL2Z_iff'.mp hcSL
  refine ⟨A, hA.symm, ?_⟩
  rw [ModularForm.SL_slash]
  -- `g` slashed by `diag(d, 1)⁻¹ · A` is `d ^ (1 - k)` times `f` slashed by `A`: the two
  -- `diag(d, 1)` factors cancel, and the normalizing scalar passes through both slashes because
  -- every matrix in sight has positive determinant.
  have hd : ((d : ℂ) ^ (1 - k)) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have hkey : ⇑g ∣[k] (((scaleGL d)⁻¹ : GL (Fin 2) ℝ) * (mapGL ℝ A : GL (Fin 2) ℝ)) =
      ((d : ℂ) ^ (1 - k)) • (f ∣[k] (mapGL ℝ A : GL (Fin 2) ℝ)) := by
    rw [SlashAction.slash_mul, hg, _root_.ModularForm.smul_slash,
      σ_eq_refl_of_det_pos (by simpa using val_det_scaleGL_pos (d := d)),
      ContinuousAlgEquiv.refl_apply, ← SlashAction.slash_mul, mul_inv_cancel,
      SlashAction.slash_one, _root_.ModularForm.smul_slash,
      σ_mapGL_real_eq_refl, ContinuousAlgEquiv.refl_apply]
  have := (isZeroAtImInfty_slash_inv_scaleGL_mul_mapGL d g A).smul ((d : ℂ) ^ (1 - k))⁻¹
  rwa [hkey, smul_smul, inv_mul_cancel₀ hd, one_smul] at this

/-! ### The descent bundle -/

/-- *The nebentypus relation descends to the level-raised function.* If a cusp form {lean}`g` of
level {lean}`N` lies in the {lean}`χ`-eigenspace and is the level-raise of {lean}`f`, then
$`f \mid_k \operatorname{diag}(l, 1)` satisfies the classical nebentypus relation for {lean}`χ` on
the nose, that is, it lies in {lean}`TauCeti.functionCharSpace k χ`.

This is the hypothesis {name}`slash_mapGL_eq_self_of_mem_Gamma1_div` asks for. -/
lemma slash_scaleGL_mem_functionCharSpace_of_mem_cuspFormCharSpace {l N : ℕ} [NeZero l] {k : ℤ}
    {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ} {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hgχ : g ∈ cuspFormCharSpace k χ) (hg : ⇑g = (l : ℂ) ^ (1 - k) • (f ∣[k] scaleGL l)) :
    f ∣[k] scaleGL l ∈ functionCharSpace k χ :=
  -- `functionCharSpace` is a `ℂ`-submodule, so the nonzero normalizing scalar `l ^ (1 - k)`
  -- relating `g` to `f ∣[k] diag(l, 1)` cancels from the membership of `⇑g`
  ((functionCharSpace k χ).smul_mem_iff (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne l)))).mp
    (hg ▸ (coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace k χ g).mpr hgχ)

/-- *The conductor descent, bundled.* If the level-raise of {lean}`f` is a cusp form {lean}`g` of
level {lean}`N` whose nebentypus {lean}`χ` is trivial on the kernel of
{lean}`(ZMod N)ˣ → (ZMod (N / l))ˣ`, and if {lean}`f` is $`T`-periodic, then {lean}`f` is itself a
cusp form of the _lowered_ level $`\Gamma_1(N / l)`. -/
noncomputable def cuspFormOfSmulSlashScaleGL (l N : ℕ) [NeZero l] [NeZero N] (hlN : l ∣ N) (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : ∀ u : (ZMod N)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u = 1 → χ u = 1) (f : ℍ → ℂ)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hgχ : g ∈ cuspFormCharSpace k χ)
    (hg : ⇑g = (l : ℂ) ^ (1 - k) • (f ∣[k] scaleGL l))
    (hT : f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f) :
    CuspForm ((Gamma1 (N / l)).map (mapGL ℝ)) k where
  -- this is what the `Descent` section of `Degeneracy.lean` and the cusp result above were
  -- built for: the three cusp-form fields are exactly the three descent statements
  toFun := f
  slash_action_eq' _ hγ := by
    obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hγ
    exact slash_mapGL_eq_self_of_mem_Gamma1_div l N hlN k χ hχ f
      (slash_scaleGL_mem_functionCharSpace_of_mem_cuspFormCharSpace hgχ hg) hT δ hδ
  holo' := mdifferentiable_of_comp_scaleGL_smul (d := l) (f := f) <| by
    rw [← smul_slash_scaleGL_eq k f, ← hg]
    exact CuspFormClass.holo g
  zero_at_cusps' hc := by
    have : NeZero (N / l) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hlN) (NeZero.pos l)).ne'⟩
    exact isZeroAt_of_smul_slash_scaleGL_eq l f g hg _ hc

/-- The bundled {name}`cuspFormOfSmulSlashScaleGL` has underlying function {lean}`f`. -/
@[simp]
lemma coe_cuspFormOfSmulSlashScaleGL (l N : ℕ) [NeZero l] [NeZero N] (hlN : l ∣ N) (k : ℤ)
    (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : ∀ u : (ZMod N)ˣ, ZMod.unitsMap (Nat.div_dvd_of_dvd hlN) u = 1 → χ u = 1) (f : ℍ → ℂ)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (hgχ : g ∈ cuspFormCharSpace k χ)
    (hg : ⇑g = (l : ℂ) ^ (1 - k) • (f ∣[k] scaleGL l))
    (hT : f ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = f) :
    ⇑(cuspFormOfSmulSlashScaleGL l N hlN k χ hχ f g hgχ hg hT) = f :=
  -- deliberately `(rfl)` rather than `rfl`: `cuspFormOfSmulSlashScaleGL` is not `@[expose]`, so
  -- the parentheses opt out of exporting the definitional equality, which this lemma itself
  -- replaces downstream. Same convention as `ModularForm.coe_ofSlashInvariant` in `Basic.lean`.
  (rfl)

end TauCeti

end
