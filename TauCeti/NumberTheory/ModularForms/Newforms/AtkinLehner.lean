/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ConductorDichotomy
public import TauCeti.NumberTheory.ModularForms.Newforms.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Descent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A form with a periodic level-$`l` descent is old

Let $`l` be a divisor of $`N` other than $`1`, and let $`\varphi : \mathbb{H} \to \mathbb{C}` be
invariant under the weight-$`k` slash action of $`T`. If the level-raise
$`l^{1-k} \cdot (\varphi \mid_k \operatorname{diag}(l, 1))` is a cusp form $`f` of level
$`\Gamma_1(N)` lying in the nebentypus space $`S_k(N, \chi)`, then $`f` is old.

{module}`TauCeti.NumberTheory.ModularForms.ConductorDichotomy` proves Miyake's Theorem 4.6.4 under
exactly those hypotheses: _either_ $`\chi` factors through $`N / l` and $`\varphi` is itself a cusp
form of level $`\Gamma_1(N / l)`, _or_ $`\varphi` is identically zero. Both horns say the same thing
about $`f`. On the first it is the level-raise $`V_l F` of a genuine cusp form of the proper divisor
level $`N / l`; on the second it is $`0`; and {name}`TauCeti.cuspFormsOld` contains both.

## Why $`l \ne 1` is the only arithmetic hypothesis

{name}`TauCeti.cuspFormsOld` is spanned by the level-raises from *proper* divisor levels, so what
the argument needs of $`l` is exactly that $`N / l` be a proper divisor of $`N` — that is,
$`l \ne 1`, which together with $`l \mid N` and $`N \ne 0` gives $`N / l < N`. Neither result asks
$`l` to be prime.

The two entry points differ in where the descent comes from.
{forward (full := TauCeti.mem_cuspFormsOld_of_slash_T_eq)}`mem_cuspFormsOld_of_slash_T_eq` takes
$`\varphi` from the caller, so no hypothesis on the $`q`-expansion of $`f` appears in it at all;
{forward (full := TauCeti.mem_cuspFormsOld_of_qExpansionSupportedOnDvd)}`mem_cuspFormsOld_of_qExpansionSupportedOnDvd`
instead assumes {forward_lean (ns := TauCeti)}`QExpansionSupportedOnDvd l f` and obtains $`\varphi`
from it.

## Main results

* {forward}`TauCeti.mem_cuspFormsOld_of_slash_T_eq`: a cusp form of level $`\Gamma_1(N)` with a
  nebentypus, whose level-$`l` descent is invariant under the weight-$`k` slash action of $`T`, is
  old.
* {forward}`TauCeti.exists_eq_levelRaise_of_mem_qSupportedOnDvdSubmodule`: a supported form in one
  nebentypus space is an actual $`V_l`-image from level $`N / l`.
* {forward}`TauCeti.mem_cuspFormsOld_of_qExpansionSupportedOnDvd`: *the Atkin–Lehner step at one
  divisor* — the same conclusion from the $`q`-expansion support condition alone, the descent
  being supplied by {module}`TauCeti.NumberTheory.ModularForms.Newforms.Descent.Basic`.
* {forward}`TauCeti.qSupportedOnDvdSubmodule_inf_cuspFormCharSpace_eq_range_inf`: the exact subspace
  characterization of supported forms at a fixed nebentypus.

## Provenance

Adapted from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) (Chris Birkbeck, Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f],
[projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean][AtkinLehner] — the case
split of the source's lemma showing that $`q`-supported-on-divisors forms with a character are old
(lines 169-192).

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Section 5.6.
* Miyake, _Modular forms_, Section 4.6 (Theorem 4.6.4 is the dichotomy consumed here).

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AtkinLehner]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- *A cusp form with a $`T`-periodic level-{lean}`l` descent is old.* If $`f \in S_k(N, \chi)` is
the level-raise $`l^{1-k} \cdot (\varphi \mid_k \operatorname{diag}(l, 1))` of a function
$`\varphi : \mathbb{H} \to \mathbb{C}` invariant under the weight-{lean}`k` slash action of $`T`,
and {lean}`l` is a divisor of {lean}`N` other than $`1`, then {lean}`f` lies in the old subspace
$`S_k(\Gamma_1(N))^{old}`.

This is the level-lowering dichotomy
{name}`TauCeti.exists_cuspForm_mem_cuspFormCharSpace_or_eq_zero` read for its common conclusion: on
the descent horn {lean}`φ` is a cusp form of level $`\Gamma_1(N / l)` and {lean}`f` is its
level-raise, and on the vanishing horn $`\varphi = 0` forces $`f = 0`. Both are old. -/
theorem mem_cuspFormsOld_of_slash_T_eq {l : ℕ} (hl : l ≠ 1) (hlN : l ∣ N)
    (χ : DirichletCharacter ℂ N) (φ : ℍ → ℂ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hfχ : f ∈ cuspFormCharSpace k χ.toUnitHom)
    (hf : haveI : NeZero l := NeZero.of_dvd hlN
      ⇑f = (l : ℂ) ^ (1 - k) • (φ ∣[k] scaleGL l))
    (hT : φ ∣[k] (mapGL ℝ ModularGroup.T : GL (Fin 2) ℝ) = φ) :
    f ∈ cuspFormsOld N k := by
  have : NeZero l := NeZero.of_dvd hlN
  have hdvd : l * (N / l) ∣ N := (Nat.mul_div_cancel' hlN).dvd
  have hM : N / l ≠ N :=
    Nat.ne_of_lt (Nat.div_lt_self (NeZero.pos N) (by have := NeZero.ne l; omega))
  rcases exists_cuspForm_mem_cuspFormCharSpace_or_eq_zero hlN k χ φ f hfχ hf hT with
    ⟨_, F, _, hF⟩ | hφ
  · -- `f` and the level-raise of `F` have the same underlying function, and coercion is injective
    have hcoe : ⇑f = ⇑(CuspForm.levelRaise l (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) F) := by
      rw [CuspForm.coe_levelRaise, hF, hf]
    rw [DFunLike.coe_injective hcoe]
    exact levelRaise_mem_cuspFormsOld hdvd hM k F
  · have hf0 : f = 0 := DFunLike.coe_injective <| by
      rw [hf, hφ, SlashAction.zero_slash, smul_zero, FunLike.coe_zero]
    exact hf0 ▸ (cuspFormsOld N k).zero_mem

/-- *A supported form is a degeneracy image from the quotient level.* If a cusp form in a nebentypus
space has its period-one $`q`-expansion supported on multiples of {lean}`l`, for $`l \mid N`, then
it is $`V_l F` for a cusp form $`F` of level $`N / l`. The character either descends to that level,
in which case the level-lowering dichotomy supplies $`F`, or forces the descended function to
vanish, in which case $`F = 0` works. -/
theorem exists_eq_levelRaise_of_mem_qSupportedOnDvdSubmodule {l : ℕ} [NeZero l]
    (hlN : l ∣ N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hfχ : f ∈ cuspFormCharSpace k χ)
    (hf : f ∈ qSupportedOnDvdSubmodule N k l) :
    ∃ F : CuspForm ((Gamma1 (N / l)).map (mapGL ℝ)) k,
      f = CuspForm.levelRaise l
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (Nat.mul_div_cancel' hlN).dvd) F := by
  obtain ⟨φ, hraise, hT⟩ :=
    CuspForm.exists_eq_smul_slash_scaleGL_and_slash_T_eq_of_qExpansionSupportedOnDvd f
      (mem_qSupportedOnDvdSubmodule.mp hf)
  let χ' : DirichletCharacter ℂ N := MulChar.ofUnitHom χ
  have hχ' : χ'.toUnitHom = χ := MulChar.equivToUnitHom.apply_symm_apply χ
  rcases
      exists_cuspForm_mem_cuspFormCharSpace_or_eq_zero hlN k χ' φ f (hχ' ▸ hfχ) hraise hT with
    ⟨_, F, _, hF⟩ | hzero
  · refine ⟨F, DFunLike.coe_injective ?_⟩
    rw [CuspForm.coe_levelRaise, hF, hraise]
  · have hf0 : f = 0 := by
      apply CuspForm.ext
      intro z
      have hz := congrFun hraise z
      simpa [hzero] using hz
    subst f
    exact ⟨0, (CuspForm.levelRaise_zero _).symm⟩

/-- *The Atkin–Lehner step at one divisor.* A cusp form of level $`\Gamma_1(N)` with a nebentypus,
whose period-one $`q`-expansion is supported on the multiples of a divisor $`l \ne 1` of {lean}`N`,
is old.

The support condition is the only thing asked of the $`q`-expansion, and {lean}`l` need not be
prime.

⚠ The hypothesis is support on the multiples of *one* divisor {lean}`l`, for a form in *one*
character space. Diamond–Shurman Theorem 5.7.1 assumes instead that $`a_n(f) = 0` at every $`n`
coprime to {lean}`N`, a condition naming no divisor. The two are not interchangeable, and the
implication runs one way: since $`l \mid N` and $`l \ne 1`, every $`n` coprime to {lean}`N` is in
particular not divisible by {lean}`l`, so {lean}`QExpansionSupportedOnDvd l` is the stronger
hypothesis — it kills every index off the multiples of {lean}`l`, not merely those prime to
{lean}`N`. The two agree only in the degenerate case where {lean}`l` is prime and {lean}`N` is a
power of {lean}`l`: if they agree then every prime $`q` dividing {lean}`N` satisfies $`l \mid q`,
forcing $`q = l`. Getting from Diamond–Shurman's hypothesis to this one therefore means splitting
{lean}`f` across the primes dividing {lean}`N`. -/
theorem mem_cuspFormsOld_of_qExpansionSupportedOnDvd {l : ℕ} (hl : l ≠ 1) (hlN : l ∣ N)
    (χ : DirichletCharacter ℂ N) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hfχ : f ∈ cuspFormCharSpace k χ.toUnitHom)
    (hf : haveI : NeZero l := NeZero.of_dvd hlN
      QExpansionSupportedOnDvd l f) :
    f ∈ cuspFormsOld N k := by
  have : NeZero l := NeZero.of_dvd hlN
  obtain ⟨F, hF⟩ := exists_eq_levelRaise_of_mem_qSupportedOnDvdSubmodule hlN χ.toUnitHom hfχ
    (mem_qSupportedOnDvdSubmodule.mpr hf)
  rw [hF]
  exact levelRaise_mem_cuspFormsOld (Nat.mul_div_cancel' hlN).dvd
    (Nat.ne_of_lt (Nat.div_lt_self (NeZero.pos N)
      (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne l, hl⟩))) k F

/-- *Supported forms of fixed nebentypus are exactly the degeneracy images with that nebentypus.*
Intersecting the forms supported on multiples of {lean}`l` with $`S_k(N, \chi)` gives the
intersection of $`S_k(N, \chi)` with the range of $`V_l` from level $`N / l`. No character is chosen
on the source: the target intersection records exactly the transformation law needed at level
{lean}`N`. -/
theorem qSupportedOnDvdSubmodule_inf_cuspFormCharSpace_eq_range_inf {l : ℕ} [NeZero l]
    (hlN : l ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    qSupportedOnDvdSubmodule N k l ⊓ cuspFormCharSpace k χ =
      LinearMap.range (CuspForm.levelRaiseₗ (k := k) l
        (Gamma1_map_le_conjAct_scaleGL_of_dvd (Nat.mul_div_cancel' hlN).dvd)) ⊓
        cuspFormCharSpace k χ := by
  ext f
  simp only [Submodule.mem_inf]
  refine ⟨fun hf ↦ ⟨?_, hf.2⟩, fun hf ↦ ⟨?_, hf.2⟩⟩
  · obtain ⟨F, hF⟩ := exists_eq_levelRaise_of_mem_qSupportedOnDvdSubmodule hlN χ hf.2 hf.1
    exact ⟨F, by rw [CuspForm.levelRaiseₗ_apply, ← hF]⟩
  · exact range_levelRaise_le_qSupportedOnDvdSubmodule (N / l)
      (Nat.mul_div_cancel' hlN).dvd hf.1

end TauCeti

end
