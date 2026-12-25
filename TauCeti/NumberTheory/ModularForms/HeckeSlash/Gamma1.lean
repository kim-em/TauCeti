/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke operators of level $`\Gamma_1(N)`

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm` builds, for a subgroup
$`G \le \operatorname{SL}(2, \mathbb{Z})` and a double coset of a Hecke triple whose two flanks are
{forward_lean}`Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℚ) (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))`,
the $`\mathbb{C}`-linear endomorphisms of
{forward_lean}`ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))) k`
and
{forward_lean}`CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))) k`
that the coset induces. This file instantiates that at $`G = \Gamma_1(N)` and
$`\Delta = \Delta_0(N)`, and discharges, once, the two side conditions the general construction
carries.

The Hecke triple itself is the instance from
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic`, and the finiteness of the right-coset
index follows from it. What is left is the positivity hypothesis, and that is
{name (full := HeckeRing.GL2.out_mem_glpos_of_delta0)}`out_mem_glpos_of_delta0` from
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic`, where it is stated for an arbitrary pair
of flanks rather than for $`\Gamma_1(N)`: every element of $`\Delta_0(N)` has positive determinant
by definition, so no double coset of this triple ever fails it.

The operators belong to the double coset itself, not to the representatives
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` sums over:
{forward (full := HeckeRing.GL2.coe_heckeSlashGamma1ModularFormEnd)}`coe_heckeSlashGamma1ModularFormEnd`
below rewrites either of them to {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum`, and
{name (full := HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets)}`heckeSlashSum_coe_eq_sum_of_rightCosets`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`) then evaluates that on _any_
decomposition of $`\Gamma_1(N) \delta \Gamma_1(N)` into right cosets — any representative $`\delta`
of the coset, and any representatives of the cosets $`\Gamma_1(N) a_i` — always with the same
answer.

⚠ These are the operators of an _arbitrary_ double coset. Identifying particular cosets with the
classical $`T_n` — the normalisation lemma for
$`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)`, and the $`q`-expansion recurrences
— is a separate step and is not proved here.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashGamma1ModularFormEnd`: the operator on $`M_k(\Gamma_1(N))`.
* {forward}`HeckeRing.GL2.heckeSlashGamma1CuspFormEnd`: the operator on $`S_k(\Gamma_1(N))`.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeSlashGamma1ModularFormEnd`,
  {forward}`HeckeRing.GL2.coe_heckeSlashGamma1CuspFormEnd`: both operators are
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` on underlying functions.
* {forward}`HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_coe_cuspForm`: the two operators agree
  under the coercion from cusp forms to modular forms.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4, Proposition 3.37, instantiated at $`\Gamma_1 = \Gamma_2 = \Gamma_1(N)`.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] (k : ℤ)
  (D : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)))

/-- *The Hecke operator of a double coset on $`M_k(\Gamma_1(N))`.* This is a $`\mathbb{C}`-linear
endomorphism of the space of modular forms of level $`\Gamma_1(N)` attached to an arbitrary double
coset of the Hecke triple $`(\Gamma_1(N), \Delta_0(N))`, with no condition relating {lean}`N` to the
determinant of the coset. -/
noncomputable def heckeSlashGamma1ModularFormEnd :
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashModularFormEnd k D (out_mem_glpos_of_delta0 N D)

/-- *The Hecke operator of a double coset on $`S_k(\Gamma_1(N))`* — the statement that the operator
above preserves cuspidality. -/
noncomputable def heckeSlashGamma1CuspFormEnd :
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D)

/-- The operator is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashGamma1ModularFormEnd (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma1ModularFormEnd k D f) = heckeSlashSum k D f :=
  coe_heckeSlashModularFormEnd k D (out_mem_glpos_of_delta0 N D) f

/-- The operator is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashGamma1CuspFormEnd (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma1CuspFormEnd k D f) = heckeSlashSum k D f :=
  coe_heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D) f

/-- The modular-form and cusp-form slash operators attached to the same $`\Gamma_1(N)` double coset
agree under the coercion $`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`. -/
@[simp] theorem heckeSlashGamma1ModularFormEnd_coe_cuspForm
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeSlashGamma1ModularFormEnd k D
        (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (heckeSlashGamma1CuspFormEnd k D f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  apply DFunLike.coe_injective
  simp only [coe_heckeSlashGamma1ModularFormEnd, coe_heckeSlashGamma1CuspFormEnd,
    ModularFormClass.coe_modularForm]

end HeckeRing.GL2

end
