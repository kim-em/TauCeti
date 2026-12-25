/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke operators of level $`\Gamma_0(N)`

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.ModularForm` builds, for a subgroup
$`G \le \operatorname{SL}(2, \mathbb{Z})` and a double coset of a Hecke triple whose two flanks are
{forward_lean}`(G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℚ)`,
the $`\mathbb{C}`-linear endomorphisms of
{forward_lean}`ModularForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k`
and
{forward_lean}`CuspForm ((G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k`
that the coset induces. This file instantiates that at $`G = \Gamma_0(N)` and
$`\Delta = \Delta_0(N)`, the companion of
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1` at the larger group.

Both side conditions the general construction carries are discharged once, and neither is specific
to the level: the Hecke triple is {module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Basic`'s
instance, which also supplies the finiteness of the right-coset index, and the positivity hypothesis
is {name (full := HeckeRing.GL2.out_mem_glpos_of_delta0)}`out_mem_glpos_of_delta0` from that same
file — every element of $`\Delta_0(N)` has positive determinant by definition, so no double coset of
this triple ever fails it.

The operators belong to the double coset itself, not to the representatives
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` sums over:
{forward (full := HeckeRing.GL2.coe_heckeSlashGamma0ModularFormEnd)}`coe_heckeSlashGamma0ModularFormEnd`
and
{forward (full := HeckeRing.GL2.coe_heckeSlashGamma0CuspFormEnd)}`coe_heckeSlashGamma0CuspFormEnd`
rewrite the modular-form and cusp-form operator respectively to
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum`, and
{name (full := HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets)}`heckeSlashSum_coe_eq_sum_of_rightCosets`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`) then evaluates that on _any_
decomposition of $`\Gamma_0(N) \delta \Gamma_0(N)` into right cosets.

⚠ These are the operators of an _arbitrary_ double coset, and they carry *no character*.
$`\Gamma_0(N)` is where the nebentypus lives, so the twisted operators — the ones weighted by
$`\chi \circ \operatorname{Delta0UpperUnit}`, acting on $`\operatorname{modFormCharSpace}(k, \chi)`
rather than on all of $`M_k(\Gamma_0(N))` — are a different construction built on top of these. This
file deliberately stops short of that: it is the untwisted $`\Gamma_0(N)` instantiation, matching
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1` declaration for declaration.

⚠ Identifying particular cosets with the classical $`T_n` is likewise a separate step and is not
proved here.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashGamma0ModularFormEnd`: the operator on $`M_k(\Gamma_0(N))`.
* {forward}`HeckeRing.GL2.heckeSlashGamma0CuspFormEnd`: the operator on $`S_k(\Gamma_0(N))`.

## Main results

* {forward}`HeckeRing.GL2.rightCosetRep_mem_Delta0`: the representatives of the right cosets a
  double coset decomposes into lie in $`\Delta_0(N)`.
* {forward}`HeckeRing.GL2.det_rightCosetRep_pos_of_delta0`: they therefore have positive
  determinant, with no hypothesis on the coset or on the flanking group.
* {forward}`HeckeRing.GL2.coe_heckeSlashGamma0ModularFormEnd`,
  {forward}`HeckeRing.GL2.coe_heckeSlashGamma0CuspFormEnd`: both operators are
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashSum` on underlying functions.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4, Proposition 3.37, instantiated at $`\Gamma_1 = \Gamma_2 = \Gamma_0(N)`.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

-- These two facts about a single representative are about `Δ₀(N)` alone: they ask nothing of `k`
-- and, unlike everything below, they do not need `N` to be nonzero. They are kept in their own
-- section so that `[NeZero N]` is introduced only for the declarations that genuinely need it,
-- the same split `HeckeRing/GL2/Gamma0/Basic.lean` makes in its own file.
section Representatives

variable {N : ℕ}

/-- *The representatives lie in $`\Delta_0(N)`.* {lean}`rightCosetRep D v` is $`\delta \tau_v^{-1}`
with $`\delta \in \Delta_0(N)` and $`\tau_v` in the flanking copy of $`\Gamma_0(N)`, which is a
subgroup of $`\Delta_0(N)` — {name}`Gamma0Image_le_Delta0` — so the inverse stays inside it.

Both flanks being $`\Gamma_0(N)` is what makes this hypothesis-free. The same statement holds for
any flanking $`\Gamma_2 \le \Delta_0(N)`, but only at the cost of an explicit containment hypothesis
every caller would have to discharge, and no such caller exists; contrast
{name}`out_mem_glpos_of_delta0`, which is generic in both flanks because there it costs nothing. -/
lemma rightCosetRep_mem_Delta0
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :
    rightCosetRep D v ∈ Delta0 N := by
  rw [rightCosetRep_def]
  refine mul_mem D.out.property (Gamma0Image_le_Delta0 N ?_)
  rw [Subgroup.mem_toSubmonoid, Gamma0Image_def]
  exact inv_mem v.out.property

/-- The representatives have positive determinant. They lie in $`\Delta_0(N)`, and every element of
$`\Delta_0(N)` is an integral matrix of positive determinant, so — unlike for the unweighted
{name}`heckeSlashSum_smul` — no caller has to supply this. -/
lemma det_rightCosetRep_pos_of_delta0
    (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))
    (v : DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (D.out : GL (Fin 2) ℚ)⁻¹) :
    0 < (↑(rightCosetRep D v) : Matrix (Fin 2) (Fin 2) ℚ).det :=
  posDetInt_le_glpos 2 (Delta0_le_posDetInt N (rightCosetRep_mem_Delta0 D v))

end Representatives

variable {N : ℕ} [NeZero N] (k : ℤ)
  (D : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)))

/-- *The Hecke operator of a double coset on $`M_k(\Gamma_0(N))`*: a $`\mathbb{C}`-linear
endomorphism of the space of modular forms of level $`\Gamma_0(N)` attached to an arbitrary double
coset of the Hecke triple $`(\Gamma_0(N), \Delta_0(N))`, with no condition relating {lean}`N` to the
determinant of the coset. -/
noncomputable def heckeSlashGamma0ModularFormEnd :
    Module.End ℂ (ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  heckeSlashModularFormEnd k D (out_mem_glpos_of_delta0 N D)

/-- *The Hecke operator of a double coset on $`S_k(\Gamma_0(N))`* — the statement that the operator
above preserves cuspidality. -/
noncomputable def heckeSlashGamma0CuspFormEnd :
    Module.End ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :=
  heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D)

/-- The operator is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashGamma0ModularFormEnd (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma0ModularFormEnd k D f) = heckeSlashSum k D f :=
  coe_heckeSlashModularFormEnd k D (out_mem_glpos_of_delta0 N D) f

/-- The operator is {name}`heckeSlashSum` on underlying functions. -/
@[simp] lemma coe_heckeSlashGamma0CuspFormEnd (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma0CuspFormEnd k D f) = heckeSlashSum k D f :=
  coe_heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D) f

end HeckeRing.GL2

end
