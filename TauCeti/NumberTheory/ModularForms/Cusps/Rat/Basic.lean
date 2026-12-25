/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.NumberTheory.ModularForms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational matrices carry cusps to cusps

{name}`IsCusp.smul` moves a cusp of $`\Gamma` to a cusp of the conjugate
$`\operatorname{toConjAct}(g) \cdot \Gamma`, and for a rational $`g` that conjugate is again
arithmetic ({name}`Subgroup.IsArithmetic.conj`). Since every arithmetic subgroup has the same cusps
as $`\mathcal{SL}` ({name}`Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z`), the cusp transports
straight back to $`\Gamma`.

This is what the Hecke operators need. A rational representative need not lie in $`\Gamma` at all,
so {name}`IsCusp.smul_of_mem` does not apply to it, and the general {name}`IsCusp.smul` only places
the image cusp in a _conjugate_ subgroup. What repairs that is arithmeticity of the conjugate, as
above; nothing is asked of the determinant beyond invertibility.

## Main results

* {forward}`IsCusp.smul_map_ratCast`: if $`c` is a cusp of an arithmetic $`\Gamma` then so is
  $`g \cdot c`, for any {forward_lean}`(g : GL (Fin 2) ℚ)` pushed forward to $`\mathbb{R}`.

## Provenance

The need for this lemma, and its role as the cusp-stability step under a Hecke representative, come
from the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0), the file
HeckeRIngs/GL2/AdjointTheory.lean of LeanModularForms at commit
2baa76f742bdb4fb8ee323fabba41203bd390e08, where it is packaged as the source's lemma about cusps of
$`\Gamma_1` under the map from rational to real matrices.

The *proof is not ported*: that declaration is specific to $`\Gamma_1(N)`, whereas this one is
stated for an arbitrary arithmetic subgroup and is a three-line composition of mathlib's
{name}`IsCusp.smul`, {name}`Subgroup.IsArithmetic.conj` and
{name}`Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z`, none of which the source uses.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups Pointwise

/-- *Rational matrices carry cusps to cusps*: a {lean}`g : GL (Fin 2) ℚ`, pushed forward to
$`\mathbb{R}`, sends a cusp of an arithmetic {lean}`Γ` to a cusp of {lean}`Γ`. -/
lemma IsCusp.smul_map_ratCast {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {c : OnePoint ℝ}
    (hc : IsCusp c Γ) (g : GL (Fin 2) ℚ) :
    IsCusp (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) g • c) Γ := by
  -- `algebraMap ℚ ℝ` and `Rat.castHom ℝ` are the same term (`DivisionRing.toRatAlgebra` defines
  -- the former as the latter), but the two spellings do not match syntactically, so the bridge
  -- is made explicit here rather than left to elaboration.
  rw [show (algebraMap ℚ ℝ) = (Rat.castHom ℝ) from rfl]
  have : (ConjAct.toConjAct (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g) • Γ).IsArithmetic :=
    Subgroup.IsArithmetic.conj Γ g
  exact Subgroup.IsArithmetic.isCusp_of_isCusp _ (hc.smul _)

end
