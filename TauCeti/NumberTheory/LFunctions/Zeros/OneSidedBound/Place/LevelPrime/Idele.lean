/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The level idele of admissible data

Let $`D` be admissible data with cyclotomic host $`E` and stored integral norm witness $`\pi_N` of
the level prime $`N`. The _level idele_
{forward (full := TauCeti.OneSidedBound.AdmissibleData.levelIdele)}`levelIdele` is the principal
finite idele of $`\pi_N` in $`\mathbb{A}^f[E]^x`. Transporting the integral identity
$`\pi_N \cdot \operatorname{conj}(\pi_N) = N` to the finite adeles yields
{forward (full := TauCeti.OneSidedBound.AdmissibleData.levelIdele_mul_star)}`levelIdele_mul_star`,
which supplies the norm hypothesis for the finite-frame construction of the lower theta chain.

## Main definitions and results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.levelIdele`: the principal finite idele of
  $`\pi_N`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.levelIdele_def`: unit-level definition of
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.levelIdele)}`levelIdele`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.coe_levelIdele`: underlying finite adele of
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.levelIdele)}`levelIdele`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.levelIdele_mul_star`:
  $`\pi_N \cdot \operatorname{conj}(\pi_N) = N` in $`\mathbb{A}^f[E]`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Objects/Rows.lean][Rows], declaration New.Data.piNIdele and the first
component of the source's lemma New.Data.isSplitSquarefree\_piNIdele.

[Rows]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The level idele $`\pi_N`: the principal finite idele of the norm witness $`\pi_N` of the level
prime. -/
def levelIdele : 𝔸ᶠ[E]ˣ :=
  FiniteAdeleRing.unitEmbedding (𝓞 E) E
    (Units.mk0 (D.πN : E) (RingOfIntegers.coe_ne_zero_iff.mpr D.πN_ne_zero))

/-- Unit-level definition of {name}`levelIdele` as the principal finite idele of the stored norm
witness $`\pi_N`. -/
theorem levelIdele_def :
    D.levelIdele = FiniteAdeleRing.unitEmbedding (𝓞 E) E
      (Units.mk0 (D.πN : E) (RingOfIntegers.coe_ne_zero_iff.mpr D.πN_ne_zero)) :=
  (rfl)

/-- The finite adele underlying {name}`levelIdele` is the principal adele of $`\pi_N`. -/
@[simp]
theorem coe_levelIdele : (D.levelIdele : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] (D.πN : E) := by
  rw [levelIdele, FiniteAdeleRing.unitEmbedding_apply, Units.val_mk0]

/-- *$`\pi_N \cdot \operatorname{conj}(\pi_N) = N`* in the finite adeles. -/
theorem levelIdele_mul_star :
    (D.levelIdele : 𝔸ᶠ[E]) * star (D.levelIdele : 𝔸ᶠ[E]) = D.N := by
  have hE := congrArg (algebraMap (𝓞 E) E) D.πN_mul_conj
  simp only [map_mul, coe_ringOfIntegersComplexConj, ← star_eq_complexConj, map_natCast] at hE
  have hA := congrArg (algebraMap E 𝔸ᶠ[E]) hE
  simp only [map_mul, algebraMap_star_comm, map_natCast] at hA
  rw [coe_levelIdele]
  exact hA

end TauCeti.OneSidedBound.AdmissibleData
