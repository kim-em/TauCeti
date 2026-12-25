/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import TauCeti.Algebra.Star.Unitary.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Idele
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import scripts.DocRoles

set_option doc.verso true

/-!
# The ideles of the lower theta chain

Let $`D` be admissible data with host $`E`, $`(j, \alpha, \upsilon)` Weil data of $`E` and
$`\varpi_M` the auxiliary idele, and let $`m = 2^{D.e}` be the length of the chain. For stages
$`j < m`, the glued basis of the $`j`-th lower space of the theta chain is built from three finite
ideles:

* the _chain idele_ $`a = \alpha / \operatorname{conj}(\varpi_M)`;
* the _level idele_ $`\pi_N`
  ({name (scope := "TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Idele")}`TauCeti.OneSidedBound.AdmissibleData.levelIdele`
  in {module -checked}`TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Idele`),
  the principal idele of the stored norm witness $`\pi_N` of the level prime, satisfying
  $`\pi_N \cdot \operatorname{conj}(\pi_N) = N`;
* the _scale_ $`u_j = (a / \bar{a})^{\lceil (m - j) / 2 \rceil}` of the $`j`-th lower space, where
  $`m - j` is truncated natural subtraction (so $`u_j = (a / \bar{a})^{\lceil (m - j) / 2 \rceil}`
  for $`j < m` and $`u_j = 1` for $`j \ge m`), a finite idele of norm one.

The finite frame of the $`j`-th lower space ($`j < m`) is obtained from this glued basis by right
multiplication by an integral invertible matrix congruent to the identity at the chosen places.

This file defines {forward (full := TauCeti.OneSidedBound.AdmissibleData.chainIdele)}`chainIdele`
and {forward (full := TauCeti.OneSidedBound.AdmissibleData.chainScale)}`chainScale`; the level idele
lives in
{module -checked}`TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Idele` so
callers can use it without importing Weil data or the auxiliary idele.

## Main definitions and results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.chainIdele`: the idele
  $`a = \alpha / \operatorname{conj}(\varpi_M)`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.chainIdele_def`: defining quotient of
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.chainIdele)}`chainIdele`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.chainScale`: the scale $`u_j`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.coe_chainScale`: underlying finite adele of
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.chainScale)}`chainScale`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.chainScale_eq_one_of_le`: $`u_j = 1` for
  $`m \le j`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Objects/Rows.lean][Rows], declarations the source's declaration ideleA and
the source's declaration latticeScale.

[Rows]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

local notation "m" => (2 ^ D.e : ℕ)

/-- The chain idele $`a = \alpha / \operatorname{conj}(\varpi_M)` of Weil data {lean}`W`, with
$`\varpi_M` the auxiliary idele. -/
def chainIdele (W : WeilData (P.hostCMType (22 * D.e))) : 𝔸ᶠ[E]ˣ :=
  W.α / star D.auxiliaryIdele

/-- The chain idele is the quotient of the Weil idele {lean}`W.α` by the conjugate of the auxiliary
idele {lean}`D.auxiliaryIdele`. -/
theorem chainIdele_def (W : WeilData (P.hostCMType (22 * D.e))) :
    D.chainIdele W = W.α / star D.auxiliaryIdele :=
  (rfl)

/-- The scale $`u_j = (a / \bar{a})^{\lceil (m - j) / 2 \rceil}` of the {lean}`j`-th lower space,
where $`a` is the chain idele and $`m - j` is truncated natural subtraction (so $`u_j = 1` for
$`m \le j`). -/
def chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) : unitary 𝔸ᶠ[E] :=
  unitarySubgroupUnitsEquiv
    ((MonoidHom.id (𝔸ᶠ[E]ˣ)).mulStarInv (fun a b ↦ Commute.all a (star b)) (D.chainIdele W)) ^
    ((m - j) ⌈/⌉ 2)

/-- The underlying finite adele of the unitary scale {name}`chainScale`. -/
@[simp]
theorem coe_chainScale (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) :
    (D.chainScale W j : 𝔸ᶠ[E]) =
      (D.chainIdele W * ((star (D.chainIdele W))⁻¹ : 𝔸ᶠ[E]ˣ)) ^ ((m - j) ⌈/⌉ 2) := by
  rw [chainScale, SubmonoidClass.coe_pow]
  simp

/-- The scale is trivial from the terminal stage on. -/
@[simp]
theorem chainScale_eq_one_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ} (hj : m ≤ j) :
    D.chainScale W j = 1 := by
  simp [chainScale, Nat.sub_eq_zero_of_le hj]

end TauCeti.OneSidedBound.AdmissibleData
