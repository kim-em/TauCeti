/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Topology.Homeomorph.Quotient
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QR
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag manifold of $`\operatorname{GL} n` is $`U(n) / T`

Let $`B` be the upper triangular subgroup of $`\operatorname{GL} n \mathbb{k}`, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. The quotient $`\operatorname{GL} n \mathbb{k} / B` is
the *flag manifold*, a homogeneous space of $`\operatorname{GL} n \mathbb{k}`. (Since $`B` is the
stabilizer of the standard complete flag
$`0 \subset \mathbb{k}^1 \subset \mathbb{k}^2 \subset \cdots \subset \mathbb{k}^n`, it parametrizes
the complete flags in $`\mathbb{k}^n`; that identification is not made here.) This file proves the
compact picture of it,

$`U(n) / T \simeq_{t} \operatorname{GL} n \mathbb{k} / B`,

where $`U(n)` the group {name}`Matrix.unitaryGroup` of $`\operatorname{Fin} n` over $`\mathbb{k}`
and $`T` is the subgroup of diagonal unitary matrices. For $`\mathbb{k} = \mathbb{C}` this $`T` is
the maximal torus {name}`TauCeti.unitaryTorus` of $`U(n)`, and the homeomorphism identifies $`G / T`
for the compact group $`G = U(n)` with $`G_{\mathbb{C}} / B` for its complexification
$`G_{\mathbb{C}} = \operatorname{GL} n \mathbb{C}`. Consequently the flag manifold is compact.

The homeomorphism is induced by the inclusion $`U(n) \to \operatorname{GL} n \mathbb{k}`
({name}`Unitary.toUnits`), and is equivariant for the left actions of $`U(n)`. It rests on two
facts.

* *$`U(n)` acts transitively on $`\operatorname{GL} n \mathbb{k} / B`:* every invertible matrix is
  $`g = U b` with $`U` unitary and $`b` upper triangular
  ({name}`Matrix.GeneralLinearGroup.exists_mem_blockTriangularGroup_toUnits_mul_eq`, from
  {module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QR`). This is the QR factorization.
* *The stabilizer is $`T`:* a unitary upper triangular matrix is diagonal
  ({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic")}`TauCeti.mem_comap_toUnits_upperTriangularGroup_iff`,
  from {module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic`).

The quotient $`U(n) / T` is compact and $`\operatorname{GL} n \mathbb{k} / B` is Hausdorff because
$`B` is closed ({name}`TauCeti.isClosed_upperTriangularGroup`, from
{module}`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic`), so the
continuous bijection between them is a homeomorphism.

## Main definitions

* {forward}`TauCeti.unitaryQuotientHomeomorph`: the homeomorphism
  $`U(n) / (B \cap U(n)) \simeq_{t} \operatorname{GL} n \mathbb{k} / B` induced by the inclusion,
  for $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`.
* {forward}`TauCeti.unitaryTorusQuotientHomeomorph`: the homeomorphism
  $`U(n) / T \simeq_{t} \operatorname{GL} n \mathbb{C} / B` with $`T` the maximal torus of $`U(n)`.

## Main results

* {forward}`TauCeti.unitaryQuotientHomeomorph_smul` and
  {forward}`TauCeti.unitaryTorusQuotientHomeomorph_smul`: the homeomorphisms are
  $`U(n)`-equivariant.
* The instance
  {lean}`∀ (ι 𝕜 : Type) [Fintype ι] [LinearOrder ι] [RCLike 𝕜], CompactSpace (GL ι 𝕜 ⧸ TauCeti.upperTriangularGroup ι 𝕜)`:
  the flag manifold is compact.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Birkhäuser, 2002, Section VI.4
  (the Iwasawa decomposition $`G = K A N`, here in the form
  $`\operatorname{GL} n \mathbb{k} = U(n) B`).
* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Section 2.1 (the QR factorization).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

section RCLike

variable {ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι] [RCLike 𝕜]

variable (ι 𝕜) in
/-- *$`U(n)` acts transitively on the flag manifold:* every coset of the upper triangular subgroup
of $`\operatorname{GL} n \mathbb{k}` has a unitary representative, by the QR factorization. -/
private theorem toUnits_mk_surjective :
    Function.Surjective fun U : unitaryGroup ι 𝕜 =>
      (Unitary.toUnits U : GL ι 𝕜 ⧸ upperTriangularGroup ι 𝕜) := by
  intro y
  induction y using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨U, b, hb, rfl⟩ :=
    GeneralLinearGroup.exists_mem_blockTriangularGroup_toUnits_mul_eq g id
  exact ⟨U, QuotientGroup.eq.2 (by simpa using hb)⟩

variable (ι 𝕜) in
/-- *The flag manifold of $`\operatorname{GL} n \mathbb{k}` is $`U(n) / T`*: the inclusion
$`U(n) \to \operatorname{GL} n \mathbb{k}` induces a homeomorphism from the quotient of $`U(n)` by
its unitary upper triangular (equivalently, diagonal) matrices onto the quotient of
$`\operatorname{GL} n \mathbb{k}` by its upper triangular subgroup, for $`\mathbb{k} = \mathbb{R}`
or $`\mathbb{C}`. -/
def unitaryQuotientHomeomorph :
    unitaryGroup ι 𝕜 ⧸ (upperTriangularGroup ι 𝕜).comap Unitary.toUnits ≃ₜ
      GL ι 𝕜 ⧸ upperTriangularGroup ι 𝕜 :=
  Continuous.homeoOfEquivCompactToT2 (f := QuotientGroup.congrComapOfSurjectiveMk Unitary.toUnits
      (upperTriangularGroup ι 𝕜) (toUnits_mk_surjective ι 𝕜)) <| by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact (continuous_quotient_mk'.comp Unitary.continuous_toUnits).congr fun U =>
        (QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ U).symm

@[simp]
theorem unitaryQuotientHomeomorph_mk (U : unitaryGroup ι 𝕜) :
    unitaryQuotientHomeomorph ι 𝕜
        (U : unitaryGroup ι 𝕜 ⧸ (upperTriangularGroup ι 𝕜).comap Unitary.toUnits) =
      (Unitary.toUnits U : GL ι 𝕜 ⧸ upperTriangularGroup ι 𝕜) :=
  QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ U

/-- The homeomorphism $`U(n) / T \simeq_{t} \operatorname{GL} n \mathbb{k} / B` is equivariant for
the left actions of $`U(n)`. -/
@[simp↓]
theorem unitaryQuotientHomeomorph_smul (U : unitaryGroup ι 𝕜)
    (x : unitaryGroup ι 𝕜 ⧸ (upperTriangularGroup ι 𝕜).comap Unitary.toUnits) :
    unitaryQuotientHomeomorph ι 𝕜 (U • x) =
      Unitary.toUnits U • unitaryQuotientHomeomorph ι 𝕜 x := by
  induction x using QuotientGroup.induction_on
  simp [MulAction.Quotient.smul_mk]

/-- *The flag manifold $`\operatorname{GL} n \mathbb{k} / B` is compact*, for
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, being homeomorphic to a quotient of the compact group
$`U(n)`. -/
instance : CompactSpace (GL ι 𝕜 ⧸ upperTriangularGroup ι 𝕜) :=
  (unitaryQuotientHomeomorph ι 𝕜).compactSpace

end RCLike

variable (ι : Type*) [Fintype ι] [LinearOrder ι]

/-- *The flag manifold of $`\operatorname{GL} n \mathbb{C}` is $`U(n) / T` for the maximal torus
$`T`* of diagonal unitary matrices: the inclusion $`U(n) \to \operatorname{GL} n \mathbb{C}` induces
a homeomorphism $`U(n) / T \simeq_{t} \operatorname{GL} n \mathbb{C} / B`. -/
def unitaryTorusQuotientHomeomorph :
    unitaryGroup ι ℂ ⧸ unitaryTorus ι ≃ₜ GL ι ℂ ⧸ upperTriangularGroup ι ℂ :=
  (Homeomorph.Quotient.congrRight fun _ _ => by
    rw [comap_toUnits_upperTriangularGroup_eq_unitaryTorus]).trans
    (unitaryQuotientHomeomorph ι ℂ)

@[simp]
theorem unitaryTorusQuotientHomeomorph_mk (U : unitaryGroup ι ℂ) :
    unitaryTorusQuotientHomeomorph ι (U : unitaryGroup ι ℂ ⧸ unitaryTorus ι) =
      (Unitary.toUnits U : GL ι ℂ ⧸ upperTriangularGroup ι ℂ) :=
  unitaryQuotientHomeomorph_mk U

/-- The homeomorphism $`U(n) / T \simeq_{t} \operatorname{GL} n \mathbb{C} / B` is equivariant for
the left actions of $`U(n)`. -/
@[simp↓]
theorem unitaryTorusQuotientHomeomorph_smul (U : unitaryGroup ι ℂ)
    (x : unitaryGroup ι ℂ ⧸ unitaryTorus ι) :
    unitaryTorusQuotientHomeomorph ι (U • x) =
      Unitary.toUnits U • unitaryTorusQuotientHomeomorph ι x := by
  induction x using QuotientGroup.induction_on
  simp [MulAction.Quotient.smul_mk]

end TauCeti
