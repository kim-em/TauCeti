/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `OnePoint F` with the Möbius action of `GL (Fin 2) F` is the model of the projective line used
-- here, and `OnePoint.smul_infty_eq_self_iff` and `OnePoint.smul_some_eq_ite` compute that action.
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
-- `TauCeti.ker_toPermHom_onePoint_eq_center`, the kernel of the permutation representation, is what
-- the counts below specialize to the field with two elements.
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
-- `Matrix.GeneralLinearGroup.scalar` occurs in the statements below, and
-- `Matrix.GeneralLinearGroup.center_eq_range_scalar` identifies the centre with its range.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
-- Non-public: `TauCeti.natCard_GL_fin_two` and `TauCeti.natCard_onePoint` are the two orders
-- compared in the proof that the permutation representation is surjective.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Topology.Compactification.OnePoint.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{GL}_2` as a symmetric group on the projective line

$`\operatorname{GL}_2(F)` permutes the projective line {forward_lean}`OnePoint F` by Möbius
transformations ({name}`OnePoint.instGLAction`), and a matrix acts trivially exactly when it is
scalar, so the kernel of the permutation representation is the centre; that is
{name}`TauCeti.ker_toPermHom_onePoint_eq_center`, with the rest of the projective-line API in
{module}`TauCeti.Topology.Compactification.OnePoint.ProjectiveLine`.

Over the field with two elements the only unit is $`1`, so the centre is trivial and the action is
faithful. The projective line then has three points and $`\operatorname{GL}_2(F)` has order $`6`, so
the representation is also surjective: $`\operatorname{GL}_2(\mathbb{F}_2)` _is_ the symmetric group
on the three points of the projective line ({forward}`TauCeti.glFinTwoMulEquivPermOnePoint`), and in
particular is isomorphic to $`S_3` ({forward}`TauCeti.nonempty_mulEquiv_permFinThree`). The
isomorphism with the permutations of {forward_lean}`OnePoint F` is canonical; an isomorphism with
{lean}`Equiv.Perm (Fin 3)` instead depends on an enumeration of the three points, so of that one
only the existence is stated.

The fixed points of a single element of $`\operatorname{GL}_2(F)` on the projective line, which is
the other half of this picture, are counted in
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine`.

## Main results

* {forward}`TauCeti.glFinTwoMulEquivPermOnePoint`: over a field with two elements,
  $`\operatorname{GL}_2(F)` is the full symmetric group on the projective line.
* {forward}`TauCeti.nonempty_mulEquiv_permFinThree`: $`\operatorname{GL}_2(\mathbb{F}_2) \cong S_3`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Springer GTM 7 (1973), Chapter VII, for the action of
  $`\operatorname{GL}_2` on the projective line.
-/

public section

namespace TauCeti

open Matrix OnePoint

variable {F : Type*} [Field F] [DecidableEq F]

variable [Fintype F]

/-- *Over the field with two elements the Möbius action is faithful*: the only unit of {lean}`F` is
$`1`, so the centre of $`\operatorname{GL}_2(F)` is trivial. -/
theorem injective_toPermHom_onePoint_of_card_eq_two (hF : Fintype.card F = 2) :
    Function.Injective (MulAction.toPermHom (GL (Fin 2) F) (OnePoint F)) := by
  have hunit : Subsingleton Fˣ := by
    rw [← Finite.card_le_one_iff_subsingleton, Nat.card_eq_fintype_card, Fintype.card_units, hF]
  rw [← MonoidHom.ker_eq_bot_iff, ker_toPermHom_onePoint_eq_center, eq_bot_iff]
  intro g hg
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
  obtain ⟨u, rfl⟩ := hg
  rw [Subgroup.mem_bot, Subsingleton.elim u 1, map_one]

/-- *$`\operatorname{GL}_2` over the field with two elements is the full symmetric group on the
projective line.* The action is faithful because the centre is trivial, and surjective because both
groups have order $`6`. -/
noncomputable def glFinTwoMulEquivPermOnePoint (hF : Fintype.card F = 2) :
    GL (Fin 2) F ≃* Equiv.Perm (OnePoint F) :=
  MulEquiv.ofBijective (MulAction.toPermHom (GL (Fin 2) F) (OnePoint F)) <|
    (Nat.bijective_iff_injective_and_card _).2 ⟨injective_toPermHom_onePoint_of_card_eq_two hF, by
      rw [natCard_GL_fin_two, Nat.card_perm, natCard_onePoint, Nat.card_eq_fintype_card, hF]
      norm_num [Nat.factorial]⟩

/-- The isomorphism acts by the Möbius action. -/
@[simp]
theorem glFinTwoMulEquivPermOnePoint_apply (hF : Fintype.card F = 2) (g : GL (Fin 2) F)
    (x : OnePoint F) : glFinTwoMulEquivPermOnePoint hF g x = g • x :=
  (rfl)

omit [DecidableEq F] in
/-- *$`\operatorname{GL}_2(\mathbb{F}_2) \cong S_3`.* The projective line over a field with two
elements has three points, so the symmetric group on it is $`S_3`; an isomorphism depends on an
enumeration of those points, so only its existence is stated. The canonical isomorphism is
{name}`TauCeti.glFinTwoMulEquivPermOnePoint`. -/
theorem nonempty_mulEquiv_permFinThree (hF : Fintype.card F = 2) :
    Nonempty (GL (Fin 2) F ≃* Equiv.Perm (Fin 3)) := by
  classical
  exact ⟨(glFinTwoMulEquivPermOnePoint hF).trans (Equiv.permCongrHom
    (Fintype.equivFinOfCardEq (α := OnePoint F) (by
      rw [← Nat.card_eq_fintype_card, natCard_onePoint, Nat.card_eq_fintype_card, hF])))⟩

end TauCeti
