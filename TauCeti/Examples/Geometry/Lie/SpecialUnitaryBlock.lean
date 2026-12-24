/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CartanThreeForm
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary.Block
public import TauCeti.RepresentationTheory.SU2.LieGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the root homomorphism $`\operatorname{SU}(2) \to \operatorname{SU}(3)` of the root
$`\varepsilon_1 - \varepsilon_2`

For a compact simply connected semisimple group $`K`, a root $`\alpha` of a maximal torus has a
rank-one representative $`f : \operatorname{SU}(2) \to K` whose differential sends
$`\operatorname{diag}(i, -i)` to the coroot $`\alpha^\vee`, and the Cartan three-form detects $`f`
on $`\pi_3`. For $`K = \operatorname{SU}(3)`, with matrices indexed by {lean}`Fin 2 ⊕ Fin 1`, its
diagonal torus and the root $`\alpha = \varepsilon_1 - \varepsilon_2`, the representative is the
block inclusion $`f(g) = \operatorname{diag}(g, 1)` of $`\operatorname{SU}(2)` onto the upper-left
$`2 \times 2` block. The Lie-algebra side of this check, the block inclusion
$`\mathfrak{su}(2) \to \mathfrak{su}(3)`
({name (scope := "TauCeti.Algebra.Lie.Unitary.Special")}`TauCeti.specialUnitaryBlockInclusion`) and
the value $`-3` of the pulled-back Cartan three-form, is in
{module -checked}`TauCeti.Examples.Algebra.Lie.Unitary.Special`. This file checks the group side.

* $`\operatorname{SU}(2)` and $`\operatorname{SU}(3)` are compact Lie groups, modelled on their Lie
  algebras, as closed subgroups of $`\operatorname{GL}(2, \mathbb{C})` and
  $`\operatorname{GL}(3, \mathbb{C})` ({name}`TauCeti.GLSpecialUnitary.embeddedLieSubgroupData`).
* The block inclusion $`g \mapsto \operatorname{diag}(g, 1)` is a smooth homomorphism
  $`\operatorname{SU}(2) \to \operatorname{SU}(3)`
  ({name}`TauCeti.GLSpecialUnitary.fromBlocksInlSmoothHom`), whose differential is, in the matrix
  coordinates of the two general linear Lie algebras, $`X \mapsto \operatorname{diag}(X, 0)`
  ({name}`TauCeti.GLSpecialUnitary.unitsLieAlgebraEquiv_lieMapSubtypeVal_lieMap_fromBlocksInlSmoothHom`):
  the same formula as
  {name (scope := "TauCeti.Algebra.Lie.Unitary.Special")}`TauCeti.specialUnitaryBlockInclusion`.
* So $`df(\operatorname{diag}(i, -i)) = \operatorname{diag}(i, -i, 0) = \alpha^\vee`
  ({forward}`TauCeti.unitsLieAlgebraEquiv_lieMapSubtypeVal_lieMap_fromBlocksInlSmoothHom_torusGenerator`).
* $`f` is not null-homotopic ({forward}`TauCeti.not_nullhomotopic_fromBlocksInlSmoothHom`). Its
  differential is injective and $`\mathfrak{su}(2)` is not abelian, so the Cartan three-form of an
  invariant inner product on $`\mathfrak{su}(3)` pulls back to a nonzero left-invariant volume form
  on $`\operatorname{SU}(2) \cong S^3`, whose integral is nonzero
  ({name}`ContMDiffMonoidMorphism.not_nullhomotopic_of_injective_lieMap`). This is how the Cartan
  three-form detects $`f` on $`\pi_3`; the class of $`f` in $`\pi_3(\operatorname{SU}(3))` itself is
  not formalized here.

## Implementation notes

$`\operatorname{SU}(2)` and $`\operatorname{SU}(3)` are given the Lie group structure of the closed
subgroups {name}`TauCeti.GLSpecialUnitary` of the general linear groups, with the operator-norm
topology on matrices, as in {module}`TauCeti.RepresentationTheory.SU2.LieGroup`. The smooth
structure
{name (scope := "TauCeti.Geometry.Manifold.Instances.Unitary.Special")}`Matrix.specialUnitaryGroup.instLieGroup`
lives on Mathlib's matrix carrier with the $`\mathcal{l}^2` operator norm instead, so it is not used
here.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281, §1.
* E. Meinrenken, _Lie groups and Lie algebras_, lecture notes, Theorem 12.4, Proposition 12.5
  and Remark 12.6.
-/

public section

noncomputable section

open Matrix Complex
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing
-- Use the operator-norm topology under which `GL(n, ℂ)` is a Lie group, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open scoped Matrix.Norms.Operator

/-- *The differential of the block inclusion $`\operatorname{SU}(2) \to \operatorname{SU}(3)` sends
$`\operatorname{diag}(i, -i)` to the coroot* $`\alpha^\vee = \operatorname{diag}(i, -i, 0)` of the
root $`\alpha = \varepsilon_1 - \varepsilon_2` of the diagonal torus of $`\operatorname{SU}(3)`: the
rank-one homomorphism of $`\alpha` is normalized by $`df(\operatorname{diag}(i, -i)) = \alpha^\vee`.
-/
theorem unitsLieAlgebraEquiv_lieMapSubtypeVal_lieMap_fromBlocksInlSmoothHom_torusGenerator :
    unitsLieAlgebraEquiv
        ((GLSpecialUnitary.embeddedLieSubgroupData (Fin 2 ⊕ Fin 1) ℂ).lieMapSubtypeVal
          (lieMap (GLSpecialUnitary.fromBlocksInlSmoothHom (Fin 2) ℂ (Fin 1)) SU2.torusGenerator)) =
      diagonal (Sum.elim ![I, -I] 0) := by
  rw [GLSpecialUnitary.unitsLieAlgebraEquiv_lieMapSubtypeVal_lieMap_fromBlocksInlSmoothHom,
    ← SU2.coe_nativeLieEquiv_apply, ← SU2.toMatrix_apply,
    SU2.toMatrix_nativeLieEquiv_torusGenerator, ← diagonal_zero, fromBlocks_diagonal, Pi.zero_def]

/-- *The root homomorphism $`\operatorname{SU}(2) \to \operatorname{SU}(3)`, the block inclusion
$`g \mapsto \operatorname{diag}(g, 1)`, is not null-homotopic.* -/
theorem not_nullhomotopic_fromBlocksInlSmoothHom :
    ¬(ContinuousMap.ofClass
      (GLSpecialUnitary.fromBlocksInlSmoothHom (Fin 2) ℂ (Fin 1))).Nullhomotopic :=
  (GLSpecialUnitary.fromBlocksInlSmoothHom (Fin 2) ℂ (Fin 1)).not_nullhomotopic_of_injective_lieMap
    SU2.finrank_lieAlgebra SU2.not_isLieAbelian_leftInvariantDerivation
    GLSpecialUnitary.injective_lieMap_fromBlocksInlSmoothHom

end TauCeti
