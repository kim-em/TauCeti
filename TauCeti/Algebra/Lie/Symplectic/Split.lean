/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Algebra.Lie.Symplectic.Cartan.Basic
public import TauCeti.Algebra.Lie.Symplectic.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The real symplectic Lie algebra is split

On the symplectic Lie algebra $`\mathfrak{sp}(2n, R)` = {name}`LieAlgebra.Symplectic.sp` applied to
$`l` and $`R`, with the Cartan involution $`\theta X = -X^T`
({name}`LieAlgebra.Symplectic.cartanInvolution`), the diagonal matrices
$`\mathfrak{a} = \{\operatorname{diag}(D, -D)\}` ({name}`LieAlgebra.Symplectic.diagonalSubalgebra`)
form a maximal abelian subspace of the $`-1`-eigenspace $`\mathfrak{p}` (the symmetric matrices).
Since $`\mathfrak{a}` is self-normalizing
({name}`LieAlgebra.Symplectic.diagonalSubalgebra_normalizer_eq_self`):

* the centralizer $`\mathfrak{g}_0` of $`\mathfrak{a}` is $`\mathfrak{a}` itself, and
  $`\mathfrak{m} = \mathfrak{g}_0 \cap \mathfrak{k} = 0`;
* so *$`\mathfrak{sp}(2n, \mathbb{R})` is split*, in the sense of
  {name (scope := "TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Split")}`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff`:
  $`\mathfrak{a}` is a Cartan subalgebra
  ({name}`LieAlgebra.Symplectic.instIsCartanSubalgebraDiagonalSubalgebra`).

These results hold over every commutative ring in which multiplication by $`2` is injective.

## Main results

* {forward}`LieAlgebra.Symplectic.restrictedRootSpace_zero_diagonalSubalgebra`:
  $`\mathfrak{g}_0 = \mathfrak{a}`.
* {forward}`LieAlgebra.Symplectic.isMaximalAbelianInP_diagonalSubalgebra`: $`\mathfrak{a}` is
  maximal abelian in $`\mathfrak{p}`.
* {forward}`LieAlgebra.Symplectic.restrictedRootSpace_zero_inf_fixedSubalgebra_diagonalSubalgebra`:
  $`\mathfrak{m} = 0`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Symplectic

variable {l : Type*} [Fintype l] [DecidableEq l] {R : Type*} [CommRing R]

/-- $`\mathfrak{a}` lies in the $`-1`-eigenspace $`\mathfrak{p}` of $`\theta X = -X^T`: diagonal
matrices are symmetric. -/
theorem diagonalSubalgebra_le_cartanP :
    (diagonalSubalgebra l R).toSubmodule ≤ (cartanInvolution l R).cartanP := fun X hX ↦
  LieEquiv.mem_cartanP.mpr ((cartanInvolution_eq_neg_iff X).mpr
    (mem_diagonalSubalgebra.mp hX).isSymm.eq)

/-- *The centralizer $`\mathfrak{g}_0` of $`\mathfrak{a}` in $`\mathfrak{sp}(2n, R)` is
$`\mathfrak{a}` itself* once multiplication by $`2` is injective: it lies in the normalizer, which
is $`\mathfrak{a}`. -/
theorem restrictedRootSpace_zero_diagonalSubalgebra (h2 : IsRegular (2 : R)) :
    (diagonalSubalgebra l R).toSubmodule.restrictedRootSpace 0 =
      (diagonalSubalgebra l R).toSubmodule := by
  refine le_antisymm (fun X hX ↦ ?_) (Submodule.le_restrictedRootSpace_zero
    fun _ hX _ hY ↦ lie_eq_zero_of_mem_diagonalSubalgebra hX hY)
  rw [mem_restrictedRootSpace_zero] at hX
  rw [LieSubalgebra.mem_toSubmodule, ← diagonalSubalgebra_normalizer_eq_self l R h2,
    LieSubalgebra.mem_normalizer_iff']
  exact fun Y hY ↦ hX ⟨Y, hY⟩ ▸ zero_mem _

/-- *The diagonal matrices are a maximal abelian subspace of $`\mathfrak{p}`* in
$`\mathfrak{sp}(2n, R)`, once multiplication by $`2` is injective. -/
theorem isMaximalAbelianInP_diagonalSubalgebra (h2 : IsRegular (2 : R)) :
    (cartanInvolution l R).IsMaximalAbelianInP (diagonalSubalgebra l R).toSubmodule := by
  refine LieEquiv.isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <|
    .mk diagonalSubalgebra_le_cartanP (fun _ hX _ hY ↦ lie_eq_zero_of_mem_diagonalSubalgebra hX hY)
      fun 𝔟 _ h𝔟ab hle Y hY ↦ ?_
  rw [← restrictedRootSpace_zero_diagonalSubalgebra h2, mem_restrictedRootSpace_zero]
  exact fun H ↦ h𝔟ab _ (hle H.property) Y hY

/-- *$`\mathfrak{m} = 0`* for $`\mathfrak{sp}(2n, R)` once multiplication by $`2` is injective: no
nonzero element of the fixed subalgebra $`\mathfrak{k}` (the skew-symmetric matrices) centralizes
$`\mathfrak{a}`. By
{name (scope := "TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Split")}`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff`
this is the statement that $`\mathfrak{sp}(2n, \mathbb{R})` is split. -/
theorem restrictedRootSpace_zero_inf_fixedSubalgebra_diagonalSubalgebra (h2 : IsRegular (2 : R)) :
    (diagonalSubalgebra l R).toSubmodule.restrictedRootSpace 0 ⊓
      (cartanInvolution l R).toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  rw [restrictedRootSpace_zero_diagonalSubalgebra h2, eq_bot_iff]
  rintro X ⟨hXa, hXk⟩
  have hX : (X : Matrix (l ⊕ l) (l ⊕ l) R) = -X :=
    ((cartanInvolution_eq_neg_iff X).mp (LieEquiv.mem_cartanP.mp
      (diagonalSubalgebra_le_cartanP hXa))).symm.trans
        ((cartanInvolution_eq_self_iff X).mp (LieHom.mem_fixedSubalgebra.mp hXk))
  rw [Submodule.mem_bot, ← Subtype.coe_inj]
  ext a b
  rw [ZeroMemClass.coe_zero, Matrix.zero_apply, ← h2.left.mul_left_eq_zero_iff, two_mul,
    ← eq_neg_iff_add_eq_zero]
  exact congrFun (congrFun hX a) b

end LieAlgebra.Symplectic
