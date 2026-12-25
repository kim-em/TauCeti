/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.EigenlineReflection
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Marked reflections

Let $`E` be a commutative ring, $`\varphi : E \to \mathbb{C}` a ring homomorphism and $`n` a finite
index set. The roots of the image under $`\varphi` of the characteristic polynomial of
$`y \in \operatorname{GL}_n(E)` are numbered once and for all by $`n`
({name}`Polynomial.rootEnumeration`); when they are distinct, for instance when that polynomial is
separable, this lists each of the $`|n|` roots $`r_1, \ldots, r_n` once.

The *marked reflection* of $`y` at $`j \in n`
({forward}`Matrix.GeneralLinearGroup.markedReflection`) is $`Q(\varphi(y))` for the Lagrange
interpolation polynomial $`Q` of
$`j' \mapsto \begin{cases} 1 & \text{if } j' = j \\ -1 & \text{otherwise} \end{cases}` on the
numbered roots; when those roots are distinct, $`Q` is $`1` at $`r_j` and $`-1` at the other roots.
When the image of the characteristic polynomial under $`\varphi` is separable (for instance when the
characteristic polynomial itself is separable) the marked reflection is a negative reflection
commuting with $`\varphi(y)`, $`1` on the $`r_j`-eigenline and $`-1` on the others, and every
negative reflection commuting with $`\varphi(y)` is the marked reflection at exactly one $`j`.

## Main definitions

* {forward}`Matrix.GeneralLinearGroup.markedReflection` applied to $`y`, φ and $`j`: the marked
  reflection of $`y` at $`j`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.isNegReflection_markedReflection`: when the image of the
  characteristic polynomial under $`\varphi` is separable, a marked reflection is a negative
  reflection.
* {forward}`Matrix.GeneralLinearGroup.commute_markedReflection`,
  {forward}`Matrix.GeneralLinearGroup.markedReflection_conj`: it commutes with $`\varphi(y)` and is
  equivariant under conjugation of $`y`.
* {forward}`Matrix.GeneralLinearGroup.map_mul_markedReflection_add_one`: when the image of the
  characteristic polynomial under $`\varphi` is separable, $`\varphi(y)` acts by $`r_j` on the line
  where the marked reflection at $`j` is $`1`.
* {forward}`Matrix.GeneralLinearGroup.exists_eq_markedReflection_of_commute`: when the image of the
  characteristic polynomial under $`\varphi` is separable, every negative reflection commuting with
  $`\varphi(y)` is the marked reflection at a unique index.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a], file
  [src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] (the source's New.Variety.numberedRoots,
  the source's New.Variety.markedReflection); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean. The numbering of roots is Tau Ceti's
  {name}`Polynomial.rootEnumeration` and the marked reflection is {name}`Matrix.eigenlineReflection`
  at that numbering.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
-/

public section

open Polynomial Matrix

namespace Matrix.GeneralLinearGroup

variable {E : Type*} [CommRing E] {n : Type*} [Fintype n] [DecidableEq n]

/-- The *marked reflection* of $`y \in \operatorname{GL}_n(E)` at $`j \in n` for a ring homomorphism
$`\varphi : E \to \mathbb{C}`: the Lagrange interpolation polynomial of
$`j' \mapsto \begin{cases} 1 & \text{if } j' = j \\ -1 & \text{otherwise} \end{cases}` on the
numbered roots of the image under {lean}`φ` of the characteristic polynomial of {lean}`y`, evaluated
at $`\varphi(y)`. When those roots are distinct (for instance when the characteristic polynomial is
separable), the polynomial is $`1` at the {lean}`j`-th root and $`-1` at the others. -/
noncomputable def markedReflection (y : GL n E) (φ : E →+* ℂ) (j : n) : Matrix n n ℂ :=
  (y : Matrix n n E).map φ |>.eigenlineReflection
    (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j

/-- Unfolding {name}`Matrix.GeneralLinearGroup.markedReflection`. -/
theorem markedReflection_def (y : GL n E) (φ : E →+* ℂ) (j : n) :
    markedReflection y φ j = ((y : Matrix n n E).map φ).eigenlineReflection
      (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

/-- A marked reflection of {lean}`y` commutes with $`\varphi(y)`. -/
theorem commute_markedReflection (y : GL n E) (φ : E →+* ℂ) (j : n) :
    Commute ((y : Matrix n n E).map φ) (markedReflection y φ j) :=
  commute_eigenlineReflection _ _ _

/-- *Marked reflections under conjugation*: the marked reflection of $`g y g^{-1}` is that of
{lean}`y` conjugated by $`\varphi(g)`, as {lean}`y` and $`g y g^{-1}` have the same characteristic
polynomial. -/
theorem markedReflection_conj (g y : GL n E) (φ : E →+* ℂ) (j : n) :
    markedReflection (g * y * g⁻¹) φ j =
      ConjAct.toConjAct (GeneralLinearGroup.map φ g) • markedReflection y φ j := by
  have hchar : ((g * y * g⁻¹ : GL n E) : Matrix n n E).charpoly = (y : Matrix n n E).charpoly := by
    simp
  have hmap : ((g * y * g⁻¹ : GL n E) : Matrix n n E).map φ =
      (GeneralLinearGroup.map φ g).val * (y : Matrix n n E).map φ *
        (GeneralLinearGroup.map φ g)⁻¹.val := by
    simp [← map_inv, Matrix.map_mul]
  rw [markedReflection_def, markedReflection_def, hchar, hmap, eigenlineReflection_conj,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

variable {φ : E →+* ℂ} {y : GL n E}

/-- *Marked reflections are reflections*: when the image under {lean}`φ` of the characteristic
polynomial of {lean}`y` is separable, every marked reflection of {lean}`y` is a negative reflection.
-/
theorem isNegReflection_markedReflection (hy : ((y : Matrix n n E).charpoly.map φ).Separable)
    (j : n) :
    IsNegReflection (markedReflection y φ j) :=
  isNegReflection_eigenlineReflection
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy)
    (isRoot_charpoly_map_rootEnumeration (IsAlgClosed.splits _)) j

/-- *Reflections commuting with $`\varphi(y)` are marked reflections*: when the image under
{lean}`φ` of the characteristic polynomial of {lean}`y` is separable, a negative reflection
{lean}`J` commuting with $`\varphi(y)` is the marked reflection of {lean}`y` at exactly one $`j`,
the index of the eigenvalue of $`\varphi(y)` on the line where {lean}`J` is $`1`. -/
theorem exists_eq_markedReflection_of_commute
    (hy : ((y : Matrix n n E).charpoly.map φ).Separable)
    {J : Matrix n n ℂ} (hJ : IsNegReflection J) (hcomm : Commute ((y : Matrix n n E).map φ) J) :
    ∃ i : n, (y : Matrix n n E).map φ * (J + 1) =
        (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) i • (J + 1) ∧
      ∀ j : n, J = markedReflection y φ j ↔ i = j :=
  exists_eq_eigenlineReflection_of_commute two_ne_zero
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy)
    (isRoot_charpoly_map_rootEnumeration (IsAlgClosed.splits _)) hJ hcomm

/-- *The eigenline of a marked reflection*: when the image under {lean}`φ` of the characteristic
polynomial of {lean}`y` is separable, $`\varphi(y)` acts by the {lean}`j`-th numbered root $`r_j` on
the line where the marked reflection of {lean}`y` at {lean}`j` is $`1`. -/
theorem map_mul_markedReflection_add_one (hy : ((y : Matrix n n E).charpoly.map φ).Separable)
    (j : n) :
    (y : Matrix n n E).map φ * (markedReflection y φ j + 1) =
      (((y : Matrix n n E).charpoly.map φ).rootEnumeration ℂ n) j •
        (markedReflection y φ j + 1) := by
  obtain ⟨i, hi, hij⟩ := exists_eq_markedReflection_of_commute hy
    (isNegReflection_markedReflection hy j) (commute_markedReflection y φ j)
  obtain rfl := (hij j).1 rfl
  exact hi

end Matrix.GeneralLinearGroup
