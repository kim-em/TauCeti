/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan
import scripts.DocRoles

set_option doc.verso true

/-!
# The loops $`t^{\lambda}` of the diagonal cocharacters of $`\operatorname{GL}_N`

For exponents $`a : \operatorname{Fin}(N) \to \mathbb{Z}`, the cocharacter
$`t \mapsto \operatorname{diag}(t^{a_0}, \dots, t^{a_{N-1}})` of $`\operatorname{GL}_N` through its
diagonal torus is {name}`TauCeti.GeneralLinear.weightCocharacter` applied to $`a`. Its loop
$`t^{\lambda}` over a commutative algebra $`R` ({name}`TauCeti.Cocharacter.loopPoint`) is the
invertible diagonal matrix with entries $`t^{a_i}` over $`R(\!(t)\!)`, and it sends the standard
lattice $`R[\![t]\!]^N` to the diagonal lattice $`\bigoplus_i t^{a_i} R[\![t]\!]`
({name}`TauCeti.ProjectiveLattice.diagonal`). These are the points of the loop Grassmannian of
$`\operatorname{GL}_N` indexed by the coweights.

The loop uses the coefficientwise algebra structure of $`R(\!(t)\!)` over the base ring; the
lattices use Mathlib's algebra structure of $`R(\!(t)\!)` over $`R[\![t]\!]`, the localization at
$`t`. The two do not interact: the action of $`\operatorname{GL}_N(R(\!(t)\!))` on lattices only
uses the ring $`R(\!(t)\!)`.

## Main results

* {forward}`TauCeti.GeneralLinear.pointsMulEquiv_loopPoint_weightCocharacter`: $`t^{\lambda}` is
  $`\operatorname{diag}(t^{a_0}, \dots, t^{a_{N-1}})`.
* {forward}`TauCeti.GeneralLinear.pointsMulEquiv_loopPoint_weightCocharacter_smul_standard`:
  $`t^{\lambda}` sends the standard lattice to the diagonal lattice of $`a`.

## References

* X. Zhu, _An introduction to affine Grassmannians and the geometric Satake equivalence_, in
  _Geometry of Moduli Spaces and Representation Theory_, IAS/Park City Math. Ser. 24 (2017),
  §1.1 and display (2.1.2).
-/

public section

open WithConv
open scoped LaurentSeries PowerSeries

universe u w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.GeneralLinear

variable {k : Type u} [CommRing k] {N : ℕ} (R : Type w) [CommRing R] [Algebra k R]

/-- *The loop of a diagonal cocharacter of $`\operatorname{GL}_N`.* For exponents {lean}`a`, the
loop $`t^{\lambda}` of the cocharacter $`t \mapsto \operatorname{diag}(t^{a_i})` is the invertible
diagonal matrix with entries $`t^{a_i}` over $`R(\!(t)\!)`. -/
theorem pointsMulEquiv_loopPoint_weightCocharacter (a : Fin N → ℤ) :
    pointsMulEquiv N (Cocharacter.loopPoint R (weightCocharacter (R := k) a)) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ LaurentSeries.unitX ^ a i := by
  rw [Cocharacter.loopPoint_def, pointsMulEquiv_pointsHom_weightCocharacter]
  exact congrArg _ (funext fun i ↦ weightDiagonalUnits_apply a _ i)

/-- *The lattice of a coweight of $`\operatorname{GL}_N`.* For exponents {lean}`a`, the loop
$`t^{\lambda}` of the cocharacter $`t \mapsto \operatorname{diag}(t^{a_i})` sends the standard
lattice $`R[\![t]\!]^N` to the diagonal lattice $`\bigoplus_i t^{a_i} R[\![t]\!]`. -/
theorem pointsMulEquiv_loopPoint_weightCocharacter_smul_standard (a : Fin N → ℤ) :
    pointsMulEquiv N (Cocharacter.loopPoint R (weightCocharacter (R := k) a)) •
        ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin N) =
      ProjectiveLattice.diagonal a
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)) := by
  rw [pointsMulEquiv_loopPoint_weightCocharacter, ← ProjectiveLattice.diagGL_smul_standard,
    LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX]

/-- For `GL₂` and the exponents `(1, 0)`, over a nontrivial ring the lattice of `t^λ` is
`t R⟦t⟧ ⊕ R⟦t⟧`: it lies in the standard lattice and differs from it. -/
example [Nontrivial R] :
    pointsMulEquiv 2 (Cocharacter.loopPoint R (weightCocharacter (R := k) ![1, 0])) •
        ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin 2) <
      ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin 2) := by
  have hX : ¬IsUnit (PowerSeries.X : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  rw [pointsMulEquiv_loopPoint_weightCocharacter_smul_standard,
    ← ProjectiveLattice.diagonal_zero
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)),
    lt_iff_le_and_ne, ProjectiveLattice.diagonal_le_diagonal_iff hX, Ne,
    ProjectiveLattice.diagonal_inj hX]
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun h ↦ ?_⟩
  simpa using congrFun h 0

end TauCeti.GeneralLinear
