/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.Killing.DualBasis
public import TauCeti.LinearAlgebra.PerfectPairing.Casimir
import scripts.DocRoles

set_option doc.verso true

/-!
# The Killing duality $`L \simeq L^*` and invariance of the Killing Casimir tensor

Let $`L` be a finite-dimensional Lie algebra over a field $`K` whose Killing form $`\kappa` is
nondegenerate. The Killing form is invariant, $`\kappa([x, y], z) = -\kappa(y, [x, z])`, so
$`x \mapsto \kappa x` is an equivalence of Lie modules from the adjoint module $`L` to the coadjoint
module $`L^*`. This file records that equivalence, the case of
{name}`LinearMap.BilinForm.lieModuleEquivDual` for the Killing form, with its evaluation lemmas,
equips $`\operatorname{killingForm}(K, L)` with its {name}`LinearMap.IsPerfPair` instance
({forward}`TauCeti.killingForm_isPerfPair`), and proves that the canonical perfect-pairing Casimir
{name}`LinearMap.casimir` of $`\operatorname{killingForm}(K, L)` ({name}`LinearMap.casimir`) is
invariant under the diagonal adjoint action of $`L`.

## Main definitions

* {forward}`TauCeti.killingDuality`: the Killing form as a Lie module equivalence $`L \simeq L^*`.

## Main results

* {forward}`TauCeti.killingDuality_apply`: the Killing duality sends $`x` to
  $`y \mapsto \kappa(x, y)`.
* {forward}`TauCeti.killingForm_killingDuality_symm_apply`: its inverse sends $`f` to the $`x` with
  $`\kappa(x, -) = f`.
* {forward}`TauCeti.toLinearMap_killingDuality`: its underlying linear map is the Killing form.
* {forward}`TauCeti.killingForm_isPerfPair`: $`\operatorname{killingForm}(K, L)` is a perfect
  pairing.
* {forward}`TauCeti.killingDuality_symm_coord`: the inverse of {forward}`TauCeti.killingDuality`
  sends {name}`Module.Basis.coord` of $`b` at $`i` to $`\operatorname{killingDualBasis}(b, i)`.
* {forward}`TauCeti.casimir_killingForm_eq_sum`: {name}`LinearMap.casimir` of
  $`\operatorname{killingForm}(K, L)` expands as
  $`\sum_i b(i) \otimes_K \operatorname{killingDualBasis}(b, i)` in any finite basis $`b`.
* {forward}`TauCeti.lie_casimir_killingForm_eq_zero`: {name}`LinearMap.casimir` of
  $`\operatorname{killingForm}(K, L)` is invariant under the diagonal adjoint action of $`L`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §5.1 for the
  Killing form and §23.1 for its use to identify $`L` with $`L^*`.
-/

public section

namespace TauCeti

open LieAlgebra Module TensorProduct

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L]

/-- The *Killing duality* of a Lie algebra with nondegenerate Killing form $`\kappa`: the
equivalence $`x \mapsto \kappa x` of the adjoint module {lean}`L` with the coadjoint module $`L^*`.
-/
noncomputable def killingDuality : L ≃ₗ⁅K,L⁆ Dual K L :=
  (killingForm K L).lieModuleEquivDual (IsKilling.killingForm_nondegenerate K L)
    (LieModule.traceForm_lieInvariant K L L)

/-- The Killing duality sends {lean}`x` to the linear form $`y \mapsto \kappa(x, y)`. -/
@[simp]
theorem killingDuality_apply (x y : L) : killingDuality K L x y = killingForm K L x y :=
  LinearMap.BilinForm.lieModuleEquivDual_apply _ _ _ x y

/-- The inverse of the Killing duality sends a linear form {lean}`f` to the element $`x` with
$`\kappa(x, y) = f y` for all {lean}`y`. -/
@[simp]
theorem killingForm_killingDuality_symm_apply (f : Dual K L) (y : L) :
    killingForm K L ((killingDuality K L).symm f) y = f y :=
  LinearMap.BilinForm.apply_lieModuleEquivDual_symm_apply _ _ _ f y

/-- The linear map underlying the Killing duality is the Killing form, read as a linear map
$`L \to L^*`. -/
theorem toLinearMap_killingDuality :
    ((killingDuality K L : L ≃ₗ[K] Dual K L) : L →ₗ[K] Dual K L) = killingForm K L :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ killingDuality_apply K L x y

/-- The nondegenerate Killing form of a finite-dimensional Lie algebra is a perfect pairing. -/
instance killingForm_isPerfPair : (killingForm K L).IsPerfPair := by
  rw [← toLinearMap_killingDuality K L]
  exact LinearMap.IsPerfPair.of_bijective _ (killingDuality K L : L ≃ₗ[K] Dual K L).bijective

variable {K L} in
/-- The inverse of the Killing duality sends the {lean}`i`-th coordinate functional of a basis
{lean}`b` to the {lean}`i`-th element of the Killing-dual basis of {lean}`b`. -/
@[simp]
theorem killingDuality_symm_coord {ι : Type*} [DecidableEq ι] [Finite ι]
    (b : Module.Basis ι K L) (i : ι) :
    (killingDuality K L).symm (b.coord i) = killingDualBasis b i := by
  refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate K L).1 _ fun y ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, killingForm_killingDuality_symm_apply, Basis.coord_apply]
  rw [LinearMap.BilinForm.repr_apply_eq_apply_dualBasis (IsKilling.killingForm_nondegenerate K L),
    sub_self]

variable {K L} in
/-- *The Killing Casimir tensor in any basis.* For every finite basis {lean}`b` of {lean}`L`,
{lean}`(killingForm K L).casimir` equals {lean}`∑ i, b i ⊗ₜ[K] killingDualBasis b i`. -/
theorem casimir_killingForm_eq_sum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : Module.Basis ι K L) :
    (killingForm K L).casimir = ∑ i, b i ⊗ₜ[K] killingDualBasis b i := by
  have hdb : ⇑((killingForm K L).leftDualBasis b) = killingDualBasis b :=
    (((killingForm K L).eq_leftDualBasis_iff b).2
      (LinearMap.BilinForm.apply_dualBasis_left
        (IsKilling.killingForm_nondegenerate K L) b)).symm
  rw [LinearMap.casimir_eq_sum_tmul_leftDualBasis (killingForm K L) b]
  simp only [hdb]

/-- *The Killing Casimir tensor {lean}`(killingForm K L).casimir` is invariant under the diagonal
adjoint action.* -/
@[simp]
theorem lie_casimir_killingForm_eq_zero (z : L) : ⁅z, (killingForm K L).casimir⁆ = 0 := by
  set b := Module.finBasis K L
  rw [casimir_killingForm_eq_sum b, lie_sum]
  simp_rw [TensorProduct.LieModule.lie_tmul_right, Finset.sum_add_distrib]
  exact sum_apply_lie_killingDualBasis_add_eq_zero (TensorProduct.mk K L L) b z

end TauCeti
