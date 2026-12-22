/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Dual.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinates of the standard basis of a monoid algebra

Mathlib defines the standard basis {name}`MonoidAlgebra.basis` applied to $`X` and $`k` of $`k[X]`
by setting {name (full := Module.Basis.repr)}`repr` to {name}`MonoidAlgebra.coeffLinearEquiv` but
records no lemma for the resulting {name}`repr`. This file is that missing bridge: the coordinates
in the standard basis are the coefficients.

It is all that is needed for the generic basis API -- {name}`Module.Basis.coe_sumCoords`,
{name}`Module.Basis.sumCoords_self_apply`,
{name (scope := "Mathlib.LinearAlgebra.Matrix.ToLin")}`LinearMap.toMatrix_apply` -- to compute in
terms of {name}`MonoidAlgebra.coeff`.

## Main statements

* {forward}`MonoidAlgebra.basis_repr`: the coordinates of $`k[X]` in the standard basis are the
  coefficients.
* {forward}`Module.Dual.coeff_basis_toDualEquiv_symm_apply`: the coefficients under the
  standard-basis dual equivalence are evaluations on basis vectors.
* {forward}`MonoidAlgebra.span_single_one_eq_span_single_one_iff`: distinct basis vectors
  {forward_lean (ns := AddMonoidAlgebra)}`single i 1` over a nontrivial semiring span distinct
  lines.
* {forward}`LinearMap.map_monoidAlgebra_single`:
  $`T(\operatorname{single}(g, r)) = r \cdot T(\operatorname{single}(g, 1))` for a linear map $`T`.
* {forward}`MonoidAlgebra.basis_constr_single`: the linear extension of $`\tau` along the standard
  basis takes $`\operatorname{single}(g, r)` to $`r \cdot \tau g`.
-/

public section

/-- The coordinates of $`k[X]` in the standard basis are the coefficients. -/
@[to_additive (attr := simp)]
theorem MonoidAlgebra.basis_repr {k : Type*} [Semiring k] {X : Type*} (v : MonoidAlgebra k X) :
    (MonoidAlgebra.basis X k).repr v = v.coeff :=
  rfl

/-- The coefficients of the vector corresponding to a functional under the standard-basis
identification $`k[X] \simeq \operatorname{Hom}_k(k[X], k)` are the values of the functional on the
basis. -/
@[simp]
theorem Module.Dual.coeff_basis_toDualEquiv_symm_apply {k : Type*} [CommSemiring k]
    {X : Type*} [Finite X] [DecidableEq X] (f : Module.Dual k (MonoidAlgebra k X)) (x : X) :
    ((MonoidAlgebra.basis X k).toDualEquiv.symm f).coeff x =
      f (MonoidAlgebra.single x 1) := by
  simpa using (MonoidAlgebra.basis X k).coord_toDualEquiv_symm_apply x f

/-- Over a nontrivial semiring, the basis vectors
{forward_lean (ns := AddMonoidAlgebra)}`single i 1` and
{forward_lean (ns := AddMonoidAlgebra)}`single j 1` of a monoid algebra span the same line exactly
when $`i = j`. -/
@[simp]
theorem MonoidAlgebra.span_single_one_eq_span_single_one_iff {R : Type*} [Semiring R]
    [Nontrivial R] {ι : Type*} {i j : ι} :
    R ∙ MonoidAlgebra.single i (1 : R) = R ∙ MonoidAlgebra.single j (1 : R) ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi := h.le (Submodule.mem_span_singleton_self (MonoidAlgebra.single i (1 : R)))
  simpa using (MonoidAlgebra.single_mem_span_single (s := {j})).mp (by simpa using hi)

/-- A linear map on a monoid algebra takes $`\operatorname{single}(g, r)` to {lean}`r` times its
value on {forward_lean (ns := AddMonoidAlgebra)}`single g 1`. -/
theorem LinearMap.map_monoidAlgebra_single {R M N : Type*} [Semiring R] [AddCommMonoid N]
    [Module R N] (T : MonoidAlgebra R M →ₗ[R] N) (g : M) (r : R) :
    T (MonoidAlgebra.single g r) = r • T (MonoidAlgebra.single g 1) := by
  rw [← T.map_smul, MonoidAlgebra.smul_single', mul_one]

section Constr

namespace MonoidAlgebra

variable {R M N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
  {S : Type*} [Semiring S] [Module S N] [SMulCommClass R S N]

/-- The linear extension of a function $`\tau : M \to N` to $`R[M]` along the standard basis takes
{lean}`single g r` to {lean}`r • τ g`. -/
@[simp]
theorem basis_constr_single (τ : M → N) (g : M) (r : R) :
    (basis M R).constr S τ (single g r) = r • τ g := by
  rw [LinearMap.map_monoidAlgebra_single, ← basis_apply R g, Module.Basis.constr_basis]

end MonoidAlgebra

end Constr
