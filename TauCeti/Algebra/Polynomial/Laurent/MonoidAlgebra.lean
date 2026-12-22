/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RepresentationTheory.Rep.Iso
import scripts.DocRoles

set_option doc.verso true

/-!
# The group ring of an infinite cyclic group

The ring of Laurent polynomials $`R[T;T^{-1}]` is Mathlib's {name}`AddMonoidAlgebra` of
$`R` over {name}`Int`, the group ring of the integers written additively. So an isomorphism
$`e : G \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})` identifies the group ring $`R[G]` with
$`R[T;T^{-1}]`, the element $`g` going to $`T^n` for $`e(g) = \operatorname{ofAdd}(n)`
({forward}`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`). The fundamental group of the circle,
through its winding number, is the example that motivates it: modules over the group ring of
$`\pi_1(S^1)` are modules over $`R[T;T^{-1}]`. On the module over $`R[T;T^{-1}]` of a representation
$`\rho` of $`G`, $`T^n` acts as the group element $`g` with $`e(g) = \operatorname{ofAdd}(n)`
({forward}`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`).

## Main definitions

* {forward}`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`: the group ring of an infinite cyclic
  group, with a chosen generator, is the ring of Laurent polynomials.

## Main results

* {forward}`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`: $`T^n` acts on a representation as the group
  element $`g` with $`e(g) = \operatorname{ofAdd}(n)`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R] {G : Type*} [Monoid G]

/-- *The group ring of an infinite cyclic group is the ring of Laurent polynomials*: an isomorphism
{lean}`e : G ≃* Multiplicative ℤ` identifies $`R[G]` with {lean}`R[T;T⁻¹]`, the element $`g` going
to $`T^n` for $`e(g) = \operatorname{ofAdd}(n)`. -/
def monoidAlgebraRingEquivLaurentPolynomial (e : G ≃* Multiplicative ℤ) :
    MonoidAlgebra R G ≃+* R[T;T⁻¹] :=
  (MonoidAlgebra.mapDomainRingEquiv R e).trans <|
    (MonoidAlgebra.toAdditive R (Multiplicative ℤ)).trans
      (AddMonoidAlgebra.mapDomainRingEquiv R (AddEquiv.additiveMultiplicative ℤ))

/-- The monomial {lean}`MonoidAlgebra.single g r` goes to $`C(r) \cdot T(n)` for
$`e(g) = \operatorname{ofAdd}(n)`. -/
@[simp]
theorem monoidAlgebraRingEquivLaurentPolynomial_single (e : G ≃* Multiplicative ℤ) (g : G)
    (r : R) :
    monoidAlgebraRingEquivLaurentPolynomial R e (MonoidAlgebra.single g r) =
      C r * T (e g).toAdd := by
  simp [monoidAlgebraRingEquivLaurentPolynomial]

/-- $`T^n` comes from the group element $`g` with $`e(g) = \operatorname{ofAdd}(n)`. -/
@[simp]
theorem monoidAlgebraRingEquivLaurentPolynomial_symm_T (e : G ≃* Multiplicative ℤ) (n : ℤ) :
    (monoidAlgebraRingEquivLaurentPolynomial R e).symm (T n) =
      MonoidAlgebra.single (e.symm (.ofAdd n)) 1 := by
  rw [RingEquiv.symm_apply_eq]
  simp

end Semiring

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- *{name}`T` acts as the chosen generator*: on the module over {lean}`R[T;T⁻¹]` of a
representation {lean}`ρ` of {lean}`G`, the restriction of scalars of its module over $`R[G]` along
{name}`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`, $`T^n` acts as the group element $`g` with
$`e(g) = \operatorname{ofAdd}(n)`. The carrier of this module is {lean}`ρ.asModule`, which
{lean}`ρ.asModuleEquiv` identifies with the space of {lean}`ρ`. -/
theorem T_smul_eq_asModuleEquiv_symm_rho (e : G ≃* Multiplicative ℤ) {V : Type*}
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (n : ℤ)
    (v : (ModuleCat.restrictScalars
      (monoidAlgebraRingEquivLaurentPolynomial R e).symm.toRingHom).obj
        (Rep.equivalenceModuleMonoidAlgebra.functor.obj (Rep.of ρ))) :
    (T n : R[T;T⁻¹]) • v = ρ.asModuleEquiv.symm (ρ (e.symm (.ofAdd n)) (ρ.asModuleEquiv v)) := by
  apply ρ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, ModuleCat.restrictScalars.smul_def, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, monoidAlgebraRingEquivLaurentPolynomial_symm_T]
  -- `v` lies in `ρ.asModule`, the carrier of both modules, so `ρ.asModuleEquiv` applies to it.
  exact (ρ.asModuleEquiv_map_smul (MonoidAlgebra.single _ 1) v).trans (by simp)

end TauCeti
