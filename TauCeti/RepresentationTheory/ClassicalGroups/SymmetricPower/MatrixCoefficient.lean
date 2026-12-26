/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Topology.Algebra.MvPolynomial.LinearSubst
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix coefficients of the symmetric powers of the standard representation

Let {forward_lean}`(Pi.basisFun R (Fin n)).symmetricPower d`, written $`b`, be the basis of
$`\operatorname{Sym}^d(R^n)` by the pure symmetric tensors of standard basis vectors, indexed by the
unordered $`d`-tuples $`s` of indices. Multiplying out
({name}`TauCeti.symPowerRepEquivPolynomialRep`) sends the basis vector at $`s` to the monomial
$`X^s` with exponent vector {name}`Multiset.toFinsupp` of $`s`, so the coordinates of a symmetric
tensor are coefficients of a form, and the matrix coefficients of $`g \in \operatorname{GL}_n(R)`
acting on $`\operatorname{Sym}^d(R^n)` are the coefficients of the substituted monomials $`X^t(g)`:
polynomials with integer coefficients in the entries of $`g`.

Two consequences make the symmetric powers _integral_ and _continuous_. A ring homomorphism
$`f : R \to S` maps the matrix of $`g` on $`\operatorname{Sym}^d(R^n)` to the matrix of $`f(g)` on
$`\operatorname{Sym}^d(S^n)`; for $`\mathbb{Z}_p \to K` this says that
$`\operatorname{GL}_n(\mathbb{Z}_p)` preserves the lattice $`\operatorname{Sym}^d(\mathbb{Z}_p^n)`
of $`\operatorname{Sym}^d(K^n)`. And over a topological ring the matrix of $`g` depends continuously
on $`g`.

## Main results

* {forward}`TauCeti.coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun`: the basis vector at
  $`s` multiplies out to the monomial with exponent vector {name}`Multiset.toFinsupp` of $`s`.
* {forward}`TauCeti.coeff_symPowerRepEquivPolynomialRep`: the coordinate of a symmetric tensor at
  $`s` is the coefficient of that monomial.
* {forward}`TauCeti.toMatrix_symPowerRep_apply`: the matrix coefficients of $`g` are the
  coefficients of the substituted monomials.
* {forward}`TauCeti.toMatrix_symPowerRep_map`: the matrix of $`g` on the symmetric power commutes
  with changing the coefficient ring.
* {forward}`TauCeti.continuous_toMatrix_symPowerRep`: over a topological ring the matrix of $`g` is
  continuous in $`g`.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

variable {R : Type} [CommRing R] {n d : ℕ}

/-- The basis vector of $`\operatorname{Sym}^d(R^n)` indexed by an unordered {lean}`d`-tuple
{lean}`s` of indices multiplies out to the monomial with exponent vector {name}`Multiset.toFinsupp`
of $`s`, the product of the variables listed by {lean}`s`. -/
theorem coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d ((Pi.basisFun R (Fin n)).symmetricPower d s) :
        MvPolynomial (Fin n) R) =
      monomial (Multiset.toFinsupp (s : Multiset (Fin n))) 1 := by
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
  simp only [Pi.basisFun_apply, coe_symPowerRepEquivPolynomialRep_tprod_single, Sym.coe_ofFn,
    ← Fin.univ_val_map, ← prod_map_X_eq_monomial, Multiset.map_map, Finset.prod_eq_multiset_prod,
    Function.comp_def]

/-- *The coordinates of a symmetric tensor are coefficients of a form.* The coordinate at {lean}`s`
of $`x \in \operatorname{Sym}^d(R^n)` in the basis {lean}`(Pi.basisFun R (Fin n)).symmetricPower d`
is the coefficient, in the form that {lean}`x` multiplies out to, of the monomial with exponent
vector {name}`Multiset.toFinsupp` of $`s`. -/
theorem coeff_symPowerRepEquivPolynomialRep (x : Sym[R]^d(Fin n → R)) (s : Sym (Fin n) d) :
    (symPowerRepEquivPolynomialRep R n d x : MvPolynomial (Fin n) R).coeff
        (Multiset.toFinsupp (s : Multiset (Fin n))) =
      ((Pi.basisFun R (Fin n)).symmetricPower d).repr x s := by
  classical
  let b := (Pi.basisFun R (Fin n)).symmetricPower d
  let L : Sym[R]^d(Fin n → R) →ₗ[R] R := (lcoeff R (Multiset.toFinsupp (s : Multiset (Fin n)))).comp
    ((Submodule.subtype _).comp (symPowerRepEquivPolynomialRep R n d).toLinearMap)
  have hL : L = b.coord s := b.ext fun t ↦ by
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Representation.Equiv.coe_toLinearMap,
      Submodule.coe_subtype, coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun,
      lcoeff_apply, coeff_monomial, Module.Basis.coord_apply, b, Module.Basis.repr_self,
      Finsupp.single_apply, Multiset.toFinsupp.injective.eq_iff, Sym.coe_inj]
  exact LinearMap.congr_fun hL x

/-- *The matrix coefficients of a symmetric power are coefficients of substituted monomials.* In the
basis {lean}`(Pi.basisFun R (Fin n)).symmetricPower d`, the entry at $`(s, t)` of the matrix of
{lean}`g` acting on $`\operatorname{Sym}^d(R^n)` is the coefficient of $`X^s` in $`X^t(g)`, the
monomial $`X^t` with the standard vectors substituted by their images under {lean}`g`, where $`X^s`
and $`X^t` are the monomials with exponent vectors {name}`Multiset.toFinsupp` of $`s` and
{lean}`Multiset.toFinsupp (t : Multiset (Fin n))`. -/
theorem toMatrix_symPowerRep_apply (g : GL (Fin n) R) (s t : Sym (Fin n) d) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) s t =
      (polynomialAction (g : Matrix (Fin n) (Fin n) R)
        (monomial (Multiset.toFinsupp (t : Multiset (Fin n))) 1)).coeff
        (Multiset.toFinsupp (s : Multiset (Fin n))) := by
  rw [LinearMap.toMatrix_apply, ← coeff_symPowerRepEquivPolynomialRep,
    coe_symPowerRepEquivPolynomialRep_symPowerRep,
    coe_symPowerRepEquivPolynomialRep_symmetricPower_basisFun]

/-- *Symmetric powers commute with changing the coefficient ring.* For a ring homomorphism
{lean}`f : R →+* S` and $`g \in \operatorname{GL}_n(R)`, the matrix of $`f(g)` acting on
$`\operatorname{Sym}^d(S^n)` is the image under {lean}`f` of the matrix of {lean}`g` acting on
$`\operatorname{Sym}^d(R^n)`, in the bases of pure symmetric tensors of standard basis vectors. In
particular $`\operatorname{GL}_n(R)` preserves the {lean}`R`-lattice of $`\operatorname{Sym}^d(S^n)`
spanned by these basis vectors. -/
theorem toMatrix_symPowerRep_map {S : Type} [CommRing S] (f : R →+* S) (g : GL (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun S (Fin n)).symmetricPower d)
        ((Pi.basisFun S (Fin n)).symmetricPower d)
        (symPowerRep S n d (GeneralLinearGroup.map f g)) =
      (LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g)).map f := by
  ext s t
  rw [map_apply, toMatrix_symPowerRep_apply, toMatrix_symPowerRep_apply, ← coeff_map,
    polynomialAction_eq_linearSubst_transpose, polynomialAction_eq_linearSubst_transpose,
    map_linearSubst, map_monomial, f.map_one, GeneralLinearGroup.val_map_apply,
    transpose_map]

/-- *The matrix of a symmetric power is continuous.* Over a topological ring, the matrix of
$`g \in \operatorname{GL}_n(R)` acting on $`\operatorname{Sym}^d(R^n)`, in the basis of pure
symmetric tensors of standard basis vectors, depends continuously on $`g`: its entries are
polynomials in the entries of $`g`. -/
theorem continuous_toMatrix_symPowerRep [TopologicalSpace R] [IsTopologicalSemiring R] :
    Continuous fun g : GL (Fin n) R ↦
      LinearMap.toMatrix ((Pi.basisFun R (Fin n)).symmetricPower d)
        ((Pi.basisFun R (Fin n)).symmetricPower d) (symPowerRep R n d g) := by
  refine continuous_pi fun s ↦ continuous_pi fun t ↦ ?_
  simp_rw [toMatrix_symPowerRep_apply, polynomialAction_eq_linearSubst_transpose]
  exact (continuous_coeff_linearSubst _ _).comp Units.continuous_val.matrix_transpose

end TauCeti
