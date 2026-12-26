/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.LinearAlgebra.Dimension.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Module-finiteness, monomial coordinates, and linear maps on multivariate polynomials

{name}`MvPolynomial.map` $`f` is a finite ring map whenever $`f` is: a family generating $`S` over
$`R` generates $`S[\sigma]` over $`R[\sigma]` once its members are read as constants.
Moreover, module-finiteness of {name}`MvPolynomial.aeval` $`x` is preserved under precomposition
with any surjective reindexing of the variables ({forward}`AlgHom.Finite.aeval_comp_of_surjective`).

The {name}`MvPolynomial.map` lemma is the coefficient-extension half of the finiteness that Stacks
10.161.13 (tag 032O) records as "$`R'[x^{1/q}]` is finite over $`R[x]`"; the half about
{name (scope := "Mathlib.Algebra.MvPolynomial.Expand")}`MvPolynomial.expand`
lives in {module -checked}`TauCeti.RingTheory.MvPolynomial.Expand`. Nothing here mentions
{name (scope := "Mathlib.Algebra.MvPolynomial.Expand")}`MvPolynomial.expand`
which is why it sits in this file rather than that one.

The coordinates of a polynomial in the monomial basis {name}`MvPolynomial.basisMonomials` are its
coefficients ({forward}`MvPolynomial.basisMonomials_repr_apply`). Correspondingly, any $`R`-linear
map on $`R[\sigma]` expands over the support of a polynomial in terms of its values on
monomials ({forward}`MvPolynomial.linearMap_apply_eq_sum_coeff_smul`), yielding a monomial
divisibility criterion for linear forms ({forward}`MvPolynomial.dvd_dual_apply_of_forall_monomial`),
and over $`\mathbb{Z}` the monomials generate the polynomial ring as an additive group
({forward}`MvPolynomial.addSubgroupClosure_range_monomial_one`). On product variable types
$`\iota \times \sigma` with $`\iota` finite, every monomial factors as the product of the renamed
monomials of its curried slices ({forward}`MvPolynomial.monomial_eq_prod_rename_curry`). For
polynomials $`p` and $`q` in two disjoint sets of variables, the coefficients of $`p \cdot q` are
products of coefficients of $`p` and $`q`
({forward}`MvPolynomial.coeff_sumElim_rename_inl_mul_rename_inr`).

## Main results

* {forward}`TauCeti.MvPolynomial.finite_map`: {name}`MvPolynomial.map` $`f` is finite when $`f` is.
* {forward}`AlgHom.Finite.aeval_comp_of_surjective`: {name}`AlgHom.Finite` for
  {name}`MvPolynomial.aeval` $`x` implies {name}`AlgHom.Finite` for {name}`MvPolynomial.aeval`
  $`x \circ e` when $`e` is surjective.
* {forward}`MvPolynomial.basisMonomials_repr_apply`: coordinates in the monomial basis are
  coefficients.
* {forward}`MvPolynomial.addSubgroupClosure_range_monomial_one`: the monomials generate
  $`\mathbb{Z}[\sigma]` as an additive group.
* {forward}`MvPolynomial.linearMap_apply_eq_sum_coeff_smul`: any $`R`-linear map on
  $`R[\sigma]` expands as a sum over $`\operatorname{support}(\psi)` of
  $`\operatorname{coeff}(\alpha, \psi) \cdot m(\operatorname{monomial}(\alpha, 1))`.
* {forward}`MvPolynomial.dvd_dual_apply_of_forall_monomial`: divisibility criterion for a linear
  form on $`R[\sigma]` via monomials.
* {forward}`MvPolynomial.monomial_eq_prod_rename_curry`: every monomial in $`R[\iota \times \sigma]`
  factors as the product over $`j : \iota` of the renamed monomials of its curried slices
  $`\operatorname{curry}(\nu)(j)`.
* {forward}`MvPolynomial.coeff_sumElim_rename_inl_mul_rename_inr`: the coefficient of $`x^a y^b` in
  $`p(x) q(y)`, for polynomials $`p` and $`q` in the disjoint sets of variables $`x` and $`y`, is
  the coefficient of $`x^a` in $`p` times the coefficient of $`y^b` in $`q`.

## Provenance

The argument for {forward (full := TauCeti.MvPolynomial.finite_map)}`finite_map` is Stacks 10.161.13
(tag 032O), which is univariate and whose proof records it as "Since $`R` is N-2 we see that $`R'`
is finite over $`R` and hence $`R'[x^{1/q}]` is finite over $`R[x]`"; the multivariate form is not
claimed as source material.
-/

public section

namespace MvPolynomial

/-- The coordinates of a polynomial in the monomial basis are its coefficients. -/
@[simp]
theorem basisMonomials_repr_apply {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R)
    (s : σ →₀ ℕ) : (basisMonomials σ R).repr p s = p.coeff s :=
  (rfl)

/-- Scaling {lean}`monomial ν 1` by {lean}`c` yields {lean}`monomial ν c`. -/
theorem smul_monomial_one {σ R : Type*} [CommSemiring R] (ν : σ →₀ ℕ) (c : R) :
    c • monomial ν (1 : R) = monomial ν c := by
  simp [smul_monomial]

/-- The monomials $`x^s` generate the integral polynomial ring $`\mathbb{Z}[\sigma]` as an additive
group. -/
theorem addSubgroupClosure_range_monomial_one {σ : Type*} :
    AddSubgroup.closure (Set.range fun s : σ →₀ ℕ => (monomial s 1 : MvPolynomial σ ℤ)) = ⊤ := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, ← coe_basisMonomials, Module.Basis.span_eq,
    Submodule.top_toAddSubgroup]

/-- An {lean}`R`-linear map on {lean}`MvPolynomial σ R` is determined by its values on monomials:
{lean}`m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1)`. -/
theorem linearMap_apply_eq_sum_coeff_smul {σ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (ψ : MvPolynomial σ R) (m : MvPolynomial σ R →ₗ[R] M) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← map_smul, smul_monomial_one]

/-- If for each exponent $`\alpha` either {lean}`z` divides the coefficient of $`\alpha` in
{lean}`ψ` or the linear form {lean}`m` vanishes on {forward_lean}`monomial α 1`, then {lean}`z`
divides {lean}`m ψ`. -/
theorem dvd_dual_apply_of_forall_monomial {σ R : Type*} [CommSemiring R] (ψ : MvPolynomial σ R)
    {m : Module.Dual R (MvPolynomial σ R)} {z : R}
    (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [ψ.linearMap_apply_eq_sum_coeff_smul]
  refine Finset.dvd_sum fun α _ ↦ ?_
  rw [smul_eq_mul]
  by_cases h_dvd : z ∣ ψ.coeff α
  · exact dvd_mul_of_dvd_left h_dvd _
  · simp [h_all α h_dvd]

/-- Every monomial in {lean}`MvPolynomial (ι × σ) R` factors as the product over $`j : \iota` of the
renamed monomials of its curried slices $`\operatorname{curry}(\nu)(j)`. -/
theorem monomial_eq_prod_rename_curry {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (ν : ι × σ →₀ ℕ) :
    monomial ν (1 : R) = ∏ j : ι, rename (fun v : σ ↦ (j, v)) (monomial (ν.curry j) 1) := by
  classical
  simp_rw [rename_monomial]
  rw [← monomial_sum_one]
  refine congrArg (monomial · 1) ?_
  ext ⟨j, v⟩
  conv_rhs => rw [← FunLike.evalAddMonoidHom_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [FunLike.evalAddMonoidHom_apply,
      Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective j), Finsupp.curry_apply]
  · intro i _ hij
    rw [FunLike.evalAddMonoidHom_apply, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨u, hu⟩
    exact hij (Prod.mk.inj hu).1
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- *The coefficients of a product of polynomials in two disjoint sets of variables*: writing
{lean}`p` in the variables {name (full := MvPolynomial.X)}`X` of {name}`Sum.inl` $`i` and {lean}`q`
in the variables {name (full := MvPolynomial.X)}`X` of {name}`Sum.inr` $`j`, the coefficient of the
monomial with exponents {lean}`a` on the first set and {lean}`b` on the second is the coefficient of
$`x^a` in {lean}`p` times the coefficient of $`y^b` in {lean}`q`. -/
theorem coeff_sumElim_rename_inl_mul_rename_inr {σ τ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (q : MvPolynomial τ R) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (rename Sum.inl p * rename Sum.inr q).coeff (a.sumElim b) = p.coeff a * q.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, add_apply, hp, hp']
  | monomial s c =>
  induction q using MvPolynomial.induction_on' with
  | add q q' hq hq' =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, add_apply, hq, hq']
  | monomial t c' =>
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add,
    coeff_monomial, coeff_monomial, coeff_monomial]
  have hinj : a.sumElim b = s.sumElim t ↔ a = s ∧ b = t :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans Prod.mk_inj
  simp only [hinj, ite_and]
  split_ifs <;> simp

end MvPolynomial

/-- Module-finiteness of {name}`MvPolynomial.aeval` $`x` is preserved under precomposition with a
surjective reindexing of the variables. -/
theorem AlgHom.Finite.aeval_comp_of_surjective {σ τ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : τ → A} {e : σ → τ} (hx : (MvPolynomial.aeval (R := R) x).Finite)
    (he : Function.Surjective e) :
    (MvPolynomial.aeval (R := R) (x ∘ e)).Finite := by
  rw [← MvPolynomial.aeval_comp_rename]
  exact hx.comp (.of_surjective _ (MvPolynomial.rename_surjective e he))

namespace TauCeti

-- `MvPolynomial.algebraMvPolynomial` is deliberately not a global instance: it diamonds for
-- `Algebra (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ S))`. Mathlib installs it locally
-- wherever the `MvPolynomial σ R`-algebra structure on `MvPolynomial σ S` is wanted, and the
-- pushout and scalar-tower instances used below are stated under it.
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Polynomial rings preserve module-finiteness of the coefficient map: {lean}`MvPolynomial.map f`
is a finite ring map whenever {lean}`f` is. -/
theorem MvPolynomial.finite_map {σ R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Finite) : (MvPolynomial.map (σ := σ) f).Finite := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Module.Finite R S := hf
  -- `MvPolynomial σ S` is the base change of `S` along `R → MvPolynomial σ R`. Stating that as a
  -- `have` is load-bearing: unifying `IsBaseChange.finite` against the goal directly forces the
  -- `MvPolynomial σ R`-algebra structure to be `(MvPolynomial.map f).toAlgebra`, for which the
  -- scalar tower is not an instance, whereas Mathlib's pushout is stated for `algebraMvPolynomial`.
  have h : Module.Finite (MvPolynomial σ R) (MvPolynomial σ S) :=
    IsBaseChange.finite
      (Algebra.IsPushout.out (R := R) (S := MvPolynomial σ R) (R' := S) (S' := MvPolynomial σ S))
  exact h

end TauCeti
