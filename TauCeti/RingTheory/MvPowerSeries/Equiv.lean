/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivalences and coefficient formulas for power series

## Viewing a one-variable power series in one variable of a family

{name}`PowerSeries.toMvPowerSeries` $`i` views a one-variable power series as a multivariate one in
the single variable $`i`. Mathlib records that it is an algebra map, how it acts on $`C` and $`X`,
that it is injective, and that its coefficients vanish off the powers of $`i`
({name}`PowerSeries.toMvPowerSeries_coeff_eq_zero`); this file adds the remaining half, the value of
the coefficients that do not vanish. Consequently a product $`\prod_s g_s(X_s)` of one-variable
series placed in distinct variables has the coefficients $`\prod_s \operatorname{coeff}(e(s), g_s)`.

## Separating two families of variables

Power series in the variables $`\sigma \oplus \tau` are power series in $`\sigma` whose coefficients
are power series in $`\tau` ({forward}`MvPowerSeries.sumAlgEquiv`), over any $`R`-algebra $`A` of
coefficients, commutative or not. This is the power-series analogue of Mathlib's
{name}`MvPolynomial.sumAlgEquiv`, and generalizes Mathlib's {name}`MvPowerSeries.optionEquivLeft`,
which separates a single variable. It underlies the identification of restricted series in two
families of variables with iterated restricted series
({name (scope := "TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum")}`TauCeti.MvPowerSeries.restrictedSumEquiv`).

## Power series as the adic completion of polynomials

For finitely many variables, Mathlib identifies $`R[[X_{\sigma}]]` with the adic completion of
$`R[X_{\sigma}]` along the ideal of the variables ({name}`MvPowerSeries.toAdicCompletionAlgEquiv`).
The inverse of this isomorphism sends the image of a polynomial in the completion to the polynomial
read as a power series ({forward}`MvPowerSeries.toAdicCompletionAlgEquiv_symm_of`).

## Main results

* {forward}`PowerSeries.coeff_toMvPowerSeries`: the coefficients of
  {name}`PowerSeries.toMvPowerSeries` applied to $`w` in the variable $`i`.
* {forward}`PowerSeries.constantCoeff_toMvPowerSeries`: its constant coefficient.
* {forward}`PowerSeries.coeff_prod_toMvPowerSeries`: the coefficients of a product of one-variable
  series placed in separate variables.
* {forward}`PowerSeries.toMvPowerSeries_unit`: for the index type {name}`Unit`, the embedding is the
  identity.
* {forward}`PowerSeries.subst_toMvPowerSeries_toMvPowerSeries`: substituting $`\chi(X_t)` for every
  variable commutes with placing a one-variable series in a single variable.
* {forward}`MvPowerSeries.finSuccEquiv_apply`: Mathlib's finite splitting as a renaming followed by
  {name}`MvPowerSeries.optionEquivLeft`.
* {forward}`MvPowerSeries.sumAlgEquiv`: the algebra isomorphism
  {lean}`∀ (R A σ τ : Type) [CommSemiring R] [Semiring A] [Algebra R A], MvPowerSeries (σ ⊕ τ) A ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ A)`.
* {forward}`MvPowerSeries.coeff_coeff_sumAlgEquiv` and
  {forward}`MvPowerSeries.coeff_sumAlgEquiv_symm`: its coefficients.
* {forward}`MvPowerSeries.sumAlgEquiv_C`: its action on constants, with inverse
  {forward}`MvPowerSeries.sumAlgEquiv_symm_C`.
* {forward}`MvPowerSeries.sumAlgEquiv_X_inl` and {forward}`MvPowerSeries.sumAlgEquiv_X_inr`: its
  action on the variables, with inverses {forward}`MvPowerSeries.sumAlgEquiv_symm_X` and
  {forward}`MvPowerSeries.sumAlgEquiv_symm_C_X`.
* {forward}`MvPowerSeries.toAdicCompletionAlgEquiv_symm_of`: the inverse of Mathlib's completion
  isomorphism on the image of a polynomial.

## Provenance

{forward}`PowerSeries.coeff_toMvPowerSeries` is adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, revision
[66889eada51a][EllipticCurves-66889ea]), [EllipticCurves/WeierstrassFormalGroup/Chord.lean][Chord],
the private lemma on the coefficients of a renaming into a single variable. There it is stated for
the renaming of variables along the constant map to $`s` and only where it is used; here it is
stated for the {name}`PowerSeries.toMvPowerSeries` spelling of that map, which is Mathlib's, and it
carries no elliptic content so it is recorded on its own.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Chord]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean
-/

public section

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The coefficients of a one-variable power series viewed in the single variable {lean}`i`: the
coefficient of a monomial {lean}`d` is the {lean}`d i`-th coefficient of the original series if
{lean}`d` is a power of {lean}`i`, and $`0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries (i : σ) (w : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then coeff (d i) w else 0 := by
  rw [toMvPowerSeries_apply]
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ)
        (Finsupp.single () (d i)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := MvPowerSeries.coeff_embDomain_rename
      (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ) w (Finsupp.single () (d i))
    rw [← hd] at h1
    exact h1
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp

omit [DecidableEq σ] in
/-- The coefficients of a product $`\prod_s g_s(X_s)` of one-variable power series, each placed in
its own variable: the coefficient of the monomial {lean}`e` is
$`\prod_s \operatorname{coeff}(e(s), g_s)`. -/
@[simp]
theorem coeff_prod_toMvPowerSeries [Fintype σ] (g : σ → PowerSeries R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (∏ s, (g s).toMvPowerSeries s) = ∏ s, coeff (e s) (g s) := by
  classical
  -- Only the splitting `e = ∑ s, single s (e s)` of `e` into its coordinates contributes.
  let l₀ : σ →₀ σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s ↦ Finsupp.single s (e s)
  rw [MvPowerSeries.coeff_prod, Finset.sum_eq_single l₀]
  · simp [l₀]
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    by_contra h
    have hs (s : σ) : l s = Finsupp.single s (l s s) := by
      by_contra hs
      exact h (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]))
    refine hne (Finsupp.ext fun s ↦ ?_)
    have he : e s = l s s := by
      rw [← hl.1, sum_apply, Finset.sum_eq_single s]
      · intro t _ hts
        rw [hs t, Finsupp.single_eq_of_ne hts.symm]
      · simp
    rw [hs s, ← he]
    simp [l₀]
  · intro h
    exact absurd (by simp [l₀, Finset.mem_finsuppAntidiag, Finsupp.univ_sum_single]) h

omit [DecidableEq σ] in
/-- A one-variable power series viewed in the single variable {lean}`i` keeps its constant
coefficient. -/
@[simp]
theorem constantCoeff_toMvPowerSeries (i : σ) (w : PowerSeries R) :
    MvPowerSeries.constantCoeff (w.toMvPowerSeries i) = constantCoeff w :=
  MvPowerSeries.constantCoeff_rename _ w

omit [DecidableEq σ] in
/-- Base change commutes with viewing a one-variable series in a single variable {lean}`i`. -/
@[simp]
theorem map_toMvPowerSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (w : PowerSeries R) :
    MvPowerSeries.map φ (w.toMvPowerSeries i) = (PowerSeries.map φ w).toMvPowerSeries i := by
  simp only [toMvPowerSeries_apply, PowerSeries.map, ← MvPowerSeries.rename_map]

omit [DecidableEq σ] in
/-- Viewing a one-variable power series in the only variable of {name}`Unit` does nothing. -/
@[simp]
theorem toMvPowerSeries_unit (i : Unit) (w : PowerSeries R) : w.toMvPowerSeries i = w := by
  rw [toMvPowerSeries_apply, Subsingleton.elim (fun _ ↦ i) id, MvPowerSeries.rename_id,
    AlgHom.id_apply]

omit [DecidableEq σ] in
/-- Substituting $`\chi(X_t)` for every variable $`X_t` in a one-variable series {lean}`g` placed in
the variable $`X_s` gives the composite $`g(\chi)` placed in $`X_s`. -/
theorem subst_toMvPowerSeries_toMvPowerSeries {R : Type*} [CommRing R] {χ : PowerSeries R}
    (hχ : constantCoeff χ = 0) (g : PowerSeries R) (s : σ) :
    (g.toMvPowerSeries s).subst (fun t ↦ χ.toMvPowerSeries t) =
      toMvPowerSeries s (g.subst χ) := by
  rw [subst_toMvPowerSeries (MvPowerSeries.HasSubst.toMvPowerSeries hχ),
    toMvPowerSeries_eq_subst (f := g.subst χ),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hχ) (HasSubst.X s),
    ← toMvPowerSeries_eq_subst]

end PowerSeries

namespace MvPowerSeries

open Finset

/-- The finite splitting first reindexes with {name}`finSuccEquiv` and then separates the variable
indexed by {name}`none` with {name}`optionEquivLeft`. -/
theorem finSuccEquiv_apply {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPowerSeries (Fin (n + 1)) R) :
    finSuccEquiv R n f = optionEquivLeft (Fin n) R (renameEquiv R (_root_.finSuccEquiv n) f) :=
  (rfl)

section Semiring

variable (A σ τ : Type*)

/-- Reindexing coefficients by the two parts of a monomial and currying the resulting family.
Implementation detail of {forward}`sumAlgEquiv`. -/
private noncomputable def sumEquiv :
    MvPowerSeries (σ ⊕ τ) A ≃ MvPowerSeries σ (MvPowerSeries τ A) :=
  (Equiv.arrowCongr Finsupp.sumFinsuppEquivProdFinsupp (Equiv.refl A)).trans
    (Equiv.curry (σ →₀ ℕ) (τ →₀ ℕ) A)

variable {A σ τ} [Semiring A]

private theorem coeff_coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) A) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff b (coeff a (sumEquiv A σ τ f)) = coeff (a.sumElim b) f := (rfl)

private theorem sumEquiv_mul (f g : MvPowerSeries (σ ⊕ τ) A) :
    sumEquiv A σ τ (f * g) = sumEquiv A σ τ f * sumEquiv A σ τ g := by
  classical
  ext a b
  simp only [coeff_coeff_sumEquiv, coeff_mul, map_sum]
  rw [← Finsupp.image_sumElim_product_antidiagonal, sum_image, sum_product]
  rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ - ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ - h
  simp only [Prod.mk.injEq, Finsupp.ext_iff, Sum.forall, Finsupp.sumElim_inl,
    Finsupp.sumElim_inr] at h ⊢
  tauto

end Semiring

variable {R A σ τ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

variable (R A σ τ) in
/-- *Power series in $`\sigma \oplus \tau` are power series in {lean}`σ` over power series in
{lean}`τ`.* The coefficient of $`x^a` of the image of $`f` is the power series in {lean}`τ` whose
coefficient of $`y^b` is the coefficient of $`x^a y^b` in $`f`. The coefficients {lean}`A` form an
arbitrary, not necessarily commutative, {lean}`R`-algebra. This is the power-series analogue of
Mathlib's {name}`MvPolynomial.sumAlgEquiv`. -/
noncomputable def sumAlgEquiv :
    MvPowerSeries (σ ⊕ τ) A ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ A) where
  toEquiv := sumEquiv A σ τ
  map_mul' := sumEquiv_mul
  map_add' f g := by
    ext a b
    simp [coeff_coeff_sumEquiv]
  map_smul' r f := by
    ext a b
    simp [coeff_coeff_sumEquiv]

/-- The coefficients of {name}`sumAlgEquiv`: the coefficient of $`y^b` in the coefficient of $`x^a`
of the image of {lean}`f` is the coefficient of $`x^a y^b` in {lean}`f`. -/
@[simp]
theorem coeff_coeff_sumAlgEquiv (f : MvPowerSeries (σ ⊕ τ) A) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff b (coeff a (sumAlgEquiv R A σ τ f)) = coeff (a.sumElim b) f := (rfl)

/-- The coefficients of the inverse of {name}`sumAlgEquiv`: the coefficient of a monomial in
$`\sigma \oplus \tau` is read off from its {lean}`σ` and {lean}`τ` parts. -/
@[simp]
theorem coeff_sumAlgEquiv_symm (g : MvPowerSeries σ (MvPowerSeries τ A)) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : coeff (a.sumElim b) ((sumAlgEquiv R A σ τ).symm g) = coeff b (coeff a g) := by
  rw [← coeff_coeff_sumAlgEquiv (R := R), AlgEquiv.apply_symm_apply]

/-- {name}`sumAlgEquiv` sends a constant to the corresponding constant with constant coefficient. -/
@[simp]
theorem sumAlgEquiv_C (c : A) : sumAlgEquiv R A σ τ (C c) = C (C c) := by
  classical
  ext a b
  simp [coeff_C, apply_ite (coeff b), Finsupp.ext_iff, Sum.forall, ite_and]

/-- {name}`sumAlgEquiv` sends a variable of the first family to the corresponding variable. -/
@[simp]
theorem sumAlgEquiv_X_inl (i : σ) : sumAlgEquiv R A σ τ (X (.inl i)) = X i := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_X, ← Finsupp.sumElim_single_zero]
  split_ifs <;> simp_all [coeff_one, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]

/-- {name}`sumAlgEquiv` sends a variable of the second family to the corresponding variable, viewed
as a constant coefficient. -/
@[simp]
theorem sumAlgEquiv_X_inr (j : τ) : sumAlgEquiv R A σ τ (X (.inr j)) = C (X j) := by
  classical
  ext a b
  rw [coeff_coeff_sumAlgEquiv, coeff_X, coeff_C, ← Finsupp.sumElim_zero_single]
  split_ifs <;> simp_all [coeff_X, Finsupp.ext_iff, Sum.forall, Finsupp.single_apply]

/-- The inverse of {name}`sumAlgEquiv` sends a constant with constant coefficient to the
corresponding constant. -/
@[simp]
theorem sumAlgEquiv_symm_C (c : A) : (sumAlgEquiv R A σ τ).symm (C (C c)) = C c := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_C]

/-- The inverse of {name}`sumAlgEquiv` sends a variable to the corresponding variable of the first
family. -/
@[simp]
theorem sumAlgEquiv_symm_X (i : σ) : (sumAlgEquiv R A σ τ).symm (X i) = X (.inl i) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inl]

/-- The inverse of {name}`sumAlgEquiv` sends a constant variable to the corresponding variable of
the second family. -/
@[simp]
theorem sumAlgEquiv_symm_C_X (j : τ) : (sumAlgEquiv R A σ τ).symm (C (X j)) = X (.inr j) := by
  rw [AlgEquiv.symm_apply_eq, sumAlgEquiv_X_inr]

section AdicCompletion

variable {σ R : Type*} [Finite σ] [CommRing R]

/-- The inverse of the isomorphism {name}`MvPowerSeries.toAdicCompletionAlgEquiv` sends the image of
a polynomial in the adic completion to the polynomial read as a power series. -/
theorem toAdicCompletionAlgEquiv_symm_of (p : MvPolynomial σ R) :
    (toAdicCompletionAlgEquiv σ R).symm (AdicCompletion.of (MvPolynomial.idealOfVars σ R) _ p) =
      (p : MvPowerSeries σ R) := by
  rw [AlgEquiv.symm_apply_eq, toAdicCompletionAlgEquiv_apply, toAdicCompletion_coe]

end AdicCompletion

end MvPowerSeries
