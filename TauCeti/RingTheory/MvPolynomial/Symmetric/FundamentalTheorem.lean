/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import scripts.DocRoles

set_option doc.verso true

/-!
# Properties of elementary-symmetric coordinates in the fundamental theorem

Mathlib's fundamental theorem of symmetric polynomials ({name}`MvPolynomial.esymmAlgHom_injective`,
{name}`MvPolynomial.esymmAlgEquiv`) says that substituting the elementary symmetric polynomials
$`e_1, \ldots, e_n` of the variables of $`\sigma` into polynomials in $`n` variables is injective
when $`n \le \operatorname{card} \sigma`, and an algebra isomorphism onto the subalgebra
{name}`MvPolynomial.symmetricSubalgebra` of symmetric polynomials in the variables $`\sigma` over
$`R` when $`\operatorname{card} \sigma = n`.

This file records basic properties of this elementary-symmetric coordinate correspondence:

1. Writing the elementary symmetric polynomials as {name}`Multiset.esymm` of the multiset of
   variables gives {forward}`MvPolynomial.aeval_multiset_esymm_X_injective`, so an identity between
   polynomials in $`e_1, \ldots, e_n` follows from the corresponding identity evaluated at the
   elementary symmetric functions of a multiset of roots specialized to the variables.
2. Restating {name}`MvPolynomial.esymmAlgHom_injective` via
   {name}`algebraicIndependent_iff_injective_aeval` shows that $`e_1, \ldots, e_n` are algebraically
   independent when $`n \le \operatorname{card} \sigma`
   ({forward}`MvPolynomial.algebraicIndependent_esymm`), the form in which it combines with other
   algebraically independent families.
3. Because {name}`MvPolynomial.map` along $`f` sends each elementary symmetric polynomial over $`R`
   to the corresponding elementary symmetric polynomial over $`S`, the inverse of
   {name}`MvPolynomial.esymmAlgEquiv` commutes with changing coefficients along any ring
   homomorphism $`f` from $`R` to $`S` ({forward}`MvPolynomial.map_esymmAlgEquiv_symm`).
4. A symmetric polynomial homogeneous of degree $`m` corresponds under the inverse of
   {name}`MvPolynomial.esymmAlgEquiv` to a polynomial in $`e_1, \ldots, e_n` that is weighted
   homogeneous of weight $`m` for the weights $`i \mapsto i + 1`
   ({forward}`MvPolynomial.isWeightedHomogeneous_esymmAlgEquiv_symm`).
5. When $`\operatorname{card} \sigma = n + 1`, the last variable corresponds to the top elementary
   symmetric polynomial, so {forward_lean (ns := MvPolynomial)}`esymmAlgEquiv` maps the powers of
   the last variable $`X_{\operatorname{last}(n)}` onto those of $`e_{n+1}`
   ({forward}`MvPolynomial.map_esymmAlgEquiv_powers_X_last`), as needed to localize both sides.

Over an infinite integral domain a polynomial is moreover determined by its values, so a
polynomial $`P` in variables $`X 1, \ldots, X n` vanishes as soon as it vanishes at the elementary
symmetric functions $`e_1(p), \ldots, e_n(p)` of every family $`p : \operatorname{Fin}(n) \to K`.

## Main results

* {forward}`MvPolynomial.aeval_multiset_esymm_X_injective`: substituting the elementary symmetric
  functions of the multiset of variables is injective.
* {forward}`MvPolynomial.eq_zero_of_aeval_esymm_eq_zero`: a polynomial in the variables
  $`X 1, \ldots, X n` that vanishes at the elementary symmetric functions of every $`n`-tuple is
  zero.
* {forward}`MvPolynomial.algebraicIndependent_esymm`: the elementary symmetric polynomials
  $`e_1, \ldots, e_n` are algebraically independent when $`n \le \operatorname{card} \sigma`.
* {forward}`MvPolynomial.map_esymmAlgEquiv_symm`: the inverse of {name}`MvPolynomial.esymmAlgEquiv`
  commutes with {name}`MvPolynomial.map`.
* {forward}`MvPolynomial.isWeightedHomogeneous_esymmAlgEquiv_symm`: the expression of a degree-$`m`
  homogeneous symmetric polynomial in $`e_1, \ldots, e_n` is weighted homogeneous of weight $`m` for
  weights $`i \mapsto i + 1`.
* {forward}`MvPolynomial.map_esymmAlgEquiv_powers_X_last`:
  {forward_lean (ns := MvPolynomial)}`esymmAlgEquiv` maps the powers of the last variable onto the
  powers of the top elementary symmetric polynomial.
* {forward}`MvPolynomial.isNoetherianRing_symmetricSubalgebra`: in finitely many variables over a
  Noetherian ring, the symmetric polynomials form a Noetherian ring, being a polynomial ring in
  $`e_1, \ldots, e_n`.
-/

public section

open Finset

namespace MvPolynomial

/-- *Fundamental theorem of symmetric polynomials*, root form: if
$`n \le \operatorname{card} \sigma`, a polynomial in {lean}`n` variables is determined by its value
at the elementary symmetric functions $`e_1, \ldots, e_n` of the multiset of variables of {lean}`σ`.
-/
theorem aeval_multiset_esymm_X_injective (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    {n : ℕ} (hn : n ≤ Fintype.card σ) :
    Function.Injective
      (aeval (R := R) fun j : Fin n => (univ.val.map (X (R := R) (σ := σ))).esymm (j + 1)) := by
  intro p q h
  refine esymmAlgHom_injective R hn (Subtype.ext ?_)
  simpa [esymmAlgHom_apply, esymm_eq_multiset_esymm] using h

/-- A polynomial in the variables $`X 1, \ldots, X n` over an infinite domain vanishes as soon as it
vanishes after substituting, for every $`p : \operatorname{Fin}(n) \to K`, the elementary symmetric
functions of the $`p(i)` for the variables. -/
theorem eq_zero_of_aeval_esymm_eq_zero {K : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {n : ℕ} {P : MvPolynomial ℕ K} (hP : P ∈ supported K (Set.Icc 1 n))
    (h : ∀ p : Fin n → K, aeval (fun k ↦ (univ.val.map p).esymm k) P = 0) : P = 0 := by
  obtain ⟨P', rfl⟩ := exists_rename_eq_of_vars_subset_range P (fun i : Fin n ↦ (i : ℕ) + 1)
    (fun i j hij ↦ Fin.ext (by simpa using hij)) fun k hk ↦ by
      obtain ⟨hk₁, hk₂⟩ := mem_supported.mp hP hk
      exact ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
  -- Substituting the elementary symmetric polynomials gives the zero polynomial.
  have hzero : (esymmAlgHom (Fin n) K n P' : MvPolynomial (Fin n) K) = 0 := by
    rw [esymmAlgHom_apply]
    refine MvPolynomial.funext fun p ↦ ?_
    rw [map_zero, ← h p, aeval_rename, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
    simp [Function.comp_def, aeval_esymm_eq_multiset_esymm]
  rw [(map_eq_zero_iff _ (esymmAlgHom_fin_injective K le_rfl)).mp
    (ZeroMemClass.coe_eq_zero.mp hzero), map_zero]

/-- *The elementary symmetric polynomials are algebraically independent*: if
$`n \le \operatorname{card} \sigma`, the elementary symmetric polynomials $`e_1, \ldots, e_n` of the
variables of {lean}`σ` are algebraically independent over the coefficient ring. -/
theorem algebraicIndependent_esymm (R : Type*) [CommRing R] {σ : Type*} [Fintype σ] {n : ℕ}
    (hn : n ≤ Fintype.card σ) :
    AlgebraicIndependent R fun i : Fin n => esymm σ R ((i : ℕ) + 1) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have h : (aeval fun i : Fin n => esymm σ R ((i : ℕ) + 1) :
      MvPolynomial (Fin n) R → MvPolynomial σ R) = Subtype.val ∘ esymmAlgHom σ R n :=
    _root_.funext fun p => (esymmAlgHom_apply p).symm
  rw [h]
  exact Subtype.val_injective.comp (esymmAlgHom_injective R hn)

/-- Expressing a symmetric polynomial in the elementary symmetric polynomials commutes with
changing coefficients along a ring homomorphism {lean}`f : R →+* S`. -/
theorem map_esymmAlgEquiv_symm {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S] {n : ℕ}
    (hn : Fintype.card σ = n) (f : R →+* S) (p : symmetricSubalgebra σ R) :
    map f ((esymmAlgEquiv σ R hn).symm p) =
      (esymmAlgEquiv σ S hn).symm ⟨map f p, p.property.map f⟩ := by
  apply (esymmAlgEquiv σ S hn).injective
  apply Subtype.ext
  rw [(esymmAlgEquiv σ S hn).apply_symm_apply]
  have hR : aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
      ((esymmAlgEquiv σ R hn).symm p) = p := by
    rw [← esymmAlgHom_apply, ← esymmAlgEquiv_apply σ R hn, AlgEquiv.apply_symm_apply]
  calc
    (esymmAlgEquiv σ S hn (map f ((esymmAlgEquiv σ R hn).symm p)) : MvPolynomial σ S)
      = eval₂ C (fun i : Fin n ↦ map f (esymm σ R ((i : ℕ) + 1)))
          (map f ((esymmAlgEquiv σ R hn).symm p)) := by
        simp [esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_def, map_esymm]
    _ = map f (aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
          ((esymmAlgEquiv σ R hn).symm p)) := by
        rw [eval₂_map, aeval_def, hom_eval₂]
        exact congrFun (congrArg₂ eval₂ (RingHom.ext fun _ ↦ by simp) rfl) _
    _ = map f p := congrArg (map f) hR

/-- If $`p \in \operatorname{symmetricSubalgebra}(\sigma, R)` is homogeneous of degree {lean}`m`,
then its unique expression in the elementary symmetric polynomials $`e_1, \ldots, e_n`
({lean}`n = Fintype.card σ`) is weighted homogeneous of weight {lean}`m` for the weights
$`i \mapsto i + 1`. -/
theorem isWeightedHomogeneous_esymmAlgEquiv_symm {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (hn : Fintype.card σ = n) {p : symmetricSubalgebra σ R} {m : ℕ}
    (hp : (p : MvPolynomial σ R).IsHomogeneous m) :
    ((esymmAlgEquiv σ R hn).symm p).IsWeightedHomogeneous (fun i : Fin n ↦ (i : ℕ) + 1) m := by
  refine isWeightedHomogeneous_of_isHomogeneous_aeval
    (fun i : Fin n ↦ isHomogeneous_esymm (σ := σ) (R := R) ((i : ℕ) + 1))
    (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_esymm R hn.ge)) ?_
  have happly : aeval (fun i : Fin n ↦ esymm σ R ((i : ℕ) + 1))
      ((esymmAlgEquiv σ R hn).symm p) = (p : MvPolynomial σ R) := by
    rw [← esymmAlgHom_apply, ← esymmAlgEquiv_apply σ R hn, AlgEquiv.apply_symm_apply]
  rwa [happly]

/-- Under the fundamental theorem of symmetric polynomials, the last variable of
$`R[X_0, \ldots, X_n]` corresponds to the top elementary symmetric polynomial, so the powers of the
one are mapped onto the powers of the other. -/
theorem map_esymmAlgEquiv_powers_X_last {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (hn : Fintype.card σ = n + 1) :
    (Submonoid.powers (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)).map
        (esymmAlgEquiv σ R hn) =
      Submonoid.powers (TauCeti.symmetricEsymm σ R (Fintype.card σ)) := by
  rw [Submonoid.map_powers]
  congr 1
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_X, TauCeti.coe_symmetricEsymm, Fin.val_last,
    hn]

/-- Symmetric polynomials in finitely many variables over a Noetherian ring form a Noetherian
ring: by the fundamental theorem they are a polynomial ring in the elementary symmetric
polynomials. -/
instance isNoetherianRing_symmetricSubalgebra {σ R : Type*} [Finite σ] [CommRing R]
    [IsNoetherianRing R] : IsNoetherianRing (symmetricSubalgebra σ R) :=
  have := Fintype.ofFinite σ
  isNoetherianRing_of_ringEquiv _ (esymmAlgEquiv σ R rfl).toRingEquiv

end MvPolynomial
