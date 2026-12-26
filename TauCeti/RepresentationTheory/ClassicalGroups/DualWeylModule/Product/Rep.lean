/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place Schur matrices and product-group representations

Let $`\Phi` be a finite index type (of places), $`N, N' : \Phi \to \mathbb{N}`, and
$`\mu : \Phi \to \operatorname{YoungDiagram}`. Taking the Kronecker product
{name}`Matrix.kroneckerPi` of the one-place Schur matrices
$`\operatorname{schurMatrix}(\mu(\tau), z(\tau))` yields the multi-place Schur matrix
$`\operatorname{prodSchurMatrix}(\mu, z)` and, for $`N' = N` and determinant exponents
$`e : \Phi \to \mathbb{Z}`, the product-group representation $`\operatorname{prodSchurRep}(\mu, e)`
from $`\prod_{\tau} \operatorname{GL}(\operatorname{Fin}(N(\tau)), R)` to
$`\operatorname{GL}\left(\prod_{\tau} \operatorname{BoundedSSYT}(N(\tau), \mu(\tau)), R\right)`.

This supplies the actual product-group representation object whose character is
{name}`TauCeti.DualWeylModule.prodSchurChar` (in
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product`),
establishing base change, multiplicativity, homogeneity, the diagonal action, and the untwisted
diagonal alternant identity for
{forward (full := TauCeti.DualWeylModule.prodSchurMatrix)}`prodSchurMatrix`, and identifying
$`\operatorname{trace}(\operatorname{prodSchurRep}(\mu, e, g))` with
{name (full := TauCeti.DualWeylModule.prodSchurChar)}`prodSchurChar` (combining directly with
{name (full := TauCeti.DualWeylModule.prodSchurChar_mul_prod_det_of_isRoot_charpoly)}`prodSchurChar_mul_prod_det_of_isRoot_charpoly`).

## Main definitions

* {forward}`TauCeti.DualWeylModule.prodSchurMatrix`: the multi-place Schur matrix
  $`\operatorname{kroneckerPi}(\tau \mapsto \operatorname{schurMatrix}(\mu(\tau), z(\tau)))`.
* {forward}`TauCeti.DualWeylModule.prodSchurRep`: the product-group representation
  $`g \mapsto \left(\prod_{\tau} \det(g(\tau))^{e(\tau)}\right) \cdot \operatorname{prodSchurMatrix}(\mu, g)`
  as a group homomorphism from $`\prod_{\tau} \operatorname{GL}(\operatorname{Fin}(N(\tau)), R)` to
  $`\operatorname{GL}\left(\prod_{\tau} \operatorname{BoundedSSYT}(N(\tau), \mu(\tau)), R\right)`.

## Main results

* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_def` and
  {forward}`TauCeti.DualWeylModule.prodSchurMatrix_apply`: Kronecker-product definition and entry
  formula as the product over $`\tau` of the one-place Schur matrix entries.
* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_map`: base change along any ring homomorphism
  $`\varphi`.
* {forward}`TauCeti.DualWeylModule.map_prodSchurMatrix_mvPolynomialX`:
  $`\operatorname{prodSchurMatrix}(\mu, z)` is obtained by evaluating the universal
  integer-polynomial multi-place Schur matrix at $`z`.
* {forward}`TauCeti.DualWeylModule.continuous_prodSchurMatrix`: continuity of
  $`\operatorname{prodSchurMatrix}(\mu)` over any topological commutative ring.
* {forward}`TauCeti.DualWeylModule.conjTranspose_prodSchurMatrix`: conjugate transpose identity for
  $`\operatorname{prodSchurMatrix}(\mu, z)` over any commutative star ring.
* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_one`,
  {forward}`TauCeti.DualWeylModule.prodSchurMatrix_mul`,
  {forward}`TauCeti.DualWeylModule.submatrix_prodSchurMatrix_mul_eq_det_pow_smul`,
  {forward}`TauCeti.DualWeylModule.prodSchurMatrix_smul`: identity, rectangular multiplicativity,
  right-multiplication with full-column determinant factors, and factorwise homogeneity
  $`\prod_{\tau} t(\tau)^{\operatorname{card}(\mu(\tau))}`.
* {forward}`TauCeti.DualWeylModule.prodSchurMatrix_diagonal`,
  {forward}`TauCeti.DualWeylModule.prodSchurMatrix_mulVec_evalVector_one_of_blockTriangular`,
  {forward}`TauCeti.DualWeylModule.trace_prodSchurMatrix`,
  {forward}`TauCeti.DualWeylModule.trace_prodSchurMatrix_diagonal_mul_prod_det`: diagonal action by
  products of tableau content monomials, upper-triangular highest-weight action, trace
  factorization, and the untwisted Weyl character alternant identity for arbitrary (possibly
  singular) diagonal families.
* {forward}`TauCeti.DualWeylModule.coe_prodSchurRep_eq_kroneckerPi`,
  {forward}`TauCeti.DualWeylModule.coe_prodSchurRep_apply`, and
  {forward}`TauCeti.DualWeylModule.coe_prodSchurRep_mulSingle`: matrix formulas for
  {forward (full := TauCeti.DualWeylModule.prodSchurRep)}`prodSchurRep`.
* {forward}`TauCeti.DualWeylModule.prodSchurRep_map`: base change of
  {forward (full := TauCeti.DualWeylModule.prodSchurRep)}`prodSchurRep`.
* {forward}`TauCeti.DualWeylModule.trace_prodSchurRep_eq_prodSchurChar`: the trace of
  $`\operatorname{prodSchurRep}(\mu, e, g)` equals $`\operatorname{prodSchurChar}(N, \mu, e, g)`.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, _Young diagrams and determinantal varieties_,
  Invent. Math. *56* (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, _Schur functors and Schur complexes_, Adv. Math.
  *44* (1982), 207–278.

Adapted from
[src/Lib/GLn/SchurModule/SchurMatrix.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/SchurMatrix.lean)
(the source's entry-product formula, its base-change lemma, its continuity lemma, its identity
lemma, its left multiplicativity lemma, its right multiplicativity lemma, its homogeneity lemma, its
diagonal-action lemma, its Weyl representation, its Weyl character identity) in [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial

namespace TauCeti

namespace DualWeylModule

section CommRing

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' N'' : Φ → ℕ}

/-- The multi-place Schur matrix of a family of rectangular matrices
{lean}`z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R`, defined as the Kronecker product of the
one-place Schur matrices $`\operatorname{schurMatrix}(\mu(\tau), z(\tau))`. -/
noncomputable def prodSchurMatrix (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ)

/-- {lean}`prodSchurMatrix μ z` is the Kronecker product of the one-place Schur matrices
$`\operatorname{schurMatrix}(\mu(\tau), z(\tau))`. -/
theorem prodSchurMatrix_def (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ z = kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ) :=
  (rfl)

/-- Each entry of {lean}`prodSchurMatrix μ z` is the product over $`\tau` of the corresponding
entries of the one-place Schur matrices $`\operatorname{schurMatrix}(\mu(\tau), z(\tau))`. -/
@[simp]
theorem prodSchurMatrix_apply (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (T : ∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurMatrix μ z T U = ∏ τ : Φ, schurMatrix (μ τ) (z τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of {name}`prodSchurMatrix` along any ring homomorphism {lean}`φ : R →+* S`. -/
theorem prodSchurMatrix_map {S : Type*} [CommRing S] (μ : Φ → YoungDiagram) (φ : R →+* S)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z).map φ = prodSchurMatrix μ (fun τ ↦ (z τ).map φ) := by
  rw [prodSchurMatrix, map_kroneckerPi]
  simp only [prodSchurMatrix, schurMatrix_map]

/-- *Integer polynomiality of multi-place Schur matrices.* The entries of
{lean}`prodSchurMatrix μ z` are obtained by evaluating the universal integer-polynomial multi-place
Schur matrix at the entries of {lean}`z`. -/
theorem map_prodSchurMatrix_mvPolynomialX (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ fun τ ↦
        Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
          MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ)).map
        (aeval fun ⟨τ, b, a⟩ ↦ z τ b a) =
      prodSchurMatrix μ z := by
  have h := prodSchurMatrix_map μ
    (aeval (R := ℤ) fun ⟨τ, b, a⟩ ↦ z τ b a).toRingHom
    (fun τ ↦ Matrix.of fun b a ↦ (X (⟨τ, b, a⟩ : Σ τ : Φ, Fin (N' τ) × Fin (N τ)) :
      MvPolynomial (Σ τ : Φ, Fin (N' τ) × Fin (N τ)) ℤ))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h]
  congr 1
  ext τ b a
  simp

/-- *Continuity of multi-place Schur matrices.* Over any topological commutative ring,
$`\operatorname{prodSchurMatrix}(\mu)` depends continuously on the family of matrices $`z`. -/
theorem continuous_prodSchurMatrix [TopologicalSpace R] [IsTopologicalSemiring R]
    (μ : Φ → YoungDiagram) :
    Continuous (prodSchurMatrix (R := R) (N := N) (N' := N') μ) := by
  refine continuous_pi fun T ↦ continuous_pi fun U ↦ ?_
  simp only [prodSchurMatrix_apply]
  have h : ∀ τ : Φ, Continuous (fun z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R ↦
      schurMatrix (μ τ) (z τ) (T τ) (U τ)) := fun τ ↦
    ((continuous_apply (U τ)).comp ((continuous_apply (T τ)).comp
      (continuous_schurMatrix (R := R) (N := N τ) (N' := N' τ) (μ τ)))).comp (continuous_apply τ)
  fun_prop

/-- The conjugate transpose of a multi-place Schur matrix is the transpose of the multi-place Schur
matrix of the entrywise conjugate family, over any commutative star ring {lean}`R`. -/
theorem conjTranspose_prodSchurMatrix [StarRing R] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z)ᴴ = (prodSchurMatrix μ (fun τ ↦ (z τ).map star))ᵀ := by
  simp only [prodSchurMatrix_def, conjTranspose_kroneckerPi, transpose_kroneckerPi,
    conjTranspose_schurMatrix]

/-- The multi-place Schur matrix of the identity family is the identity matrix. -/
@[simp]
theorem prodSchurMatrix_one (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    prodSchurMatrix μ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  classical
  simp only [prodSchurMatrix, schurMatrix_one, kroneckerPi_one]

/-- Rectangular multiplicativity of {name}`prodSchurMatrix`:
{lean}`prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z`. -/
@[simp]
theorem prodSchurMatrix_mul [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_mul, kroneckerPi_mul]

/-- Right-multiplication of {name}`prodSchurMatrix` with full columns split off: if for each $`\tau`
the shape $`\nu \tau` is $`\mu \tau` with $`d \tau` full columns of height $`N \tau` prepended, then
reindexing the source tableaux by {name}`BoundedSSYT.fullColumnsEquiv` splits off the determinant
factor {lean}`∏ τ, (g τ).det ^ d τ`. -/
theorem submatrix_prodSchurMatrix_mul_eq_det_pow_smul [DecidableEq Φ] {d : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (g : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    (prodSchurMatrix ν (fun τ ↦ z τ * g τ)).submatrix id
        (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
      (∏ τ : Φ, (g τ).det ^ d τ) •
        ((prodSchurMatrix ν z).submatrix id
            (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm *
          prodSchurMatrix μ g) := by
  have hsub (w : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
      (prodSchurMatrix ν w).submatrix id
          (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
        kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm := by
    ext T U
    simp [prodSchurMatrix, kroneckerPi_apply]
  rw [hsub, hsub, prodSchurMatrix, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1
  ext τ T U
  exact congrFun (congrFun (submatrix_schurMatrix_mul_eq_det_pow_smul (hμ τ) (hν τ) (h τ)
    (z τ) (g τ)) T) U

/-- Factorwise homogeneity of {name}`prodSchurMatrix`: scaling the $`\tau`-th matrix by $`t \tau`
scales {name}`prodSchurMatrix` by {lean}`∏ τ, t τ ^ (μ τ).card`. -/
@[simp]
theorem prodSchurMatrix_smul (μ : Φ → YoungDiagram) (t : Φ → R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ (μ τ).card) • prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_smul, kroneckerPi_smul]

/-- Diagonal families act diagonally through {name}`prodSchurMatrix`, by the product over $`\tau` of
the weight monomials of the factor tableaux. -/
theorem prodSchurMatrix_diagonal (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (x : ∀ τ : Φ, Fin (N τ) → R) :
    prodSchurMatrix μ (fun τ ↦ diagonal (x τ)) =
      diagonal fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ : Φ, ∏ a : Fin (N τ), x τ a ^ BoundedSSYT.weight (T τ) a := by
  simp only [prodSchurMatrix, schurMatrix_diagonal, kroneckerPi_diagonal]

/-- Upper-triangular families act on the multi-place identity evaluation vector by the weight
{lean}`∏ τ, ∏ a, B τ a a ^ (μ τ).rowLen a`. -/
theorem prodSchurMatrix_mulVec_evalVector_one_of_blockTriangular [DecidableEq Φ]
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    {B : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R} (hB : ∀ τ, (B τ).BlockTriangular id) :
    prodSchurMatrix μ B *ᵥ
        (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) =
      (∏ τ, ∏ a : Fin (N τ), B τ a a ^ (μ τ).rowLen a) •
        fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ) := by
  rw [prodSchurMatrix, kroneckerPi_mulVec_prod]
  ext T
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    congrFun (schurMatrix_mulVec_evalVector_one_of_blockTriangular (μ τ) (hμ τ) (hB τ)) (T τ)

/-- The trace of {lean}`prodSchurMatrix μ z` is the product over $`\tau` of the factor traces
{tactic}`trace (schurMatrix (μ τ) (z τ))`. -/
theorem trace_prodSchurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    trace (prodSchurMatrix μ z) = ∏ τ : Φ, trace (schurMatrix (μ τ) (z τ)) := by
  rw [prodSchurMatrix, trace_kroneckerPi]

/-- *Untwisted Weyl character formula for {name}`prodSchurMatrix` on arbitrary diagonal families.*
If each $`\mu \tau` has at most $`N \tau` rows, then for any {lean}`x : ∀ τ, Fin (N τ) → R`
(including singular diagonal matrices), the trace of
{lean}`prodSchurMatrix μ (fun τ ↦ diagonal (x τ))` times the product of the Vandermonde alternants
equals the product of the shifted alternants. -/
theorem trace_prodSchurMatrix_diagonal_mul_prod_det [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (x : ∀ τ : Φ, Fin (N τ) → R) :
    trace (prodSchurMatrix μ (fun τ ↦ diagonal (x τ))) *
        ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦ x τ a ^ (N τ - 1 - (b : ℕ))) =
      ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦
        x τ a ^ ((μ τ).rowLen b + (N τ - 1 - b))) := by
  rw [trace_prodSchurMatrix, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ trace_schurMatrix_diagonal_mul_det (μ τ) (hμ τ) (x τ)

/-- The multi-place determinant-twisted Schur representation
$`g \mapsto \left(\prod_{\tau} \det(g(\tau))^{e(\tau)}\right) \cdot \operatorname{prodSchurMatrix}(\mu, g)`
as a group homomorphism from {lean}`∀ τ, GL (Fin (N τ)) R` to
{lean}`GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`. -/
noncomputable def prodSchurRep [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    (∀ τ : Φ, GL (Fin (N τ)) R) →* GL (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R)
      map_one' := by simp [kroneckerPi_one]
      map_mul' := fun g h ↦ by
        simp only [Pi.mul_apply, map_mul, Units.val_mul, kroneckerPi_mul] }

/-- Underlying matrix of {lean}`prodSchurRep μ e g` as a Kronecker product of one-place
{name}`schurRep` matrices. -/
theorem coe_prodSchurRep_eq_kroneckerPi [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R) := by
  simp only [prodSchurRep, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]

/-- {lean}`prodSchurRep μ e g` equals
$`\left(\prod_{\tau} \det(g(\tau))^{e(\tau)}\right) \cdot \operatorname{prodSchurMatrix}(\mu, g)`.
-/
@[simp]
theorem coe_prodSchurRep_apply [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      (∏ τ : Φ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R)) •
        prodSchurMatrix μ (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) := by
  simp only [coe_prodSchurRep_eq_kroneckerPi, coe_schurRep_apply, kroneckerPi_smul, prodSchurMatrix]

/-- {name}`prodSchurRep` commutes with base change along any ring homomorphism {lean}`φ : R →+* S`.
-/
theorem prodSchurRep_map {S : Type*} [CommRing S] [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (e : Φ → ℤ) [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (φ : R →+* S)
    (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    prodSchurRep μ e (fun τ ↦ GeneralLinearGroup.map φ (g τ)) =
      GeneralLinearGroup.map φ (prodSchurRep μ e g) := by
  apply Units.ext
  simp only [coe_prodSchurRep_eq_kroneckerPi, schurRep_map, GeneralLinearGroup.val_map_apply,
    map_kroneckerPi]

/-- Evaluating {name}`prodSchurRep` on a single-coordinate group element
{lean}`Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) R) τ₀ k` gives a Kronecker product equal to $`1` at
every place $`\tau \ne \tau_0` and {lean}`schurRep (μ τ₀) (e τ₀) k` at {lean}`τ₀`. -/
theorem coe_prodSchurRep_mulSingle [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (τ₀ : Φ) (k : GL (Fin (N τ₀)) R) :
    (prodSchurRep μ e (Pi.mulSingle (M := fun τ ↦ GL (Fin (N τ)) R) τ₀ k) :
        Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      kroneckerPi (Function.update
        (β := fun τ ↦ Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R)
        (fun _ ↦ 1) τ₀ (schurRep (μ τ₀) (e τ₀) k : Matrix _ _ R)) := by
  rw [coe_prodSchurRep_eq_kroneckerPi]
  congr 1
  funext τ
  rw [Pi.apply_mulSingle (fun τ (g : GL (Fin (N τ)) R) ↦ Units.val (schurRep (μ τ) (e τ) g))
    (fun _ ↦ by rw [map_one, Units.val_one])]
  by_cases hτ : τ = τ₀
  · subst hτ
    rw [Pi.mulSingle_eq_same, Function.update_self]
  · rw [Pi.mulSingle_eq_of_ne hτ, Function.update_of_ne hτ]

/-- The trace of the product-group representation {lean}`prodSchurRep μ e g` equals
{lean}`prodSchurChar N μ e g`. -/
theorem trace_prodSchurRep_eq_prodSchurChar [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    trace (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) = prodSchurChar N μ e g := by
  rw [coe_prodSchurRep_eq_kroneckerPi, trace_kroneckerPi, prodSchurChar_def]

end CommRing

end DualWeylModule

end TauCeti
