/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of the unitary-invariant Hermitian form on dual Weyl modules

Over $`\mathbb{C}`, every Hermitian matrix (equivalently, every Hermitian sesquilinear form) on
$`(\forall \tau, \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))) \to \mathbb{C}` that is invariant
under $`\prod_{\tau} U(N_{\tau})` acting via
$`\operatorname{kroneckerPi}(\tau \mapsto \operatorname{schurMatrix}(\mu(\tau), u(\tau)))` is a real
scalar multiple of the multi-place Weyl Gram matrix
$`\operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)`. This combines positive definiteness of the
Gram matrix ({name}`TauCeti.DualWeylModule.posDef_prodGramMatrix`) with multi-place Schur's lemma
({name}`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix`).

## Main results

* {forward (full := TauCeti.DualWeylModule.exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq)}`exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq`
  (in the namespace TauCeti.DualWeylModule): every $`\prod_{\tau} U(N_{\tau})`-invariant Hermitian
  matrix is a real multiple of the multi-place Gram matrix.
* {forward}`TauCeti.DualWeylModule.exists_eq_real_smul_prodGramMatrix_of_star_dotProduct_mulVec`:
  the same uniqueness stated in sesquilinear-form terms.
* {forward (full := TauCeti.DualWeylModule.exists_eq_real_smul_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq)}`exists_eq_real_smul_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq`
  (in the namespace TauCeti.DualWeylModule): single-place uniqueness of a $`U(N)`-invariant
  Hermitian matrix.

## References

* R. Goodman and N. R. Wallach, _Symmetry, representations, and invariants_, Grad. Texts in Math.
  *255*, Springer (2009), ch. 5.
* J. C. Jantzen, _Representations of algebraic groups_, 2nd ed., Math. Surveys Monogr. *107*,
  Amer. Math. Soc. (2003), II.8.17.

## Provenance

Original formalization built on
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic`,
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint`, and
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- *Uniqueness of the unitary-invariant Hermitian form (matrix form):* over $`\mathbb{C}`, every
Hermitian matrix {lean}`A` on {lean}`∀ τ, BoundedSSYT (N τ) (μ τ)` invariant under
$`\prod_{\tau} U(N_{\tau})` acting by {name}`schurMatrix` is a real scalar multiple of
{lean}`prodGramMatrix ℂ N μ`. -/
theorem exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)))ᴴ * A *
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) = A) :
    ∃ r : ℝ, A = (r : ℂ) • prodGramMatrix ℂ N μ := by
  classical
  set G : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ :=
    prodGramMatrix ℂ N μ with hG
  have hG_pos : G.PosDef := posDef_prodGramMatrix_complex μ
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit
  have hcomm : ∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
      (G⁻¹ * A) * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) =
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *
          (G⁻¹ * A) := fun u ↦ by
    have hG_inv :
        (kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)))ᴴ *
          G * kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) =
        G := by
      rw [hG, prodGramMatrix_def, conjTranspose_kroneckerPi_mul_mul]
      exact congrArg kroneckerPi (funext fun τ ↦
        conjTranspose_schurMatrix_mul_gramMatrix_mul_of_mem_unitaryGroup ((u⁻¹) τ).prop)
    have hSu_mul :
        kroneckerPi (fun τ ↦ schurMatrix (μ τ) ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *
          kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) = 1 := by
      have hmul := (prodSchurMatrix_mul μ
        (fun τ ↦ ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ))
        (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ))).symm
      have hone : (fun τ ↦ ((u⁻¹) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) *
          (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) = fun _ ↦ 1 := by
        funext τ; simp [Pi.inv_apply]
      rw [hone, prodSchurMatrix_one] at hmul
      simpa only [prodSchurMatrix_def] using hmul
    exact Matrix.commute_inv_mul_of_mul_mul_eq hG_unit hSu_mul hG_inv (hinv u⁻¹)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_kroneckerPi_schurMatrix hcomm
  refine hA.exists_eq_real_smul_of_eq_smul (c := c) hG_pos.isHermitian ?_
  calc A = G * (G⁻¹ * A) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_unit,
          Matrix.one_mul]
    _ = c • G := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

/-- *Uniqueness of the unitary-invariant Hermitian form (sesquilinear-form version):* over
$`\mathbb{C}`, if {lean}`A` is Hermitian and
$`\operatorname{star}(S(u) \mathbin{*_v} \xi) \mathbin{\cdot_v} (A \mathbin{*_v} (S(u) \mathbin{*_v} \eta)) = \operatorname{star}(\xi) \mathbin{\cdot_v} (A \mathbin{*_v} \eta)`
for all $`u \in \prod_{\tau} U(N_{\tau})` and all vectors $`\xi, \eta`, then {lean}`A` is a real
scalar multiple of {lean}`prodGramMatrix ℂ N μ`. -/
theorem exists_eq_real_smul_prodGramMatrix_of_star_dotProduct_mulVec
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ (u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      (ξ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ),
      star (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) *ᵥ ξ) ⬝ᵥ
          (A *ᵥ (kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix _ _ ℂ)) *ᵥ η)) =
        star ξ ⬝ᵥ (A *ᵥ η)) :
    ∃ r : ℝ, A = (r : ℂ) • prodGramMatrix ℂ N μ := by
  classical
  refine exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq hA
    fun u ↦ ?_
  have h := hinv u
  simp only [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec] at h
  ext i j
  simpa [Matrix.mulVec_single_one, Pi.star_single] using h (Pi.single i 1) (Pi.single j 1)

/-- *Single-place uniqueness of the unitary-invariant Hermitian form:* over $`\mathbb{C}`, every
Hermitian matrix {lean}`A` on {lean}`BoundedSSYT N μ` invariant under $`U(N)` acting by
$`\operatorname{schurMatrix}(\mu)` is a real scalar multiple of {lean}`gramMatrix ℂ N μ`. -/
theorem exists_eq_real_smul_gramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
    {N : ℕ} {μ : YoungDiagram} {A : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℂ}
    (hA : A.IsHermitian)
    (hinv : ∀ u : unitaryGroup (Fin N) ℂ,
      (schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ))ᴴ * A *
        schurMatrix μ (u : Matrix (Fin N) (Fin N) ℂ) = A) :
    ∃ r : ℝ, A = (r : ℂ) • gramMatrix ℂ N μ := by
  let e : (PUnit.{1} → BoundedSSYT N μ) ≃ BoundedSSYT N μ :=
    Equiv.piUnique (fun _ : PUnit.{1} ↦ BoundedSSYT N μ)
  have hA' : (A.submatrix e e).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hA.eq]
  obtain ⟨r, hr⟩ :=
    exists_eq_real_smul_prodGramMatrix_of_isHermitian_of_conjTranspose_mul_mul_eq
      (Φ := PUnit.{1}) (N := fun _ ↦ N) (μ := fun _ ↦ μ) hA' fun u ↦ by
        rw [kroneckerPi_schurMatrix_unique, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_mul_equiv _ _ e e e,
          hinv (u PUnit.unit)]
  rw [prodGramMatrix_unique] at hr
  refine ⟨r, ?_⟩
  ext i j
  simpa [e] using congrFun (congrFun hr (e.symm i)) (e.symm j)

end TauCeti.DualWeylModule
