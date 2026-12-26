/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Continuous.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur orthogonality for multi-place dual Weyl modules

This file establishes the Schur orthogonality relations on $`\prod_{\tau} U(N_{\tau})` (equipped
with its normalized Haar probability measure {name}`TauCeti.haarProb`) for the multi-place
Schur-matrix representation {name}`TauCeti.DualWeylModule.kroneckerPiSchurRep` and its entrywise
complex conjugate {name}`TauCeti.DualWeylModule.kroneckerPiConjSchurRep`
($`u \mapsto \rho_{\mu, e}(\bar{u})`).

By {name}`TauCeti.DualWeylModule.isIrreducible_kroneckerPiSchurRep`,
{name}`TauCeti.DualWeylModule.isIrreducible_kroneckerPiConjSchurRep`, and the continuity of
{name (full := TauCeti.DualWeylModule.schurMatrix)}`schurMatrix`, both actions define strongly
continuous irreducible representations of the compact group $`\prod_{\tau} U(N_{\tau})` whenever
$`\operatorname{colLen}(\mu(\tau), 0) \le N(\tau)` for all $`\tau`, and the coordinate space is
subsingleton otherwise. Applying dual Schur orthogonality
({name}`ContRepresentation.integral_mul_eq_finrank_inv_mul`) therefore yields the orthogonality
relations unconditionally for arbitrary linear forms and, in particular, for the invariant Hermitian
Gram pairing
$`\langle a, v \rangle_G = \operatorname{star}(a) \cdot \left(\operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)\, v\right)`.

## Main results

* {forward}`TauCeti.DualWeylModule.continuous_kroneckerPiSchurRep` and
  {forward}`TauCeti.DualWeylModule.continuous_kroneckerPiConjSchurRep`: strong continuity of the
  multi-place unitary actions.
* {forward}`TauCeti.DualWeylModule.integral_kroneckerPiSchurRep_mul` and
  {forward}`TauCeti.DualWeylModule.integral_kroneckerPiConjSchurRep_mul`: dual Schur orthogonality
  for arbitrary complex linear forms on
  $`(\forall \tau, \operatorname{BoundedSSYT}(N(\tau), \mu(\tau))) \to \mathbb{C}`.
* {forward}`TauCeti.DualWeylModule.integral_kroneckerPiSchurRep_mul_gram` and
  {forward}`TauCeti.DualWeylModule.integral_kroneckerPiConjSchurRep_mul_gram`: Schur orthogonality
  for an arbitrary linear form against the multi-place Gram form
  $`\operatorname{prodGramMatrix}(\mathbb{C}, N, \mu)`.

## References

* R. Goodman and N. R. Wallach, _Symmetry, representations, and invariants_, Grad. Texts in Math.
  *255*, Springer (2009), ch. 5.
* R. Howe, _Perspectives on invariant theory_, Israel Math. Conf. Proc. *8* (1995), 1–182.

## Provenance

These statements follow the source's Schur orthogonality theorem
([src/Lib/GLn/SchurModule/SchurOrthogonality.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/GLn/SchurModule/SchurOrthogonality.lean))
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision [72fead1][grhlean-72fead1], proved here by applying
{name}`ContRepresentation.integral_mul_eq_finrank_inv_mul` to
{name (full := TauCeti.DualWeylModule.kroneckerPiSchurRep)}`kroneckerPiSchurRep` and
{name (full := TauCeti.DualWeylModule.kroneckerPiConjSchurRep)}`kroneckerPiConjSchurRep`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix MeasureTheory Representation

namespace TauCeti.DualWeylModule

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- *Strong continuity of {name}`kroneckerPiSchurRep`.* For any fixed vector {lean}`v`, the orbit
map {lean}`fun u ↦ kroneckerPiSchurRep N μ e u v` on $`\prod_{\tau} U(N_{\tau})` is continuous. -/
theorem continuous_kroneckerPiSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPiSchurRep N μ e u v := by
  refine continuous_pi fun p ↦ ?_
  simp only [kroneckerPiSchurRep_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerPi_apply]
  have hentry (q : ∀ τ, BoundedSSYT (N τ) (μ τ)) (τ : Φ) :
      Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
        (schurRep (μ τ) (e τ) (Unitary.toUnits (u τ)) : Matrix _ _ ℂ) (p τ) (q τ) :=
    (continuous_coe_schurRep_comp (μ := μ τ) (e τ)
      (g := fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦ Unitary.toUnits (u τ))
      (by simp only [Unitary.val_toUnits_apply]; fun_prop)).matrix_elem (p τ) (q τ)
  fun_prop

/-- *Strong continuity of {name}`kroneckerPiConjSchurRep`.* For any fixed vector {lean}`v`, the
orbit map {lean}`fun u ↦ kroneckerPiConjSchurRep N μ e u v` on $`\prod_{\tau} U(N_{\tau})` is
continuous. -/
theorem continuous_kroneckerPiConjSchurRep (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (e : Φ → ℤ)
    (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    Continuous fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPiConjSchurRep N μ e u v := by
  simp_rw [kroneckerPiConjSchurRep_apply_eq, Matrix.UnitaryGroup.conj_apply]
  exact (continuous_kroneckerPiSchurRep N μ e v).comp
    (continuous_pi fun τ ↦
      (Matrix.UnitaryGroup.continuous_map_star (n := Fin (N τ)) (α := ℂ)).comp
        (continuous_apply τ))

section Orthogonality

variable {N : Φ → ℕ} {μ : Φ → YoungDiagram}
  [MeasurableSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)]
  [BorelSpace (∀ τ, unitaryGroup (Fin (N τ)) ℂ)]

private theorem integral_mul_eq_card_inv_mul
    (ρ : Representation ℂ (∀ τ, unitaryGroup (Fin (N τ)) ℂ)
      ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ))
    (hcont : ∀ v, Continuous fun u ↦ ρ u v)
    (hirr : (∀ τ, (μ τ).colLen 0 ≤ N τ) → ρ.IsIrreducible)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (ρ u c) * φ (ρ u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b := by
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ
  · have h := ContRepresentation.integral_mul_eq_finrank_inv_mul ρ.toContRepresentation
      (fun v ↦ by simpa only [Representation.toContRepresentation_apply] using hcont v)
      (by rw [Representation.toContRepresentation_toRepresentation]; exact hirr hμ)
      ℓ φ b c
    simpa only [Representation.toContRepresentation_apply,
      Module.finrank_fintype_fun_eq_card] using h
  · have := BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    simp

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- *Dual Schur orthogonality for {name}`kroneckerPiSchurRep`.* For any complex linear forms
$`\mathcal{l}, \varphi` and vectors $`b, c`, integrating
$`\ell(\rho(u) c) \cdot \varphi(\rho(u^{-1}) b)` against normalized Haar measure on
$`\prod_{\tau} U(N_{\tau})` gives
$`\left(\prod_{\tau} |\operatorname{BoundedSSYT}(N(\tau), \mu(\tau))|\right)^{-1} \cdot \varphi(c) \cdot \ell(b)`.
-/
theorem integral_kroneckerPiSchurRep_mul (e : Φ → ℤ)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiSchurRep N μ e u c) * φ (kroneckerPiSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b :=
  integral_mul_eq_card_inv_mul (kroneckerPiSchurRep N μ e)
    (continuous_kroneckerPiSchurRep N μ e) (fun hμ ↦ isIrreducible_kroneckerPiSchurRep hμ e)
    ℓ φ b c

/-- *Gram-form Schur orthogonality for {name}`kroneckerPiSchurRep`.* Specializing the second linear
form in {name}`integral_kroneckerPiSchurRep_mul` to the Hermitian Gram pairing
{lean}`fun v ↦ star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v`. -/
theorem integral_kroneckerPiSchurRep_mul_gram (e : Φ → ℤ)
    (ℓ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (a b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiSchurRep N μ e u c) *
          (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ kroneckerPiSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ *
        (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ c) * ℓ b :=
  by simpa only [Matrix.toLinearMap₂'_apply'] using
    integral_kroneckerPiSchurRep_mul e ℓ
      (Matrix.toLinearMap₂' ℂ (prodGramMatrix ℂ N μ) (star a)) b c

/-- *Dual Schur orthogonality for {name}`kroneckerPiConjSchurRep`.* For any complex linear forms
$`\mathcal{l}, \varphi` and vectors $`b, c`, integrating
$`\ell(\rho_{\mu, e}(\bar{u}) c) \cdot \varphi(\rho_{\mu, e}(\bar{u}^{-1}) b)` against normalized
Haar measure on $`\prod_{\tau} U(N_{\tau})` gives
$`\left(\prod_{\tau} |\operatorname{BoundedSSYT}(N(\tau), \mu(\tau))|\right)^{-1} \cdot \varphi(c) \cdot \ell(b)`.
-/
theorem integral_kroneckerPiConjSchurRep_mul (e : Φ → ℤ)
    (ℓ φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiConjSchurRep N μ e u c) * φ (kroneckerPiConjSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ * φ c * ℓ b :=
  integral_mul_eq_card_inv_mul (kroneckerPiConjSchurRep N μ e)
    (continuous_kroneckerPiConjSchurRep N μ e)
    (fun hμ ↦ isIrreducible_kroneckerPiConjSchurRep hμ e) ℓ φ b c

/-- *Gram-form Schur orthogonality for the conjugated action $`u \mapsto \rho_{\mu, e}(\bar{u})`.*
For any complex linear form {lean}`ℓ` and vectors $`a, b, c`, integrating
$`\ell(\rho_{\mu, e}(\bar{u}) c) \cdot \langle a, \rho_{\mu, e}(\bar{u}^{-1}) b \rangle_G` against
normalized Haar measure on $`\prod_{\tau} U(N_{\tau})` gives
$`\left(\prod_{\tau} |\operatorname{BoundedSSYT}(N(\tau), \mu(\tau))|\right)^{-1} \cdot \langle a, c \rangle_G \cdot \ell(b)`.
-/
theorem integral_kroneckerPiConjSchurRep_mul_gram (e : Φ → ℤ)
    (ℓ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ] ℂ)
    (a b c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    ∫ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
        ℓ (kroneckerPiConjSchurRep N μ e u c) *
          (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ kroneckerPiConjSchurRep N μ e u⁻¹ b)
        ∂haarProb (∀ τ, unitaryGroup (Fin (N τ)) ℂ) =
      (Fintype.card (∀ τ, BoundedSSYT (N τ) (μ τ)) : ℂ)⁻¹ *
        (star a ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ c) * ℓ b :=
  by simpa only [Matrix.toLinearMap₂'_apply'] using
    integral_kroneckerPiConjSchurRep_mul e ℓ
      (Matrix.toLinearMap₂' ℂ (prodGramMatrix ℂ N μ) (star a)) b c

end Orthogonality

end MultiPlace

end TauCeti.DualWeylModule
