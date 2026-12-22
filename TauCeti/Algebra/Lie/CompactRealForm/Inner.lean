/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CompactRealForm.Commute
public import TauCeti.Algebra.Lie.EigenbasisScale.Inner
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating a compact conjugation to commute with a conjugation by an inner automorphism

Let $`\sigma` be a conjugation and $`\tau` a compact conjugation of a complex Lie algebra $`L` with
nondegenerate Killing form. The automorphism $`P^{1/4}`, $`P = (\sigma\tau)^2`, that conjugates
$`\tau` to a conjugation commuting with $`\sigma`
({name}`TauCeti.IsLieConjugation.conjSemilinear_sqrtAbsLieEquiv_commute`) is the inner automorphism
$`\exp(\operatorname{ad}(X))` for some $`X \in L`: in an eigenbasis of $`\sigma\tau`, its matrix is
the matrix exponential of the matrix of $`\operatorname{ad}(X)`
({name}`Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`).

## Main results

* {forward}`TauCeti.IsCompactConjugation.exists_exp_ad_commute`: a compact conjugation can be
  conjugated by an inner automorphism $`\exp(\operatorname{ad}(X))` to commute with a given
  conjugation.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

namespace TauCeti

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {σ τ : L →ₛₗ[starRingEnd ℂ] L}

/-- *A compact conjugation can be conjugated by an inner automorphism to commute with a given
conjugation.* For a Lie algebra with nondegenerate Killing form, there are a Lie automorphism
$`\varphi` and $`X \in L` such that $`\varphi \tau \varphi^{-1}` commutes with {lean}`σ` and, in
some basis $`b` of {lean}`L`, the matrix of $`\varphi` is the matrix exponential of the matrix of
$`\operatorname{ad}(X)`. -/
theorem IsCompactConjugation.exists_exp_ad_commute [LieAlgebra.IsKilling ℂ L]
    (hτ : IsCompactConjugation τ) (hσ : IsLieConjugation σ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ L) (X : L) (φ : L ≃ₗ⁅ℂ⁆ L),
      LinearMap.toMatrix b b (φ : L →ₗ[ℂ] L) =
          NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X)) ∧
        ∀ x, σ (φ.conjSemilinear τ x) = φ.conjSemilinear τ (σ x) := by
  obtain ⟨n, b, ν, hν, hb⟩ := hτ.exists_eigenbasis_comp hσ
  have hb' (i : Fin n) : (σ ∘ₛₗ τ : L →ₗ[ℂ] L) (b i) = (ν i : ℂ) • b i := by
    rw [LinearMap.comp_apply]
    exact hb i
  obtain ⟨X, -, hX⟩ :=
    b.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad ν hb' (hσ.comp_map_lie hτ.toIsLieConjugation) hν
  exact ⟨n, b, X, _, hX,
    hτ.toIsLieConjugation.conjSemilinear_sqrtAbsLieEquiv_commute hσ b ν hb' hν⟩

end TauCeti
