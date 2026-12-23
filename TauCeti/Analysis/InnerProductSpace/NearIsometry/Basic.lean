/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Near isometries in mean square

A linear map $`A : S \to T` out of a finite-dimensional inner product space is a *near isometry with
error $`\varepsilon`* if on every subspace $`U \subseteq S` its squared Hilbert–Schmidt norm
$`\|A\, pr_U\|^2` is at least $`\dim U - \varepsilon \dim S`. Here $`\|\cdot\|` is the Frobenius
(Hilbert–Schmidt) seminorm {name}`TauCeti.UnitarilyInvariantSeminorm.frobenius` and $`pr_U` is the
orthogonal projection onto $`U`. An isometry is a near isometry with error $`0`. The notion only
asks that $`A` loses little of the squared length of an orthonormal basis of each subspace, on
average over the basis.

## Main definitions and results

* {forward}`LinearMap.IsNearIsometry` applied to $`A` and $`ε`: $`A` is a near isometry with error
  $`\varepsilon`.
* {forward}`LinearMap.isNearIsometry_of_sq_frobenius_le`: if
  $`\|A^\dagger A - 1\|^2 \le \varepsilon^2 \dim S` with $`\varepsilon \ge 0`, then $`A` is a near
  isometry with error $`\varepsilon`.
* {forward}`LinearMap.IsNearIsometry.comp_of_isSymmetricProjection`: if $`\operatorname{pr}` is an
  orthogonal projection of the target with $`\|(1 - \operatorname{pr}) A\|^2 \le \delta \dim S`,
  then $`\operatorname{pr}(A)` is a near isometry with error $`\varepsilon + \delta`.

## References

These results are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright
2026 Anthropic PBC), file
[src/New/Spanning/SecondMoment/FewTranslates.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/New/Spanning/SecondMoment/FewTranslates.lean)
(the source's definition of a near isometry, its criterion for near isometries from a
Hilbert–Schmidt norm bound, its lemma on composing a near isometry with a projection, its auxiliary
Hilbert–Schmidt bound for the complementary projection), where they are stated over $`\mathbb{C}`
with a Hilbert–Schmidt norm of its own; here they are stated over any {name}`RCLike` field with Tau
Ceti's Frobenius seminorm. The underlying idea, rank bounds from second moments of frames, goes back
to L. R. Welch, _Lower bounds on the maximum cross correlation of signals_, IEEE Trans. Inform.
Theory 20 (1974), 397–399.
-/

public section

open Module LinearMap TauCeti TauCeti.UnitarilyInvariantSeminorm

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 S T : Type*} [RCLike 𝕜]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]

/-- {lean}`A` is a _near isometry with error {lean}`ε`_: on every subspace $`U` of the source, the
squared Frobenius (Hilbert–Schmidt) seminorm $`\|A\, pr_U\|^2` is at least
$`\dim U - \varepsilon \dim S`.
-/
def IsNearIsometry (A : S →ₗ[𝕜] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule 𝕜 S, (finrank 𝕜 U : ℝ) - ε * finrank 𝕜 S ≤
    UnitarilyInvariantSeminorm.frobenius 𝕜 S T (A ∘ₗ (U.starProjection : S →ₗ[𝕜] S)) ^ 2

theorem isNearIsometry_iff {A : S →ₗ[𝕜] T} {ε : ℝ} :
    A.IsNearIsometry ε ↔ ∀ U : Submodule 𝕜 S, (finrank 𝕜 U : ℝ) - ε * finrank 𝕜 S ≤
      UnitarilyInvariantSeminorm.frobenius 𝕜 S T (A ∘ₗ (U.starProjection : S →ₗ[𝕜] S)) ^ 2 :=
  Iff.rfl

/-- A near isometry with error {lean}`ε` is one with any larger error. -/
theorem IsNearIsometry.mono {A : S →ₗ[𝕜] T} {ε ε' : ℝ} (hA : A.IsNearIsometry ε) (h : ε ≤ ε') :
    A.IsNearIsometry ε' :=
  fun U ↦ le_trans (by gcongr) (hA U)

/-- Composing a near isometry on the left with a linear isometry keeps a near isometry with the
same error. -/
theorem IsNearIsometry.linearIsometry_comp {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] {A : S →ₗ[𝕜] T} {ε : ℝ} (hA : A.IsNearIsometry ε) (V : T →ₗᵢ[𝕜] G) :
    (V.toLinearMap ∘ₗ A).IsNearIsometry ε := by
  intro U
  rw [comp_assoc, frobenius_linearIsometry_comp]
  exact hA U

/-- A near isometry {lean}`A` with error $`\varepsilon < 1` out of a nonzero space is not zero. -/
theorem IsNearIsometry.ne_zero [Nontrivial S] {A : S →ₗ[𝕜] T} {ε : ℝ} (hA : A.IsNearIsometry ε)
    (hε : ε < 1) : A ≠ 0 := by
  -- The case `U = S` reads `(1 - ε) dim S ≤ ‖A‖²`.
  rintro rfl
  have h_top := hA ⊤
  simp at h_top
  have h_pos : (0 : ℝ) < finrank 𝕜 S := by exact_mod_cast finrank_pos
  nlinarith

variable [FiniteDimensional 𝕜 T]

/-- *Near isometries from a small defect.* If $`\|A^\dagger A - 1\|^2 \le \varepsilon^2 \dim S` with
$`\varepsilon \ge 0`, then {lean}`A` is a near isometry with error {lean}`ε`. -/
theorem isNearIsometry_of_sq_frobenius_le {A : S →ₗ[𝕜] T} {ε : ℝ} (hε : 0 ≤ ε)
    (h : UnitarilyInvariantSeminorm.frobenius 𝕜 S S (A.adjoint ∘ₗ A - 1) ^ 2 ≤
      ε ^ 2 * finrank 𝕜 S) :
    A.IsNearIsometry ε := by
  -- On each subspace `U`, `|‖A pr_U‖² - dim U| ≤ √(dim U) · ‖A† A - 1‖_F`, and
  -- `√(dim U) · ε √(dim S) ≤ ε dim S`.
  intro U
  set D := UnitarilyInvariantSeminorm.frobenius 𝕜 S S (A.adjoint ∘ₗ A - 1)
  have h_bound : √(finrank 𝕜 U : ℝ) * D ≤ ε * finrank 𝕜 S := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (√(finrank 𝕜 U : ℝ) * D) ^ 2
        ≤ finrank 𝕜 S * (ε ^ 2 * finrank 𝕜 S) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          gcongr
          exact_mod_cast U.finrank_le
      _ = (ε * finrank 𝕜 S) ^ 2 := by ring
  linarith [(abs_le.1 (A.abs_sq_frobenius_comp_starProjection_sub_finrank_le U)).1]

/-- *Projecting a near isometry.* If {lean}`A` is a near isometry with error {lean}`ε` and the
orthogonal projection {lean}`pr` of the target misses at most $`\delta \dim S` of the squared
Frobenius seminorm of {lean}`A`, that is $`\|(1 - \operatorname{pr}) A\|^2 \le \delta \dim S`, then
$`\operatorname{pr}(A)` is a near isometry with error $`\varepsilon + \delta`. -/
theorem IsNearIsometry.comp_of_isSymmetricProjection {A : S →ₗ[𝕜] T} {ε δ : ℝ}
    (hA : A.IsNearIsometry ε) {pr : T →ₗ[𝕜] T} (hpr : pr.IsSymmetricProjection)
    (h_rest : UnitarilyInvariantSeminorm.frobenius 𝕜 S T ((1 - pr) ∘ₗ A) ^ 2 ≤
      δ * finrank 𝕜 S) :
    (pr ∘ₗ A).IsNearIsometry (ε + δ) := by
  intro U
  set p : S →ₗ[𝕜] S := (U.starProjection : S →ₗ[𝕜] S)
  have h_split := sq_frobenius_eq_sq_frobenius_add_sq_frobenius hpr (A ∘ₗ p)
  have h_cut : UnitarilyInvariantSeminorm.frobenius 𝕜 S T (((1 - pr) ∘ₗ A) ∘ₗ p) ^ 2 ≤
      UnitarilyInvariantSeminorm.frobenius 𝕜 S T ((1 - pr) ∘ₗ A) ^ 2 :=
    pow_le_pow_left₀ (apply_nonneg _ _) (frobenius_comp_starProjection_le _ U) 2
  rw [comp_assoc] at h_cut ⊢
  linarith [hA U]

end LinearMap
