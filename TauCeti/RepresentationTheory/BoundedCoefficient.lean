/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Finsupp
public import TauCeti.RepresentationTheory.AsAlgebraHom
import Mathlib.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bounds from representation coefficients

Let $`\rho` be a representation of a monoid $`G` and let $`a = \Sigma_g a_g g` be an element of the
monoid algebra with eigenvector $`x`: $`\Sigma_g a_g \rho(g) x = \theta x`. If some coefficient
$`g \mapsto \mathcal{l}(\rho(g) x)` of $`x`, for a linear map $`\mathcal{l}` to a normed module, is
bounded and $`\mathcal{l} x \ne 0`, then $`\|\theta\| \le \Sigma_g \|a_g\|`, the $`\mathcal{l}^1`
norm of $`a`. The reason is that the coefficient $`f(g) = \mathcal{l}(\rho(g) x)` satisfies
$`\theta f(g) = \Sigma_{g'} a_{g'} f(g g')`, so that
$`\|\theta\| \|f(g)\| \le (\Sigma_{g'} \|a_{g'}\|) \sup \|f\|` for every $`g`, and taking the
supremum over $`g` gives the bound. If $`\mathbb{k}` has a multiplicative norm
({name}`NormedCommRing` 𝕜 and {name}`NormMulClass` 𝕜, for example a normed field), one can take
$`E = \mathbb{k}` and $`\mathcal{l}` a linear form. The boundedness hypothesis then concerns the
matrix coefficient $`g \mapsto \mathcal{l}(\rho(g) x)`. For $`\mathcal{l} = id` the coefficient is
the orbit map $`g \mapsto \rho(g) x` itself. This case requires a normed carrier and a bounded orbit
of $`x`, which holds for instance when $`\rho` acts by isometries.

For a compact open subgroup $`K` of a locally profinite group $`G` and a function $`h` on $`G/K`
with finite support, the action $`\Sigma_{c \in G/K} h(c) \rho(c) x` of $`h` on a $`K`-fixed vector
$`x` is the action of the element $`\Sigma_c h(c) c` of the monoid algebra, for any choice of
representatives $`c` of the cosets, and its $`\mathcal{l}^1` norm is $`\Sigma_c |h(c)|`. The results
below therefore give the bound $`|\theta(h)| \le \Sigma_{c \in G/K} |h(c)|` for the eigenvalues
$`\theta(h)` of the spherical Hecke algebra $`\mathcal{H}(G, K)` on a $`K`-fixed vector with a
bounded coefficient, or of a unitarisable representation.

More generally, bounds on semilinear observations of the translates of a vector give bounds on
observations of its image under a monoid algebra operator. The loss in a weighted sum of squared
norms is at most the square of the sum of the coefficient norms. Semilinearity allows the
coefficients to be measured after a scalar map without requiring that map to preserve their norms.

## Main results

* {forward}`Representation.norm_le_sum_norm_of_bddAbove_coeff`: the bound for an eigenvector with a
  bounded coefficient $`g \mapsto \mathcal{l}(\rho(g) x)` with $`\mathcal{l} x \ne 0`, for
  $`\mathcal{l}` a linear map to a normed module.
* {forward}`Representation.norm_le_sum_norm_of_bddAbove_norm`: the case $`\mathcal{l} = id`, an
  eigenvector with a bounded orbit in a normed carrier.
* {forward}`Representation.norm_le_sum_norm_of_norm_apply_eq`: the bound for a representation by
  isometries.
* {forward}`Representation.norm_map_asAlgebraHom_apply_le`: the pointwise bound for a semilinear
  observation.
* {forward}`Representation.sum_norm_sq_asAlgebraHom_apply_le`: the weighted squared bound.
* {forward}`Representation.sum_norm_sq_card_smul_asAlgebraHom_apply_le`: the weighted bound for a
  scaled operator with coefficient norms at most one.

## References

* Levent Alpöge, Lean formalization
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis),
  commit 40e56ba: the source's split-place bound lemma in
  src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/
  SphericalParameterBoundSplitPlace.lean and the source's Satake-bound lemma for representations in
  src/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLeCard.lean.
* The scaled bound gives the class-sum estimate used in the source's squared-norm bound for good
  projection translates in grh/src/New/UpperBound/Size/ArchimedeanSize.lean of lsernau/grh-lean
  (revision 72fead1).
-/

public section

namespace Representation

section Eigenvalues

open MonoidAlgebra

variable {𝕜 G E : Type*} [Monoid G]

/-- Let {lean}`x` be an eigenvector of $`a = \Sigma_g a_g g` in a representation {lean}`ρ`, with
eigenvalue {lean}`θ`. If some linear map {lean}`ℓ` to a normed module has {lean}`ℓ x ≠ 0` and the
coefficient $`g \mapsto \mathcal{l}(\rho(g) x)` is bounded, then $`\|\theta\| \le \Sigma_g \|a_g\|`.
When {lean}`𝕜` has a multiplicative norm ({name}`NormedCommRing` 𝕜 and {name}`NormMulClass` 𝕜), a
linear form {lean}`ℓ : Module.Dual 𝕜 V` is the case $`E = \mathbb{k}`. -/
theorem norm_le_sum_norm_of_bddAbove_coeff [SeminormedCommRing 𝕜] {V : Type*} [AddCommMonoid V]
    [Module 𝕜 V] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (ρ : Representation 𝕜 G V) {a : 𝕜[G]} {x : V} {θ : 𝕜} (hθ : ρ.asAlgebraHom a x = θ • x)
    (ℓ : V →ₗ[𝕜] E) (hℓ : ℓ x ≠ 0) (hbdd : BddAbove (Set.range fun g ↦ ‖ℓ (ρ g x)‖)) :
    ‖θ‖ ≤ a.coeff.sum fun _ c ↦ ‖c‖ := by
  refine a.coeff.norm_le_sum_norm_of_sum_smul_mul_eq_smul hbdd
    (Function.ne_iff.2 ⟨1, by simpa using hℓ⟩) fun g ↦ ?_
  rw [← map_smul, ← map_smul, ← hθ, ρ.apply_asAlgebraHom_apply, map_finsuppSum]
  simp only [map_smul]

/-- Let {lean}`x` be an eigenvector of $`a = \Sigma_g a_g g` in a representation {lean}`ρ` on a
normed space, with eigenvalue {lean}`θ`. If the orbit of {lean}`x` is bounded, then
$`\|\theta\| \le \Sigma_g \|a_g\|`. This is the case $`\mathcal{l} = id` of
{name}`Representation.norm_le_sum_norm_of_bddAbove_coeff`. -/
theorem norm_le_sum_norm_of_bddAbove_norm [SeminormedCommRing 𝕜] {V : Type*}
    [NormedAddCommGroup V] [Module 𝕜 V] [NormSMulClass 𝕜 V] (ρ : Representation 𝕜 G V)
    {a : 𝕜[G]} {x : V} {θ : 𝕜} (hθ : ρ.asAlgebraHom a x = θ • x) (hx : x ≠ 0)
    (hbdd : BddAbove (Set.range fun g ↦ ‖ρ g x‖)) :
    ‖θ‖ ≤ a.coeff.sum fun _ c ↦ ‖c‖ :=
  ρ.norm_le_sum_norm_of_bddAbove_coeff hθ LinearMap.id hx hbdd

/-- Let $`x \ne 0` be an eigenvector of $`a = \Sigma_g a_g g` in a representation {lean}`ρ` by
isometries of a normed space, with eigenvalue {lean}`θ`. Then $`\|\theta\| \le \Sigma_g \|a_g\|`. -/
theorem norm_le_sum_norm_of_norm_apply_eq [SeminormedCommRing 𝕜] {V : Type*}
    [NormedAddCommGroup V] [Module 𝕜 V] [NormSMulClass 𝕜 V] (ρ : Representation 𝕜 G V)
    (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖) {a : 𝕜[G]} {x : V} {θ : 𝕜}
    (hθ : ρ.asAlgebraHom a x = θ • x) (hx : x ≠ 0) :
    ‖θ‖ ≤ a.coeff.sum fun _ c ↦ ‖c‖ :=
  ρ.norm_le_sum_norm_of_bddAbove_norm hθ hx ⟨‖x‖, by simp [upperBounds, hρ]⟩

end Eigenvalues

section Semilinear

open scoped BigOperators

variable {k L G V E : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [SeminormedRing L] [SeminormedAddCommGroup E] [Module L E] [IsBoundedSMul L E] {σ : k →+* L}

/-- A semilinear observation of a monoid algebra operator applied to a vector is bounded by
summing the products of the coefficient norms and the observed norms of its translates. -/
theorem norm_map_asAlgebraHom_apply_le (ρ : Representation k G V) (a : MonoidAlgebra k G)
    (x : V) (f : V →ₛₗ[σ] E) :
    ‖f (ρ.asAlgebraHom a x)‖ ≤ ∑ g ∈ a.coeff.support, ‖σ (a.coeff g)‖ * ‖f (ρ g x)‖ := by
  classical
  simp only [ρ.asAlgebraHom_apply, Finsupp.sum, map_sum, map_smulₛₗ]
  exact norm_sum_le_of_le _ fun g _ ↦ norm_smul_le _ _

/-- Bounds on the squared norms of all observed translates give a weighted bound for the
image under the monoid algebra action. The weights must be nonnegative on the sum, and the
orbit bound can vary with the observation. -/
theorem sum_norm_sq_asAlgebraHom_apply_le {ι : Type*} (ρ : Representation k G V)
    (a : MonoidAlgebra k G) (x : V) (s : Finset ι) (f : ι → V →ₛₗ[σ] E) {w B : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : ∀ i ∈ s, ∀ g, ‖f i (ρ g x)‖ ^ 2 ≤ B i) :
    ∑ i ∈ s, w i * ‖f i (ρ.asAlgebraHom a x)‖ ^ 2 ≤
      (∑ g ∈ a.coeff.support, ‖σ (a.coeff g)‖) ^ 2 * ∑ i ∈ s, w i * B i := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hB₀ : 0 ≤ B i := (sq_nonneg _).trans (hB i hi 1)
  have hn : ‖f i (ρ.asAlgebraHom a x)‖ ≤
      (∑ g ∈ a.coeff.support, ‖σ (a.coeff g)‖) * √(B i) := by
    refine (ρ.norm_map_asAlgebraHom_apply_le a x (f i)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (hB i hi g)) (norm_nonneg _)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  simpa only [mul_pow, Real.sq_sqrt hB₀] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- For a finite monoid {lean}`G`, suppose the coefficient norms of {lean}`e` after applying the
scalar map are at most one. Applying {lean}`e` to a translate of {lean}`x` and scaling by $`|G|`
bounds the weighted sum of squared observations by $`|G|^4` times the total weight times the orbit
bound. -/
theorem sum_norm_sq_card_smul_asAlgebraHom_apply_le {ι : Type*} [Fintype G]
    (ρ : Representation k G V) (e : MonoidAlgebra k G) (x : V) (g : G) (s : Finset ι)
    (f : ι → V →ₛₗ[σ] E) {w : ι → ℝ} {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ t, ‖σ (e.coeff t)‖ ≤ 1) (hB : ∀ i ∈ s, ∀ t, ‖f i (ρ t x)‖ ^ 2 ≤ B) :
    ∑ i ∈ s, w i * ‖f i (Fintype.card G • ρ.asAlgebraHom e (ρ g x))‖ ^ 2 ≤
      (Fintype.card G : ℝ) ^ 4 * ((∑ i ∈ s, w i) * B) := by
  classical
  let N := Fintype.card G
  have hcoeff : (∑ t ∈ e.coeff.support, ‖σ (e.coeff t)‖) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ e.coeff.support, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ he t
      _ = e.coeff.support.card := by simp
      _ ≤ (N : ℝ) := by exact_mod_cast Finset.card_le_univ _
  have hsum := ρ.sum_norm_sq_asAlgebraHom_apply_le e (ρ g x) s f hw (B := fun _ ↦ B)
    (fun i hi t ↦ by simpa only [← mul_apply_eq_comp, ← map_mul] using hB i hi (t * g))
  have hsum₀ : 0 ≤ ∑ i ∈ s, w i * B :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) ((sq_nonneg _).trans (hB i hi 1))
  calc
    _ ≤ ∑ i ∈ s, w i * ((N : ℝ) ^ 2 * ‖f i (ρ.asAlgebraHom e (ρ g x))‖ ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i hi)
      rw [map_nsmul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_nsmul_le 2
    _ = (N : ℝ) ^ 2 * ∑ i ∈ s, w i * ‖f i (ρ.asAlgebraHom e (ρ g x))‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm ..
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ∑ i ∈ s, w i * B) := by
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcoeff 2) hsum₀)
    _ = _ := by rw [Finset.sum_mul]; ring

end Semilinear

end Representation
