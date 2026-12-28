/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.Trace.Basic
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.SemiconjBy

set_option doc.verso true

/-!
# Unitary and adjoint invariance of traces

Unitary invariance for traces $`\tau : B \to [0, \infty]` ({name}`TauCeti.IsTrace`) on a
C⋆-algebra $`B`: $`\tau(uxu^\star) = \tau(x)` for $`x \in B_+` and every unitary, or more
generally every isometry, $`u` of the forced unitization
$`B^\dagger = \operatorname{Unitization}(\mathbb{C}, B)`. The product $`uxu^\star` lies in $`B`,
which is an ideal of $`B^\dagger`; it is $`z^\star z` for $`z = x^{1/2}u^\star \in B`,
while $`zz^\star = x^{1/2}u^\star u x^{1/2} = x`, so the trace identity
gives $`\tau(uxu^\star) = \tau(x)`.

The element $`uxu^\star` of $`B` is {name}`Unitization.conjStar` of $`u` and $`x`, from
{module}`TauCeti.Algebra.Algebra.Unitization`.

Adjoint invariance: $`\tau(f(x^\star x)) = \tau(f(xx^\star))` for every $`x \in B` and every
real function $`f` nonnegative on the quasispectrum of $`x^\star x` (Dixmier 1963, Lemme 3,
p. 226). For continuous $`f` with $`f(0) = 0`, write $`f = h^2` with $`h = \sqrt{f}`; then
$`f(x^\star x) = y^\star y` and $`f(xx^\star) = yy^\star` for some $`y \in B`
({name}`TauCeti.exists_star_mul_self_eq_and_mul_star_self_eq`), and the trace identity applies.
Otherwise both sides are the trace of $`0`. Taking $`f(t) = t^{p/2}` in
{forward}`TauCeti.map_cfcₙ_star_mul_self_of_map_star_mul_self` gives adjoint invariance of
absolute moments
({forward}`TauCeti.map_abs_star_nnrpow_of_map_star_mul_self`), hence of the trace gauge
and its finite locus.

## Main results

* {forward}`TauCeti.IsTrace.map_conjStar`: invariance under conjugation by isometries
  $`u^\star u = 1` of $`B^\dagger`.
* {forward}`TauCeti.IsTrace.map_conjStar_of_mem_unitary`: unitary invariance.
* {forward}`TauCeti.map_cfcₙ_star_mul_self_of_map_star_mul_self`: adjoint invariance,
  $`\tau(f(x^\star x)) = \tau(f(xx^\star))`.
* {forward}`TauCeti.map_abs_star_nnrpow_of_map_star_mul_self` gives
  $`\tau(|b^\star|^p) = \tau(|b|^p)` for every $`p \ge 0`.

## References

* Jacques Dixmier, _Traces sur les C\*-algèbres_, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Lemme 3, p. 226.
-/

public section

open scoped ENNReal NNReal

variable {B : Type*} [NonUnitalCStarAlgebra B]

namespace TauCeti

variable [PartialOrder B] [StarOrderedRing B]

namespace IsTrace

variable {τ : B → ℝ≥0∞}

/-- *Isometric invariance of traces*: $`\tau(u x u^\star) = \tau(x)` for $`x \in B_+` and every
isometry $`u^\star u = 1` of the forced unitization $`B^\dagger`. -/
theorem map_conjStar (hτ : IsTrace τ) {u : Unitization ℂ B} (hu : star u * u = 1) {x : B}
    (hx : 0 ≤ x) : τ (u.conjStar x) = τ x := by
  -- `z = x^{1/2} u⋆ ∈ B` has `z⋆z = uxu⋆` and `zz⋆ = x`.
  set s := CFC.sqrt x
  have hs : star s = s := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have hss : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  set z : B := (star u).fst • s + s * (star u).snd
  have hz : (z : Unitization ℂ B) = (s : Unitization ℂ B) * star u :=
    (Unitization.inr_mul_eq_inr s (star u)).symm
  have hsu : star (s : Unitization ℂ B) = s := by rw [← Unitization.inr_star, hs]
  have h₁ : star z * z = u.conjStar x := Unitization.inr_injective (R := ℂ) <| by
    simp [hz, ← hss, hsu, mul_assoc]
  have h₂ : z * star z = x := Unitization.inr_injective (R := ℂ) <| by
    simp [hz, ← hss, hsu, mul_assoc, ← mul_assoc (star u), hu]
  rw [← h₁, hτ.map_star_mul_self, h₂]

/-- *Unitary invariance of traces*: $`\tau(u x u^\star) = \tau(x)` for $`x \in B_+` and every
unitary {lean}`u` of the forced unitization $`B^\dagger`. -/
theorem map_conjStar_of_mem_unitary (hτ : IsTrace τ) {u : Unitization ℂ B}
    (hu : u ∈ unitary (Unitization ℂ B)) {x : B} (hx : 0 ≤ x) : τ (u.conjStar x) = τ x :=
  hτ.map_conjStar (Unitary.star_mul_self_of_mem hu) hx

end IsTrace

variable {α : Type*} {τ : B → α}

omit [PartialOrder B] [StarOrderedRing B] in
/-- *Adjoint invariance*. If a map $`\tau : B \to \alpha` satisfies
$`\tau(x^\star x) = \tau(x x^\star)` for every {lean}`x`, then
$`\tau(f(x^\star x)) = \tau(f(x x^\star))` for every real function {lean}`f` nonnegative on the
quasispectrum of $`x^\star x`. Taking $`f(t) = t^{p/2}` gives $`\tau(|x|^p) = \tau(|x^\star|^p)`. -/
theorem map_cfcₙ_star_mul_self_of_map_star_mul_self (hτ : ∀ x : B, τ (star x * x) = τ (x * star x))
    (x : B) {f : ℝ → ℝ}
    (hf : ∀ t ∈ quasispectrum ℝ (star x * x), 0 ≤ f t) :
    τ (cfcₙ f (star x * x)) = τ (cfcₙ f (x * star x)) := by
  have hσ : quasispectrum ℝ (star x * x) = quasispectrum ℝ (x * star x) :=
    quasispectrum.mul_comm _ _
  by_cases hc : ContinuousOn f (quasispectrum ℝ (star x * x))
  swap
  · rw [cfcₙ_apply_of_not_continuousOn _ hc,
      cfcₙ_apply_of_not_continuousOn _ (hσ ▸ hc : ¬ ContinuousOn f _)]
  by_cases hf0 : f 0 = 0
  swap
  · rw [cfcₙ_apply_of_not_map_zero _ hf0, cfcₙ_apply_of_not_map_zero _ hf0]
  obtain ⟨y, hy₁, hy₂⟩ := exists_star_mul_self_eq_and_mul_star_self_eq x (fun t ↦ √(f t))
    (Real.continuous_sqrt.comp_continuousOn hc) (by simp [hf0])
  have h₁ : cfcₙ (fun t ↦ √(f t) * √(f t)) (star x * x) = cfcₙ f (star x * x) :=
    cfcₙ_congr fun t ht ↦ Real.mul_self_sqrt (hf t ht)
  have h₂ : cfcₙ (fun t ↦ √(f t) * √(f t)) (x * star x) = cfcₙ f (x * star x) :=
    cfcₙ_congr fun t ht ↦ Real.mul_self_sqrt (hf t (hσ ▸ ht))
  rw [← h₁, ← hy₁, hτ, hy₂, h₂]

/-- If $`\tau(x^\star x) = \tau(x x^\star)` for all $`x`, then $`\tau(|b^\star|^p) = \tau(|b|^p)`
for every $`p \ge 0`. -/
theorem map_abs_star_nnrpow_of_map_star_mul_self (hτ : ∀ x : B, τ (star x * x) = τ (x * star x))
    (p : ℝ≥0) (b : B) :
    τ (CFC.abs (star b) ^ p) = τ (CFC.abs b ^ p) := by
  rw [CFC.abs_nnrpow, CFC.abs_nnrpow, star_star,
    CFC.nnrpow_eq_cfcₙ_real _ _ (mul_star_self_nonneg b),
    CFC.nnrpow_eq_cfcₙ_real _ _ (star_mul_self_nonneg b)]
  symm
  apply map_cfcₙ_star_mul_self_of_map_star_mul_self hτ
  intro t ht
  exact Real.rpow_nonneg (quasispectrum_nonneg_of_nonneg _ (star_mul_self_nonneg b) t ht) _

end TauCeti
