/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
public import TauCeti.Geometry.Manifold.Morse.Stable.Pair
import TauCeti.Geometry.Manifold.TangentCone.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morse–Smale condition for a product of pairs

Let $`M` and $`N` be compact boundaryless manifolds, $`X_0` and $`X_1` pseudo-gradients on $`M`
adapted to $`f_0` and $`f_1`, and $`Y_0` and $`Y_1` pseudo-gradients on $`N` adapted to $`g_0` and
$`g_1`. The unstable and stable manifolds of the product fields $`(X_i, Y_i)` on $`M \times N`
({name}`TauCeti.IsAdaptedPseudoGradient.prod`) are the products of those of the factors
({name}`TauCeti.IsAdaptedPseudoGradient.unstableSet_prod`), so

$`W^u(p_1, p_2) \cap W^s(q_1, q_2) = (W^u(p_1) \cap W^s(q_1)) \times (W^u(p_2) \cap W^s(q_2))`

({forward}`TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_prod`), and the product of
two Morse–Smale pairs is a Morse–Smale pair
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.prod`). Taking both pairs to be a single
field twice ({name}`TauCeti.IsAdaptedPseudoGradient.isMorseSmalePair_self_iff`), the product of two
Morse–Smale pseudo-gradients is Morse–Smale
({forward}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.prod`).

As in {module}`TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod`, the charts of $`M \times N` are
read on the normed space $`E \times E'` ({name}`TauCeti.chartedSpaceProd` and
{name}`TauCeti.isManifold_chartedSpaceProd`, local instances).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_prod)}`unstableSet_inter_stableSet_prod`:
  the intersections of a product of pairs.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.prod)}`IsMorseSmalePair.prod`:
  the product of two Morse–Smale pairs is a Morse–Smale pair.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.prod)}`IsMorseSmale.prod`: the
  product of two Morse–Smale pseudo-gradients is Morse–Smale.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f₀ f₁ : M → ℝ} {g₀ g₁ : N → ℝ} {X₀ X₁ : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y₀ Y₁ : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁}

/-- *The intersections of a product of pairs are the products of the intersections*:
$`W^u(p_1, p_2) \cap W^s(q_1, q_2) = (W^u(p_1) \cap W^s(q_1)) \times (W^u(p_2) \cap W^s(q_2))`. -/
theorem unstableSet_inter_stableSet_prod (a b : M × N) :
    (hX₀.prod hY₀).flow.unstableSet a ∩ (hX₁.prod hY₁).flow.stableSet b =
      (hX₀.flow.unstableSet a.1 ∩ hX₁.flow.stableSet b.1) ×ˢ
        (hY₀.flow.unstableSet a.2 ∩ hY₁.flow.stableSet b.2) := by
  rw [hX₀.unstableSet_prod hY₀, hX₁.stableSet_prod hY₁, prod_inter_prod]

/-- *The product of two Morse–Smale pairs is a Morse–Smale pair.* If the unstable manifolds of
{lean}`X₀` meet the stable manifolds of {lean}`X₁` transversally, and likewise for {lean}`Y₀` and
{lean}`Y₁`, then so do those of the product fields $`(X_0, Y_0)` and $`(X_1, Y_1)`, since they are
the products of those of the factors. -/
theorem IsMorseSmalePair.prod (hX : IsMorseSmalePair hX₀ hX₁) (hY : IsMorseSmalePair hY₀ hY₁) :
    IsMorseSmalePair (hX₀.prod hY₀) (hX₁.prod hY₁) := by
  -- The product fields have their tangent spaces for the product model, so the unfolding is
  -- applied through `Iff.mpr` rather than `rw`.
  refine isMorseSmalePair_iff.2 fun a b y hy ↦ ?_
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨hy₁, hy₂⟩ := (Set.ext_iff.1 (unstableSet_inter_stableSet_prod (hX₀ := hX₀)
    (hX₁ := hX₁) (hY₀ := hY₀) (hY₁ := hY₁) a b) _).1 hy
  rw [hX₀.unstableSet_prod hY₀, hX₁.stableSet_prod hY₁, eq_top_iff, ← Submodule.prod_top,
    ← hX.span_mtangentConeAt_sup_eq_top hy₁, ← hY.span_mtangentConeAt_sup_eq_top hy₂,
    ← Submodule.prod_sup_prod, modelWithCornersSelf_prod]
  exact sup_le_sup (prod_span_mtangentConeAt_le (subset_closure hy₁.1) (subset_closure hy₂.1))
    (prod_span_mtangentConeAt_le (subset_closure hy₁.2) (subset_closure hy₂.2))

/-- *The product of Morse–Smale pseudo-gradients is Morse–Smale.* On compact Hausdorff
manifolds, if the unstable and stable manifolds of $`X` meet transversally, and so do those of $`Y`,
then so do those of the product field $`(X, Y)`. This is the case $`X_0 = X_1` and $`Y_0 = Y_1` of
{name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.prod`. -/
theorem IsMorseSmale.prod (hXs : hX₀.IsMorseSmale) (hYs : hY₀.IsMorseSmale) :
    (hX₀.prod hY₀).IsMorseSmale :=
  (isMorseSmalePair_self_iff _).1
    (((isMorseSmalePair_self_iff hX₀).2 hXs).prod ((isMorseSmalePair_self_iff hY₀).2 hYs))

end IsAdaptedPseudoGradient

end TauCeti
