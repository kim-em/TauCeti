/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative gradient as an adapted pseudo-gradient

Let $`f` be a smooth function on a boundaryless manifold $`M` with a smooth Riemannian metric. If
near each critical point $`x` of $`f` the metric is the Euclidean metric of the coordinates of a
Morse chart ({forward}`TauCeti.MorseChart.IsEuclidean`), then the negative gradient
$`-\operatorname{grad}(f)` is a pseudo-gradient field adapted to $`f`. In such a chart
$`f = f x + (1/2) \Sigma_i w_i z_i^2`, so the gradient reads $`z \mapsto (w_i z_i)_i` and the
negative gradient is the linear field $`z \mapsto (-w_i z_i)_i` of the chart
({forward}`TauCeti.MorseChart.IsEuclidean.neg_mgradient_eq_field`). Away from the critical points,
$`df(-\operatorname{grad}(f)) = -\|\operatorname{grad}(f)\|^2 < 0`.

The results on the flows of adapted pseudo-gradients therefore apply to the negative gradient flow
of such a metric.

## Main declarations

* {forward}`TauCeti.MorseChart.IsEuclidean`: the metric is Euclidean in the coordinates of a Morse
  chart, with {forward}`TauCeti.MorseChart.isEuclidean_iff` and
  {forward}`TauCeti.MorseChart.IsEuclidean.inner_eq`.
* {forward}`TauCeti.MorseChart.IsEuclidean.neg_mgradient_eq_field`: in such a chart the negative
  gradient is the linear field of the chart.
* {forward}`TauCeti.isAdaptedPseudoGradient_neg_mgradient`: the negative gradient is an adapted
  pseudo-gradient.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Section 2.2.
-/

public section

open Bundle Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ} {x : M}

namespace MorseChart

variable (φ : MorseChart E f x)

/-- The metric is *Euclidean in the Morse chart* {lean}`φ` when, on the source of the chart, it is
the dot product of the coordinates $`L(d\psi(v))` of tangent vectors. -/
def IsEuclidean : Prop :=
  ∀ y ∈ φ.toChart.source, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
    inner ℝ v w = φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y v) ⬝ᵥ
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y w)

/-- The defining property of a Morse chart in which the metric is Euclidean. -/
theorem isEuclidean_iff : φ.IsEuclidean ↔ ∀ y ∈ φ.toChart.source, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
    inner ℝ v w = φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y v) ⬝ᵥ
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y w) :=
  Iff.rfl

variable {φ}

/-- In a Morse chart in which the metric is Euclidean, the metric is the dot product of the
coordinates. -/
theorem IsEuclidean.inner_eq (hφ : φ.IsEuclidean) {y : M} (hy : y ∈ φ.toChart.source)
    (v w : TangentSpace 𝓘(ℝ, E) y) :
    inner ℝ v w = φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y v) ⬝ᵥ
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y w) :=
  hφ y hy v w

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- *In a Morse chart in which the metric is Euclidean, the negative gradient is the linear field
of the chart*, $`z \mapsto (-w_i z_i)_i`. -/
theorem IsEuclidean.neg_mgradient_eq_field (hφ : φ.IsEuclidean) {y : M}
    (hy : y ∈ φ.toChart.source) : -mgradient 𝓘(ℝ, E) f y = φ.field y := by
  have h : -φ.field y = mgradient 𝓘(ℝ, E) f y := eq_mgradient_iff.2 fun v ↦ by
    have hX : φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (-φ.field y)) =
        fun i ↦ φ.weight i * φ.coord (φ.toChart y) i := by
      -- `dψ` acts on tangent spaces and `L` on `E`; negation goes through each separately.
      have hneg : φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (-φ.field y)) =
          -φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (φ.field y)) :=
        (congrArg φ.coord (map_neg _ _)).trans (map_neg _ _)
      rw [hneg, φ.coord_mfderiv_field hy]
      ext i
      simp
    rw [hφ.inner_eq hy, φ.mvfderiv_apply hy, hX]
    rfl
  rw [← h, neg_neg]

end MorseChart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- *The negative gradient is an adapted pseudo-gradient* for a smooth function {lean}`f` and a
smooth metric that is Euclidean in a Morse chart at each critical point of {lean}`f`. -/
theorem isAdaptedPseudoGradient_neg_mgradient
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hφ : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean) :
    IsAdaptedPseudoGradient f fun y ↦ -mgradient 𝓘(ℝ, E) f y where
  contMDiff := by
    have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    exact contMDiff_neg_mgradient (n := ∞) hf
  mvfderiv_apply_lt_zero y hy := by
    have hg : mgradient 𝓘(ℝ, E) f y ≠ 0 := by
      rwa [ne_eq, mgradient_eq_zero_iff, mvfderiv_eq_zero_iff]
    rw [mvfderiv_apply_neg_mgradient, neg_lt_zero]
    exact pow_pos (norm_pos_iff.2 hg) 2
  exists_morseChart x hx := by
    obtain ⟨φ, hφ⟩ := hφ x hx
    exact ⟨φ, fun y hy ↦ by rw [hφ.neg_mgradient_eq_field hy, φ.coord_mfderiv_field hy]⟩

end TauCeti
