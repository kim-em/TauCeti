/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup
import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality
import TauCeti.NumericalAnalysis.Galerkin.WellPosedness
import scripts.DocRoles

set_option doc.verso true

/-!
# Galerkin methods under a Gårding inequality

Let $`A` be a coercive operator on a Hilbert space $`H` over $`\mathbb{R}` or $`\mathbb{C}`,
$`\operatorname{re} \langle v, A(v) \rangle \ge \alpha \|v\|^2` with $`\alpha > 0`, let $`T` be
compact, and let $`A + T` be injective. Then $`A + T` is bijective. If $`V(n)` are
finite-dimensional subspaces with $`\operatorname{dist}(u, V n) \to 0` for every $`u`, then for all
large $`n` there is exactly one $`u_n \in V n` satisfying both the Galerkin equation
$`\langle w, (A + T)(u - u_n) \rangle = 0` for all $`w \in V n` and the bound
$`\|u - u_n\| \le C \operatorname{dist}(u, V n)`, with $`C` independent of $`n` and $`u`. The
subspaces need not be nested, and "for all large $`n`" cannot be replaced by "for all $`n`".

The proof gives a discrete inf-sup condition $`\gamma \|v\| \le \|P_n (A + T) v\|` for $`v \in V n`,
uniform in large $`n`, where $`P_n` is the orthogonal projection onto $`V(n)`. With $`B = A + T` and
the operator $`\Theta = 1 - (T B^{-1})^\dagger`, one has
$`\langle \Theta v, B v \rangle = \langle v, A v \rangle`. The operator $`(T B^{-1})^\dagger` is
compact and $`P_n \to 1` pointwise, so $`\|(P_n - 1)(T B^{-1})^\dagger\| \to 0`, and for
$`v \in V n` the vector $`P_n \Theta v \in V n` tests $`B v` almost as well as $`\Theta v` does.

## Main results

* {forward}`TauCeti.exists_eventually_mul_norm_le_norm_starProjection_of_garding`: the uniform
  discrete inf-sup condition for all large $`n`.
* {forward}`ContinuousLinearMap.eventually_galerkin_quasiOptimal_of_garding`: bijectivity, the
  uniform discrete inf-sup condition, and a unique solution satisfying the quasi-optimal error
  bound.

## References

* S. A. Sauter, C. Schwab, _Boundary Element Methods_, Springer Series in Computational
  Mathematics 39, Springer, 2011, Theorem 4.2.9 and Remark 4.2.8, p. 229.
* R. Kress, _Linear Integral Equations_, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorem 13.7, p. 244.

The statement follows B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC)
({url}`https://github.com/bjbraams/lean-NASC`), file
[NASC/BoundaryElements/LayerPotentials.lean](https://github.com/bjbraams/lean-NASC/blob/main/NASC/BoundaryElements/LayerPotentials.lean)
(its theorem on the eventual well-posedness of Galerkin methods for compact perturbations), which
treats $`\mathbb{C}` with coercivity in modulus through the Galerkin projections of $`A`. The proof
here, through the adjoint of $`T B^{-1}` and the orthogonal projections, is different, and adds the
bijectivity and the discrete inf-sup condition.
-/

public section

open Filter Topology Metric
open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

namespace TauCeti

variable [CompleteSpace H]

/-- *The uniform discrete inf-sup condition under a Gårding inequality.* Let
$`\operatorname{re} \langle v, A(v) \rangle \ge \alpha \|v\|^2` with $`\alpha > 0`, let {lean}`T` be
compact and $`A + T` invertible, and let the orthogonal projections $`P_n` onto subspaces $`V(n)`
converge pointwise to the identity. Then there is $`\gamma > 0` with
$`\gamma \|v\| \le \|P_n (A + T) v\|` for all $`v \in V n` and all large $`n`. -/
theorem exists_eventually_mul_norm_le_norm_starProjection_of_garding {A T : H →L[𝕜] H} {α : ℝ}
    (hα : 0 < α) (hA : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) (hT : IsCompactOperator T)
    (hB : (A + T).IsInvertible) (V : ℕ → Submodule 𝕜 H) [∀ n, (V n).HasOrthogonalProjection]
    (hV : ∀ u, Tendsto (fun n ↦ (V n).starProjection u) atTop (𝓝 u)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ v ∈ V n,
      γ * ‖v‖ ≤ ‖(V n).starProjection ((A + T) v)‖ := by
  obtain ⟨e, he⟩ := hB
  -- `C = (T B⁻¹)†` is compact, and `Θ = 1 - C` satisfies `⟪Θ v, B v⟫ = ⟪v, A v⟫`.
  obtain ⟨C, hC, hCv⟩ : ∃ C : H →L[𝕜] H, IsCompactOperator C ∧
      ∀ v, ⟪C v, (A + T) v⟫_𝕜 = ⟪v, T v⟫_𝕜 :=
    ⟨ContinuousLinearMap.adjoint (T ∘L (e.symm : H →L[𝕜] H)),
      (hT.comp_clm (e.symm : H →L[𝕜] H)).adjoint, fun v ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ← he]
        simp⟩
  have hΘ (v : H) : α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v - C v, (A + T) v⟫_𝕜 := by
    rw [inner_sub_left, hCv, add_apply, inner_add_right, add_sub_cancel_right]
    exact hA v
  have hε : 0 < α / (2 * (‖A + T‖ + 1)) := by positivity
  have hsmall := (hC.tendsto_norm_sub_comp (L := fun n ↦ (V n).starProjection) (L₀ := 1)
    (by simpa using hV)).eventually_lt_const hε
  refine ⟨α / (2 * (‖1 - C‖ + 1)), by positivity, hsmall.mono fun n hn v hv ↦ ?_⟩
  have h := (A + T).sub_mul_norm_le_norm_starProjection_of_le_re_inner C (V n) hΘ hv
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : ‖((V n).starProjection - 1) ∘L C‖ * ‖A + T‖ * ‖v‖ ≤ α / 2 * ‖v‖ := by
    gcongr
    nlinarith [norm_nonneg (((V n).starProjection - 1) ∘L C), norm_nonneg (A + T)]
  nlinarith [norm_nonneg ((V n).starProjection ((A + T) v)), norm_nonneg (1 - C)]

end TauCeti

namespace ContinuousLinearMap

variable [CompleteSpace H]

/-- *Galerkin methods under a Gårding inequality.* Let
$`\operatorname{re} \langle v, A(v) \rangle \ge \alpha \|v\|^2` with $`\alpha > 0`, let {lean}`T` be
compact and $`A + T` injective, and let the finite-dimensional subspaces $`V(n)` approximate every
element: $`\operatorname{infDist}(u, V(n)) \to 0`. Then $`A + T` is bijective, and there are
$`\gamma > 0` and $`C` such that for all large $`n` the discrete inf-sup condition
$`\gamma \|v\| \le \|P_n (A + T) v\|` holds on $`V(n)`, and for every $`u` there is exactly one
$`u_h \in V n` satisfying both the Galerkin equation $`\langle w, (A + T)(u - u_h) \rangle = 0` for
all $`w \in V n` and the bound $`\|u - u_h\| \le C \operatorname{infDist}(u, V(n))`. -/
theorem eventually_galerkin_quasiOptimal_of_garding (A T : H →L[𝕜] H) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) (hT : IsCompactOperator T)
    (hinj : Function.Injective (A + T)) (V : ℕ → Submodule 𝕜 H)
    [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ u, Tendsto (fun n ↦ Metric.infDist u (V n : Set H)) atTop (𝓝 0)) :
    Function.Bijective (A + T) ∧
      ∃ γ C : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N,
        (∀ v : V n, γ * ‖(v : H)‖ ≤ ‖(V n).starProjection ((A + T) v)‖) ∧
        ∀ u : H, ∃! uh : V n, (∀ w : V n, ⟪(w : H), (A + T) (u - uh)⟫_𝕜 = 0) ∧
          ‖u - uh‖ ≤ C * Metric.infDist u (V n : Set H) := by
  have hA' := A.isInvertible_of_coercive hα fun v ↦ by
    rw [← inner_conj_symm, RCLike.conj_re]
    exact hA v
  have hB := hA'.isInvertible_add_of_isCompactOperator_of_injective hT hinj
  -- The projections converge pointwise, since `‖u - Pₙ u‖` is the distance of `u` to `V n`.
  have hP (u : H) : Tendsto (fun n ↦ (V n).starProjection u) atTop (𝓝 u) :=
    Submodule.tendsto_starProjection_self_of_tendsto_infDist (hV u)
  obtain ⟨γ, hγ, hev⟩ :=
    TauCeti.exists_eventually_mul_norm_le_norm_starProjection_of_garding hα hA hT hB V hP
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨hB.bijective, γ, 1 + ‖A + T‖ / γ, hγ, N, fun n hn ↦ ?_⟩
  have hstab (v : V n) : γ * ‖(v : H)‖ ≤ ‖(V n).starProjection ((A + T) v)‖ := hN n hn v v.property
  have key (y : H) : (∀ w : V n, ⟪(w : H), y⟫_𝕜 = 0) ↔ (V n).starProjection y = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w w.property⟩
  refine ⟨hstab, fun u ↦ ?_⟩
  obtain ⟨uh, huh, huniq⟩ :=
    (A + T).existsUnique_starProjection_apply_sub_eq_zero (V n) hγ hstab u
  exact ⟨uh, ⟨(key _).2 huh, (A + T).norm_sub_le_of_le_norm_starProjection (V n) hγ hstab huh⟩,
    fun v hv ↦ huniq v ((key _).1 hv.1)⟩

end ContinuousLinearMap
