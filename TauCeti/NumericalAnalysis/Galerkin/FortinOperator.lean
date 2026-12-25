/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of Fortin operators

Let $`A`, a continuous $`\Bbbk`-linear map from $`V` to {name}`StrongDual` $`\Bbbk` $`H`, be a
bounded bilinear form, $`A(v)(w) = a(v, w)`, on a normed trial space $`V` and an inner product test
space $`H`, and let $`X \le V` and $`Y \le H` be subspaces. A _Fortin operator_ for $`(X, Y)` is a
map $`P : H \to Y` with $`a(v, P w) = a(v, w)` for all $`v \in X` and $`w \in H`, and
$`\gamma \|P w\| \le \|w\|` for some $`\gamma > 0`. Fortin's criterion says that such an operator
transfers an inf-sup condition on $`V \times H` to the discrete pair $`X \times Y`, with the
constant multiplied by $`\gamma`.

This file proves the converse: if $`X` is finite-dimensional, $`Y` is complete and the discrete
inf-sup condition $`\alpha \|v\| \le \|A(v) \circ \iota\|`, with $`\iota` the inclusion
{name}`Submodule.subtypeL` of $`Y`, holds on $`X` with $`\alpha > 0`, there is a continuous linear
idempotent Fortin operator with $`\gamma = \alpha / \|A\|` when $`A \ne 0`. If $`A = 0`, the
discrete condition forces $`X = \bot` and the zero operator works with any positive $`\gamma`.
Together with Fortin's criterion, and given a positive inf-sup constant on $`V \times H`, the
discrete inf-sup condition is therefore equivalent to the existence of a Fortin operator, with the
constants controlling each other.

The operator is built from the map $`T : Y \to X^*`, $`T y = a(\cdot, y)`. The discrete inf-sup
condition makes its transpose injective, so $`T` is onto because $`X` is finite-dimensional, and
$`T` restricts to an isomorphism from the orthogonal complement in $`Y` of its kernel onto $`X^*`.
Then $`P w` is the preimage of $`a(\cdot, w)` under this isomorphism. Every element $`y` of that
complement is the Riesz representative of $`a(v_0, \cdot)` on $`Y` for some $`v_0 \in X`, which
gives $`\alpha \|P w\| \le \|A\| \|w\|`.

## Main results

* {forward}`ContinuousLinearMap.exists_fortin_of_infSup`: the converse of Fortin's criterion.

The completeness of $`Y` cannot be dropped: if $`H = \mathcal{l}^2`, $`Y` is the dense subspace of
finitely supported sequences, $`h \in \ell^2 \setminus Y` and $`a(v, w) = v \langle h, w \rangle` on
$`V = X = \mathbb{R}`, the discrete inf-sup condition holds with $`\alpha = \|h\| = \|A\|`, but a
Fortin operator with $`\|P w\| \le \|w\|` would force $`h \in Y`. Finite-dimensional subspaces are
complete, so the statement covers finite-dimensional $`Y`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 26.9 (ii).
-/

public section

open Module RCLike

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The map $`w \mapsto a(\cdot, w)` from the test space to the algebraic dual of the trial space
{lean}`X`. -/
private noncomputable def testMap (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V) :
    H →ₗ[𝕜] Dual 𝕜 X :=
  coeLM 𝕜 ∘ₗ ((A.comp X.subtypeL).flip : H →ₗ[𝕜] StrongDual 𝕜 X)

private theorem testMap_apply (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V) (w : H)
    (v : X) : testMap A X w v = A v w := by
  simp [testMap]

/-- Under the discrete inf-sup condition on a finite-dimensional {lean}`X`, every linear functional
on {lean}`X` is $`a(\cdot, y)` for some $`y \in Y`: the transpose $`v \mapsto a(v, \cdot)|_Y` is
injective. -/
private theorem surjective_testMap_comp (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) :
    Function.Surjective (testMap A X ∘ₗ Y.subtype) := by
  rw [← LinearMap.flip_flip (testMap A X ∘ₗ Y.subtype), LinearMap.flip_surjective_iff₁,
    injective_iff_map_eq_zero]
  intro v hv
  have h0 : (A v).comp Y.subtypeL = 0 := ext fun z ↦ by
    simpa [testMap_apply] using LinearMap.congr_fun hv z
  have := hstab v
  rw [h0, norm_zero] at this
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hα)

/-- An element of {lean}`Y` orthogonal to every $`y \in Y` with $`a(\cdot, y) = 0` on {lean}`X` is
the Riesz representative of $`a(v_0, \cdot)` on {lean}`Y` for some $`v_0 \in X`. -/
private theorem exists_apply_eq_inner_of_mem_orthogonal (A : V →L[𝕜] StrongDual 𝕜 H)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {y : Y}
    (hy : y ∈ (LinearMap.ker (testMap A X ∘ₗ Y.subtype))ᗮ) :
    ∃ v₀ : X, ∀ z : Y, A v₀ z = ⟪y, z⟫_𝕜 := by
  have hmem : (innerₛₗ 𝕜 y : Dual 𝕜 Y) ∈
      (LinearMap.ker (testMap A X ∘ₗ Y.subtype)).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun z hz ↦ by
      simpa using Submodule.inner_left_of_mem_orthogonal hz hy
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hmem
  obtain ⟨v₀, hv₀⟩ := hmem
  exact ⟨v₀, fun z ↦ by simpa [testMap_apply] using LinearMap.congr_fun hv₀ z⟩

/-- The stability estimate behind the converse of Fortin's criterion: under the discrete inf-sup
condition, an element {lean}`y` of the orthogonal complement in {lean}`Y` of the kernel of
$`y \mapsto a(\cdot, y)` with $`a(\cdot, y) = a(\cdot, w)` on {lean}`X` satisfies
$`\alpha \|y\| \le \|A\| \|w\|`. -/
private theorem mul_norm_le_of_mem_orthogonal (A : V →L[𝕜] StrongDual 𝕜 H)
    (X : Submodule 𝕜 V) (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) {y : Y}
    (hy : y ∈ (LinearMap.ker (testMap A X ∘ₗ Y.subtype))ᗮ) {w : H}
    (hyw : ∀ v : X, A v y = A v w) : α * ‖y‖ ≤ ‖A‖ * ‖w‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_inner_of_mem_orthogonal A X Y hy
  -- `α ‖v₀‖ ≤ ‖a(v₀, ·)|_Y‖ = ‖y‖` and `‖y‖² = re a(v₀, y) = re a(v₀, w) ≤ ‖A‖ ‖v₀‖ ‖w‖`.
  have hv₀y : α * ‖v₀‖ ≤ ‖y‖ := (hstab v₀).trans <| opNorm_le_bound _ (norm_nonneg y) fun z ↦ by
    simpa only [comp_apply, Submodule.subtypeL_apply, hv₀] using norm_inner_le_norm y z
  have hsq : ‖y‖ ^ 2 ≤ ‖A‖ * ‖v₀‖ * ‖w‖ :=
    calc ‖y‖ ^ 2 = re (A v₀ w) := by rw [← hyw, hv₀, ← norm_sq_eq_re_inner]
      _ ≤ ‖A v₀ w‖ := re_le_norm _
      _ ≤ ‖A‖ * ‖v₀‖ * ‖w‖ := A.le_opNorm₂ (v₀ : V) w
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0
  · rw [← hy0, mul_zero]; positivity
  refine le_of_mul_le_mul_right ?_ hy0
  calc α * ‖y‖ * ‖y‖ = α * ‖y‖ ^ 2 := by ring
    _ ≤ α * (‖A‖ * ‖v₀‖ * ‖w‖) := by gcongr
    _ = ‖A‖ * ‖w‖ * (α * ‖v₀‖) := by ring
    _ ≤ ‖A‖ * ‖w‖ * ‖y‖ := by gcongr

/-- *Converse of Fortin's criterion.* Let $`X \le V` be finite-dimensional and $`Y \le H` a complete
subspace of an inner product space, and let the discrete inf-sup condition
{lean}`∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖` hold on {lean}`X` with $`\alpha > 0`. Then there
is a continuous linear Fortin operator $`P`, a continuous $`\Bbbk`-linear map from $`H` to $`Y`: it
is idempotent, $`a(v, P w) = a(v, w)` for $`v \in X`, and $`(\alpha / \|A\|) \|P w\| \le \|w\|`. -/
theorem exists_fortin_of_infSup (A : V →L[𝕜] StrongDual 𝕜 H) (X : Submodule 𝕜 V)
    (Y : Submodule 𝕜 H) [FiniteDimensional 𝕜 X] [CompleteSpace Y] {α : ℝ} (hα : 0 < α)
    (hstab : ∀ v : X, α * ‖v‖ ≤ ‖(A v).comp Y.subtypeL‖) :
    ∃ P : H →L[𝕜] Y, (∀ w, P (P w : H) = P w) ∧ (∀ (v : X) (w : H), A v (P w) = A v w) ∧
      ∀ w, α / ‖A‖ * ‖P w‖ ≤ ‖w‖ := by
  -- `T y = a(·, y)` on `X` is onto, and its kernel `K` is a closed subspace of `Y`.
  set T := testMap A X ∘ₗ Y.subtype
  set K := LinearMap.ker T
  have : CompleteSpace K := by
    let F : Y →L[𝕜] StrongDual 𝕜 X := (A.comp X.subtypeL).flip.comp Y.subtypeL
    have hK : K = LinearMap.ker (F : Y →ₗ[𝕜] StrongDual 𝕜 X) := by
      simp only [K, T]
      rw [testMap, LinearMap.comp_assoc, ← Submodule.toLinearMap_subtypeL,
        ← toLinearMap_comp]
      exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 coe_injective)
    rw [hK]
    exact F.isClosed_ker.completeSpace_coe
  have hsurj : Function.Surjective T := surjective_testMap_comp A X Y hα hstab
  -- `T` restricts to an isomorphism `e : Kᗮ ≃ Xᵛ`.
  set e := (T.kerComplementEquivRange K.isCompl_orthogonal.symm).trans
    (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hsurj))
  have hTe (f : Dual 𝕜 X) : T (e.symm f) = f := by
    simpa [e] using e.apply_symm_apply f
  -- `P w = e⁻¹ a(·, w)`.
  let P₀ : H →ₗ[𝕜] Y := Kᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ testMap A X
  have hP₀ (w : H) : P₀ w = Kᗮ.subtype (e.symm (testMap A X w)) := rfl
  have hTP (w : H) : testMap A X (P₀ w) = testMap A X w := by
    simpa [hP₀, T] using hTe (testMap A X w)
  have hfortin (v : X) (w : H) : A v (P₀ w) = A v w := by
    simpa [testMap_apply] using LinearMap.congr_fun (hTP w) v
  have hstab' (w : H) : α * ‖P₀ w‖ ≤ ‖A‖ * ‖w‖ := by
    have hw : P₀ w ∈ Kᗮ := by
      rw [hP₀, Submodule.subtype_apply]
      exact (e.symm _).property
    exact mul_norm_le_of_mem_orthogonal A X Y hα hstab hw (hfortin · w)
  have hbound (w : H) : ‖P₀ w‖ ≤ ‖A‖ / α * ‖w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hα]
    exact hstab' w
  refine ⟨P₀.mkContinuous _ hbound, fun w ↦ ?_, hfortin, fun w ↦ ?_⟩
  · -- `P₀` depends on `w` only through `a(·, w)` on `X`, which `P₀ w` reproduces.
    rw [LinearMap.mkContinuous_apply, LinearMap.mkContinuous_apply, hP₀ (P₀ w : H), hTP, hP₀]
  · rw [LinearMap.mkContinuous_apply]
    rcases (norm_nonneg A).eq_or_lt with hA | hA
    · rw [← hA, div_zero, zero_mul]; exact norm_nonneg w
    rw [div_mul_eq_mul_div, div_le_iff₀' hA]
    exact hstab' w

end ContinuousLinearMap
