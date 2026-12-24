/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectomorphisms preserving a primitive commute with the Liouville flow

Let $`\sigma` be a two-form on $`M` with primitive $`\theta`, $`\sigma = -d\theta`. Its Liouville
vector field $`Z`, with $`L_Z \sigma = \sigma`, is determined by $`\iota_Z \sigma = -\theta` when
$`\sigma` is nondegenerate. A symplectomorphism which also preserves the primitive $`\theta` must
therefore preserve $`Z`, and so commute with its flow.

This file proves the statement for an arbitrary one-form $`\alpha` in place of $`-\theta`, for a
vector field $`Z` with $`\iota_Z \sigma = \alpha`: if a local diffeomorphism $`f : M \to M_2`
satisfies $`f^*\sigma_2 = \sigma` and $`f^*\alpha_2 = \alpha` with $`\sigma_2` nondegenerate, then
$`df(Z(x)) = Z_2(f(x))` whenever $`\iota_{Z_2} \sigma_2 = \alpha_2`
({forward}`IsLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq`). Indeed both vectors pair under
$`\sigma_2` with $`\operatorname{df}(v)` to $`\alpha v`, and the differential of $`f` is onto.
Neither closedness of the forms nor finite dimensionality is needed. For a diffeomorphism $`\psi`,
apply it to {name}`Diffeomorph.isLocalDiffeomorph` of ψ. With $`\alpha = -\theta` this is the
naturality of Liouville vector fields; with $`\alpha = df` it is the naturality of Hamiltonian
vector fields under symplectomorphisms preserving the Hamiltonian.

By naturality of flows, $`\psi` then conjugates the maximal flows of $`Z` and $`Z_2`, which for
$`M_2 = M` says that $`\psi` commutes with the local flow of $`Z`
({forward}`Diffeomorph.apply_flowOf_of_interior_eq`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_apply_eq_of_interior_eq`: the same at a
  single point, for a map preserving the forms at that point and with surjective differential there.
* {forward}`IsLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq`: a local diffeomorphism preserving
  the two-forms and the one-forms carries the vector field dual to one to the vector field dual to
  the other.
* {forward}`Diffeomorph.apply_flowOf_of_interior_eq`: a diffeomorphism preserving the two-forms and
  the one-forms conjugates the maximal flows of the dual vector fields; in particular
  symplectomorphisms preserving a primitive commute with the local Liouville flow.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 3 (Liouville vector fields and exact symplectomorphisms).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3 (symplectomorphisms of cotangent bundles).
-/

public section

open scoped ContDiff Manifold

namespace Diffeomorph

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂}
  {α : RoughForm I M ℝ 1} {α₂ : RoughForm I₂ M₂ ℝ 1}
  {Z : (x : M) → TangentSpace I x} {Z₂ : (y : M₂) → TangentSpace I₂ y}

/-- *Naturality of the vector field dual to a one-form, at a point.* Let $`f : M \to M_2` pull back
the nondegenerate two-form {lean}`σ₂` and the one-form {lean}`α₂` to {lean}`σ` and {lean}`α` at
{lean}`x`, with surjective differential there. If $`\iota_Z \sigma = \alpha` at {lean}`x` and
$`\iota_{Z_2} \sigma_2 = \alpha_2` at {lean}`f x`, then $`df_x(Z(x)) = Z_2(f(x))`. The hypotheses
only concern the point {lean}`x`, so this applies to maps that preserve the forms near a subset
only, such as exact embeddings of Liouville domains. -/
theorem _root_.TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_apply_eq_of_interior_eq
    (hσ₂ : σ₂.IsNondegenerate) {f : M → M₂} {x : M} (hf : Function.Surjective (mfderiv I I₂ f x))
    (hσ : mpullback I I₂ f σ₂.val x = σ.val x) (hα : mpullback I I₂ f α₂ x = α x)
    (hZ : RoughForm.interior Z σ.val x = α x)
    (hZ₂ : RoughForm.interior Z₂ σ₂.val (f x) = α₂ (f x)) :
    mfderiv I I₂ f x (Z x) = Z₂ (f x) := by
  rw [← sub_eq_zero]
  refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hσ₂ (f x) _ fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hf w
  -- Both vectors pair with `df v` to `α v`: `σ₂(df Z, df v) = σ(Z, v) = α v`, and
  -- `α v = α₂(df v) = σ₂(Z₂, df v)`.
  have h₁ : SmoothBundleForm.eval₂ σ₂ (f x) (mfderiv I I₂ f x (Z x)) (mfderiv I I₂ f x v) =
      α x ![v] := by
    rw [SmoothBundleForm.eval₂_apply, ← mpullback_apply_pair, hσ, ← hZ, RoughForm.interior_apply]
  have h₂ : α x ![v] = SmoothBundleForm.eval₂ σ₂ (f x) (Z₂ (f x)) (mfderiv I I₂ f x v) := by
    rw [← hα, mpullback_apply_one, ← hZ₂, RoughForm.interior_apply, SmoothBundleForm.eval₂_apply]
  rw [← SmoothForm.bilinFormAt_apply, map_sub, LinearMap.sub_apply, SmoothForm.bilinFormAt_apply,
    SmoothForm.bilinFormAt_apply, h₁, h₂, sub_self]

/-- *Naturality of the vector field dual to a one-form, along a local diffeomorphism.* Let
$`f : M \to M_2` be a local diffeomorphism with $`f^*\sigma_2 = \sigma` and $`f^*\alpha_2 = \alpha`,
where {lean}`σ₂` is nondegenerate. If $`\iota_Z \sigma = \alpha` and
$`\iota_{Z_2} \sigma_2 = \alpha_2`, then $`df_x(Z(x)) = Z_2(f(x))` for every {lean}`x`. Only the
surjectivity of each differential of {lean}`f` is used. -/
theorem _root_.IsLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq {f : M → M₂}
    (hf : IsLocalDiffeomorph I I₂ ∞ f) (hσ₂ : σ₂.IsNondegenerate)
    (hσ : SmoothForm.mpullback f hf.contMDiff σ₂ = σ) (hα : mpullback I I₂ f α₂ = α)
    (hZ : RoughForm.interior Z σ.val = α) (hZ₂ : RoughForm.interior Z₂ σ₂.val = α₂) (x : M) :
    mfderiv I I₂ f x (Z x) = Z₂ (f x) :=
  hσ₂.mfderiv_apply_eq_of_interior_eq (hf.isInvertible_mfderiv (by simp) x).surjective
    (by rw [← hσ, SmoothForm.coe_mpullback]) (congrFun hα x) (congrFun hZ x) (congrFun hZ₂ (f x))

variable [T2Space M₂] [BoundarylessManifold I₂ M₂]

/-- *Symplectomorphisms preserving a primitive commute with the Liouville flow.* Let
$`\psi : M \to M_2` be a diffeomorphism with $`\psi^*\sigma_2 = \sigma` and
$`\psi^*\alpha_2 = \alpha`, where {lean}`σ₂` is nondegenerate, and let $`\iota_Z \sigma = \alpha`
and $`\iota_{Z_2} \sigma_2 = \alpha_2` with {lean}`Z₂` of class $`C^1`. Then {lean}`ψ` conjugates
the maximal flows: {lean}`ψ (flowOf Z t x) = flowOf Z₂ t (ψ x)`. For $`M_2 = M` and
$`\alpha = -\theta` with $`\sigma = -d\theta`, a symplectomorphism preserving $`\theta` commutes
with the local flow of the Liouville field of $`\theta`. -/
theorem apply_flowOf_of_interior_eq (ψ : M ≃ₘ⟮I, I₂⟯ M₂) (hσ₂ : σ₂.IsNondegenerate)
    (hσ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) (hα : mpullback I I₂ ψ α₂ = α)
    (hZ : RoughForm.interior Z σ.val = α) (hZ₂ : RoughForm.interior Z₂ σ₂.val = α₂)
    (hZ₂' : CMDiff 1 (fun y ↦ (⟨y, Z₂ y⟩ : TangentBundle I₂ M₂))) (t : ℝ) (x : M) :
    ψ (flowOf Z t x) = flowOf Z₂ t (ψ x) :=
  ψ.apply_flowOf (by simp) hZ₂'
    (ψ.isLocalDiffeomorph.mfderiv_apply_eq_of_interior_eq hσ₂ hσ hα hZ hZ₂) t x

end Diffeomorph
