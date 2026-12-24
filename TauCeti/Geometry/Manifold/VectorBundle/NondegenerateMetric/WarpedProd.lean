/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import scripts.DocRoles

set_option doc.verso true

/-!
# Warped and orthogonal products of nondegenerate metrics

Given nondegenerate metrics $`g_1` on $`M` and $`g_2` on $`N` of class $`C^k`, of any signatures,
and a nowhere vanishing function $`f : M \to \mathbb{R}` of class $`C^k`, the _warped product_
$`M \times_f N` carries the nondegenerate metric of class $`C^k` which pairs tangent vectors
$`(v_1, v_2)` and $`(w_1, w_2)` at $`(x, y)` as

$`g_1 x v_1 w_1 + f(x)^2 g_2 y v_2 w_2`,

that is $`\pi_1^* g_1 + (f \circ \pi_1)^2 \pi_2^* g_2`. With $`f = 1` this is the orthogonal product
metric. Warped products with a semi-Riemannian base or fibre include the Robertson–Walker spacetimes
$`-dt^2 + a(t)^2 h`, de Sitter space $`-dt^2 + \cosh^2 t \, dx^2`, the Milne universe
$`-dt^2 + t^2 dx^2` and anti-de Sitter space $`dx^2 - \cosh^2 x \, dt^2`.

The warped product of strong metrics is strong, and in finite dimensions its signature at $`(x, y)`
is the sum of the signatures of $`g_1` at $`x` and $`g_2` at $`y`. For Riemannian metrics the
construction is {name}`Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace`, and for constant
warping function $`1` it is {name}`Bundle.ContMDiffRiemannianMetric.prodTangentSpace`.

## Main definitions

* {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.warpedProdTangentSpace`: the warped
  product of two nondegenerate metrics of class $`C^k` with a nowhere vanishing warping function of
  class $`C^k`.
* {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.prodTangentSpace`: the orthogonal product
  of two nondegenerate metrics of class $`C^k`.

## Main results

* {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong.warpedProdTangentSpace` and
  {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsStrong.prodTangentSpace`: warped and
  orthogonal products of strong metrics are strong.
* {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_warpedProdTangentSpace` and
  {forward}`TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_prodTangentSpace`: in finite
  dimensions the signatures of the factors add.
* {forward}`Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_warpedProdTangentSpace` and
  {forward}`Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_prodTangentSpace`: for Riemannian
  metrics these are the Riemannian warped and orthogonal products.

## References

* B. O'Neill, _Semi-Riemannian Geometry with Applications to Relativity_, Academic Press (1983),
  Chapter 7, Definition 33.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}

/-! ### Warped products -/

/-- The warped product of nondegenerate metrics {lean}`g₁` on {lean}`M` and {lean}`g₂` on {lean}`N`
of class $`C^k` with a nowhere vanishing warping function $`f : M \to \mathbb{R}` of class $`C^k`:
the nondegenerate metric of class $`C^k` on $`M \times N` pairing tangent vectors $`(v_1, v_2)` and
$`(w_1, w_2)` at $`(x, y)` as $`g_1 x v_1 w_1 + f(x)^2 g_2 y v_2 w_2`. -/
def warpedProdTangentSpace (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) k f) (hf₀ : ∀ x, f x ≠ 0)
    (g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k) :
    ContMDiffNondegenerateMetric (I := I.prod J) (M := M × N) k where
  toContMDiffSection :=
    ⟨warpedProdTangentSpaceBilinear (fun x ↦ g₁ x) f (fun y ↦ g₂ y),
      contMDiff_warpedProdTangentSpaceBilinear g₁.contMDiff hf g₂.contMDiff⟩
  symm p := isSymm_warpedProdTangentSpaceBilinear (g₁.symm p.1) (g₂.symm p.2)
  nondegenerate p :=
    nondegenerate_warpedProdTangentSpaceBilinear (hf₀ p.1) (g₁.nondegenerate p.1)
      (g₂.nondegenerate p.2)

variable (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k) {f : M → ℝ}
  (hf : ContMDiff I 𝓘(ℝ) k f) (hf₀ : ∀ x, f x ≠ 0)
  (g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k)

/-- At each point, the warped product metric is the warped sum of the factor metrics. -/
theorem warpedProdTangentSpace_apply_eq_warpedProdTangentSpaceBilinear (p : M × N) :
    g₁.warpedProdTangentSpace f hf hf₀ g₂ p =
      warpedProdTangentSpaceBilinear (fun x ↦ g₁ x) f (fun y ↦ g₂ y) p :=
  (rfl)

/-- The warped product metric pairs tangent vectors factor by factor, with the second factor
rescaled by the square of the warping function. -/
@[simp]
theorem warpedProdTangentSpace_apply (p : M × N) (v w : TangentSpace (I.prod J) p) :
    g₁.warpedProdTangentSpace f hf hf₀ g₂ p v w =
      g₁ p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 * g₂ p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 :=
  warpedProdTangentSpaceBilinear_apply p v w

/-- Taking a warped product commutes with lowering the regularity. -/
@[simp]
theorem ofLE_warpedProdTangentSpace {l : ℕ∞ω} (hlk : l ≤ k) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).ofLE hlk =
      (g₁.ofLE hlk).warpedProdTangentSpace f (hf.of_le hlk) hf₀ (g₂.ofLE hlk) :=
  ext fun _ _ _ ↦ by simp

variable {g₁ g₂} in
/-- The warped product of strong metrics is strong. -/
theorem IsStrong.warpedProdTangentSpace (h₁ : g₁.IsStrong) (h₂ : g₂.IsStrong) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsStrong :=
  (isStrong_iff _).mpr fun p ↦ by
    rw [warpedProdTangentSpace_apply_eq_warpedProdTangentSpaceBilinear]
    exact isInvertible_warpedProdTangentSpaceBilinear (hf₀ p.1) (h₁.isInvertible p.1)
      (h₂.isInvertible p.2)

/-- In finite dimensions, the signature of a warped product at $`(x, y)` is the sum of the
signatures of the factors at $`x` and at $`y`. -/
@[simp]
theorem signature_warpedProdTangentSpace [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (p : M × N) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).signature p = g₁.signature p.1 + g₂.signature p.2 := by
  simp only [Prod.ext_iff, signature_fst, signature_snd, Prod.fst_add, Prod.snd_add,
    warpedProdTangentSpace_apply_eq_warpedProdTangentSpaceBilinear]
  exact ⟨sigPos_warpedProdTangentSpaceBilinear (hf₀ p.1),
    sigNeg_warpedProdTangentSpaceBilinear (hf₀ p.1)⟩

/-! ### Orthogonal products -/

/-- The orthogonal product of nondegenerate metrics {lean}`g₁` on {lean}`M` and {lean}`g₂` on
{lean}`N` of class $`C^k`: the nondegenerate metric of class $`C^k` on $`M \times N` pairing tangent
vectors $`(v_1, v_2)` and $`(w_1, w_2)` at $`(x, y)` as $`g_1 x v_1 w_1 + g_2 y v_2 w_2`. It is the
warped product with warping function $`1`. -/
def prodTangentSpace (g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k) :
    ContMDiffNondegenerateMetric (I := I.prod J) (M := M × N) k :=
  g₁.warpedProdTangentSpace (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) g₂

/-- The orthogonal product is the warped product with warping function $`1`. -/
theorem prodTangentSpace_eq_warpedProdTangentSpace :
    g₁.prodTangentSpace g₂ =
      g₁.warpedProdTangentSpace (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) g₂ :=
  (rfl)

/-- The orthogonal product metric pairs tangent vectors factor by factor. -/
@[simp]
theorem prodTangentSpace_apply (p : M × N) (v w : TangentSpace (I.prod J) p) :
    g₁.prodTangentSpace g₂ p v w =
      g₁ p.1 (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        g₂ p.2 (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 := by
  rw [prodTangentSpace_eq_warpedProdTangentSpace, warpedProdTangentSpace_apply, one_pow, one_mul]

/-- Taking an orthogonal product commutes with lowering the regularity. -/
@[simp]
theorem ofLE_prodTangentSpace {l : ℕ∞ω} (hlk : l ≤ k) :
    (g₁.prodTangentSpace g₂).ofLE hlk = (g₁.ofLE hlk).prodTangentSpace (g₂.ofLE hlk) :=
  ext fun _ _ _ ↦ by simp

variable {g₁ g₂} in
/-- The orthogonal product of strong metrics is strong. -/
theorem IsStrong.prodTangentSpace (h₁ : g₁.IsStrong) (h₂ : g₂.IsStrong) :
    (g₁.prodTangentSpace g₂).IsStrong :=
  h₁.warpedProdTangentSpace contMDiff_const (fun _ ↦ one_ne_zero) h₂

/-- In finite dimensions, the signature of an orthogonal product at $`(x, y)` is the sum of the
signatures of the factors at $`x` and at $`y`. -/
@[simp]
theorem signature_prodTangentSpace [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (p : M × N) :
    (g₁.prodTangentSpace g₂).signature p = g₁.signature p.1 + g₂.signature p.2 :=
  signature_warpedProdTangentSpace g₁ contMDiff_const (fun _ ↦ one_ne_zero) g₂ p

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### The Riemannian specialization -/

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {n : ℕ∞ω}
  (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))

/-- The warped product of Riemannian metrics, viewed as a nondegenerate metric, is the warped
product of the nondegenerate metrics. -/
@[simp]
theorem toNondegenerateMetric_warpedProdTangentSpace (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) n f)
    (hf₀ : ∀ x, f x ≠ 0) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).toNondegenerateMetric =
      g₁.toNondegenerateMetric.warpedProdTangentSpace f hf hf₀ g₂.toNondegenerateMetric :=
  TauCeti.Manifold.ContMDiffNondegenerateMetric.ext fun _ _ _ ↦ by simp

/-- The product of Riemannian metrics, viewed as a nondegenerate metric, is the orthogonal product
of the nondegenerate metrics. -/
@[simp]
theorem toNondegenerateMetric_prodTangentSpace :
    (g₁.prodTangentSpace g₂).toNondegenerateMetric =
      g₁.toNondegenerateMetric.prodTangentSpace g₂.toNondegenerateMetric :=
  TauCeti.Manifold.ContMDiffNondegenerateMetric.ext fun _ _ _ ↦ by simp

end Bundle.ContMDiffRiemannianMetric
