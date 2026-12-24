/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Distribution.Submersion
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Vertical
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# The mapping torus fibres over the circle

Let $`\varphi : M \simeq_{\mathrm{m}}^{n} M` (a diffeomorphism with respect to the model $`I` on
both sides) be a $`C^n` diffeomorphism of a locally compact Hausdorff manifold and let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its smooth mapping
torus, with projection $`p : Y_{\varphi} \to \mathbb{R} / \mathbb{Z}`, $`[t, x] \mapsto [t]`
({name}`TauCeti.SmoothMappingTorus.proj`). This file shows that $`p` is a $`C^n` submersion whose
kernels form the smooth vertical bundle of $`Y_{\varphi}`, and that the fibre inclusions are smooth
embeddings.

* $`p` is a $`C^n` submersion, with the model space $`E` of $`M` as complement
  ({name}`TauCeti.SmoothMappingTorus.isSubmersionOfComplement_proj`). In the coordinates $`(t, x)`
  it is the first projection $`\mathbb{R} \times M \to \mathbb{R}` followed by the local
  diffeomorphism $`\mathbb{R} \to \mathbb{R} / \mathbb{Z}`, and the quotient map
  $`\mathbb{R} \times M \to Y_{\varphi}` is a surjective local diffeomorphism.
* Hence, for a $`C^n` diffeomorphism of a finite-dimensional manifold and $`m + 1 \le n`, the
  vertical tangent spaces $`V_y = \ker dp_y` form a $`C^m` distribution of rank $`\dim M`
  ({name}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj`), the kernel
  distribution of the submersion $`p`. Through
  {name}`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle` it is the vertical tangent bundle
  $`V` of $`Y_{\varphi}`. For a smooth diffeomorphism, the line field spanned by the suspension
  vector field $`T = \partial_t` is a smooth distribution of rank one
  ({forward}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_span_timeVectorField`), and the two
  split the tangent bundle as $`T Y_{\varphi} = \mathbb{R} T \oplus V`
  ({name}`TauCeti.SmoothMappingTorus.isCompl_span_timeVectorField_ker_mfderiv_proj`).
* For each real $`t`, the fibre inclusion $`x \mapsto [t, x]` is a $`C^n` smooth embedding of $`M`
  onto the fibre $`p^{-1} [t]` ({forward}`TauCeti.SmoothMappingTorus.isSmoothEmbedding_mk`): in
  product charts the slice $`x \mapsto (0, x)` is the inclusion $`u \mapsto (0, u)`, and it is a
  closed embedding by {name}`TauCeti.SmoothMappingTorus.isClosedEmbedding_mk`. The inclusions for
  two lifts $`t` and $`t + k` of the same point of the circle differ by $`\varphi^k`
  ({name}`TauCeti.SmoothMappingTorus.mk_add_intCast`).

No compactness of $`M` is needed.

## Main results

* {name}`TauCeti.SmoothMappingTorus.isSubmersionOfComplement_proj`,
  {name}`TauCeti.SmoothMappingTorus.isSubmersion_proj` and
  {name}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj`, in
  {module}`TauCeti.Geometry.Manifold.Instances.MappingTorus.Vertical`: the projection to the circle
  is a submersion whose kernels form a distribution of rank $`\dim M`.
* {forward}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_span_timeVectorField`: this
  distribution is complementary to the smooth line field $`\mathbb{R} T`.
* {forward}`TauCeti.SmoothMappingTorus.isSmoothEmbedding_mk`: the fibre inclusions are smooth
  embeddings.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 4 (submersions and smooth embeddings) and Chapter 21
  (quotients by discrete group actions).
-/

public noncomputable section

open Set Function Topology Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M)

section Vertical

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] (ψ : M ≃ₘ⟮I, I⟯ M)

/-- The line field $`\mathbb{R} T` spanned by the suspension vector field $`T = \partial_t` is a
smooth distribution of rank one, with global frame $`T`. Together with
{name}`TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj` and the pointwise
splitting {name}`TauCeti.SmoothMappingTorus.isCompl_span_timeVectorField_ker_mfderiv_proj`, this
splits the tangent bundle of the mapping torus as $`T Y_{\varphi} = \mathbb{R} T \oplus V` into
smooth subbundles. -/
theorem isContMDiffDistribution_span_timeVectorField :
    IsContMDiffDistribution (𝓘(ℝ).prod I) ∞ 1
      (fun y : SmoothMappingTorus ψ ↦ ℝ ∙ timeVectorField ψ y) :=
  isContMDiffDistribution_span_singleton (contMDiff_timeVectorField ψ) (timeVectorField_ne_zero ψ)

end Vertical

/-! ### The fibre inclusions -/

section Fibre

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

/-- *The fibre inclusions are smooth embeddings.* For each real {lean}`t`, the fibre inclusion
$`x \mapsto [t, x]` is a $`C^n` smooth embedding of {lean}`M` onto the fibre over the class of
{lean}`t`. -/
theorem isSmoothEmbedding_mk (t : ℝ) : IsSmoothEmbedding I (𝓘(ℝ).prod I) n (mk φ t) := by
  refine ⟨?_, (isClosedEmbedding_mk φ t).isEmbedding⟩
  -- The fibre inclusion at height `t` is the slice `x ↦ (0, x)`, followed by the quotient map and
  -- the time-`t` map of the suspension flow.
  have h : flowDiffeomorph φ t ∘ (uncurry (mk φ) ∘ Prod.mk 0) = mk φ t :=
    funext fun x ↦ by simp [flow_mk]
  rw [← h, isImmersion_diffeomorph_comp_iff]
  exact isImmersion_isLocalDiffeomorphAt_comp (fun x ↦ isLocalDiffeomorph_uncurry_mk φ _)
    (isImmersion_prodMkRight_of_extChartAt_eq_zero (by simp))

end Fibre

end SmoothMappingTorus

end TauCeti
