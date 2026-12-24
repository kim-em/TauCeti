/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Submersion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-space charts from local defining functions

Let $`\rho : M \to \mathbb{R}` be $`C^n`, $`1 \le n`, on an open subset $`U` of a boundaryless
manifold modelled on a finite-dimensional real space $`E`, and let $`p \in U` be a regular point of
$`\rho`. Then $`\rho` is affine in a $`C^n` partial diffeomorphism $`e` from a neighbourhood of $`p`
inside $`U` onto an open subset of $`E`, centred at $`p`: $`\rho(e^{-1}(z)) = \ell(z) + \rho(p)` for
a nonzero continuous linear functional $`\mathcal{l}`. Consequently, if a set $`D` agrees on $`U`
with the superlevel set $`\{\rho \ge 0\}` and $`\rho p = 0`, then $`D` reads in $`e` as the closed
half-space $`\{z \mid 0 \le \ell(z)\}`.

No regularity of $`\rho` outside $`U` is needed. The chart is the scalar submersion chart
{name}`TauCeti.scalarSubmersionChartAt` of the restriction of $`\rho` to $`U`, which is $`C^n` on
all of $`U` and therefore lies in the maximal atlas of $`U`, carried to $`M` by the inclusion of
$`U`.

## Main results

* {forward}`TauCeti.IsRegularPoint.exists_partialDiffeomorph_normalForm`: a function that is $`C^n`
  on an open set and regular at $`p` is affine in a $`C^n` partial diffeomorphism centred at $`p`.
* {forward}`TauCeti.IsRegularPoint.exists_partialDiffeomorph_halfSpace`: a set with a local defining
  function regular at a zero $`p` is a half-space in a $`C^n` partial diffeomorphism centred at
  $`p`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4 (the rank theorem) and Proposition 5.47 (regular domains).
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M]
  {ρ : M → ℝ} {U : Set M} {p : M}

/-- *The submersion normal form in a partial diffeomorphism.* If {lean}`ρ` is $`C^n`, $`1 \le n`, on
an open set {lean}`U` and regular at $`p \in U`, then there are a $`C^n` partial diffeomorphism $`e`
from a neighbourhood of {lean}`p` inside {lean}`U` onto an open subset of the model space, with
$`e(p) = 0`, and a nonzero continuous linear functional $`\mathcal{l}` such that
$`\rho(e^{-1}(z)) = \ell(z) + \rho(p)` on the target of $`e`. -/
theorem IsRegularPoint.exists_partialDiffeomorph_normalForm (hreg : IsRegularPoint I 𝓘(ℝ) ρ p)
    (hn : 1 ≤ n) (hU : IsOpen U) (hρ : ContMDiffOn I 𝓘(ℝ) n ρ U) (hp : p ∈ U) :
    ∃ e : PartialDiffeomorph I 𝓘(ℝ, E) M E n, p ∈ e.source ∧ e.source ⊆ U ∧ e p = 0 ∧
      ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ z ∈ e.target, ρ (e.symm z) = ℓ z + ρ p := by
  -- Restrict `ρ` to the open subtype `V = U`, where it is `C^n` everywhere and regular at `q = p`.
  let V : Opens M := ⟨U, hU⟩
  let f : V → ℝ := ρ ∘ Subtype.val
  let q : V := ⟨p, hp⟩
  have hf : ContMDiff I 𝓘(ℝ) n f := hρ.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property
  have hf1 : ContMDiffAt I 𝓘(ℝ) 1 f q := (hf q).of_le hn
  have hregf : IsRegularPoint I 𝓘(ℝ) f q := hreg.comp <| isRegularPoint_iff.2
    ((isLocalDiffeomorph_subtype_val (I := I) (n := 1) (U := V) q).isInvertible_mfderiv
      one_ne_zero).surjective
  -- The extended scalar submersion chart of `f` at `q` is a partial diffeomorphism on `V`, which
  -- we carry to `M`.
  let Φ := (scalarSubmersionChartAt hf1 hregf).toPartialDiffeomorphOfMemMaximalAtlas
    (scalarSubmersionChartAt_mem_maximalAtlas hf1 hregf fun x _ ↦ hf x)
  have hqΦ : q ∈ Φ.source := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source]
    exact mem_scalarSubmersionChartAt_source hf1 hregf
  obtain ⟨e, hes, het, heq, hesymm⟩ := Φ.exists_ambient_of_opens ⟨q⟩
  refine ⟨e, hes ▸ mem_image_of_mem _ hqΦ, hes ▸ Subtype.coe_image_subset (V : Set M) Φ.source, ?_,
    fderiv ℝ (f ∘ (extChartAt I q).symm) (extChartAt I q q), fun h ↦ ?_, fun z hz ↦ ?_⟩
  · rw [heq q, OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply]
    exact scalarSubmersionChartAt_extend_self hf1 hregf
  · obtain ⟨v, hv⟩ := hregf.surjective_fderiv_comp_extChartAt_symm 1
    rw [h, zero_apply] at hv
    exact zero_ne_one hv
  · -- In the chart, `f` is the affine map `ℓ + f q`.
    have hzΦ : z ∈ ((scalarSubmersionChartAt hf1 hregf).extend I).target := by
      have h : z ∈ Φ.target := het ▸ hz
      rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_target] at h
      rwa [OpenPartialHomeomorph.extend_target, I.range_eq_univ, inter_univ]
    rw [hesymm z, OpenPartialHomeomorph.coe_toPartialDiffeomorphOfMemMaximalAtlas_symm]
    exact apply_scalarSubmersionChartAt_extend_symm hf1 hregf hzΦ

/-- *Half-space charts from a local defining function.* Let {lean}`ρ` be $`C^n`, $`1 \le n`, on an
open set {lean}`U`, on which a set {lean}`D` is the superlevel set $`\{\rho \ge 0\}`, and let
$`p \in U` be a regular zero of {lean}`ρ`. Then there are a $`C^n` partial diffeomorphism $`e` from
a neighbourhood of {lean}`p` inside {lean}`U` onto an open subset of the model space, with
$`e(p) = 0`, and a nonzero continuous linear functional $`\mathcal{l}` such that {lean}`D` reads in
$`e` as the half-space $`\{z \mid 0 \le \ell(z)\}`. -/
theorem IsRegularPoint.exists_partialDiffeomorph_halfSpace (hreg : IsRegularPoint I 𝓘(ℝ) ρ p)
    (hn : 1 ≤ n) (hU : IsOpen U) (hρ : ContMDiffOn I 𝓘(ℝ) n ρ U) (hp : p ∈ U) (hρp : ρ p = 0)
    {D : Set M} (hD : ∀ x ∈ U, x ∈ D ↔ 0 ≤ ρ x) :
    ∃ e : PartialDiffeomorph I 𝓘(ℝ, E) M E n, p ∈ e.source ∧ e.source ⊆ U ∧ e p = 0 ∧
      ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ z ∈ e.target, e.symm z ∈ D ↔ 0 ≤ ℓ z := by
  obtain ⟨e, hpe, heU, hep, ℓ, hℓ, he⟩ := hreg.exists_partialDiffeomorph_normalForm hn hU hρ hp
  refine ⟨e, hpe, heU, hep, ℓ, hℓ, fun z hz ↦ ?_⟩
  rw [hD _ (heU (e.symm.map_source hz)), he z hz, hρp, add_zero]

end TauCeti
