/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms acting on the Sobolev spaces of a compact manifold

Let $`\Phi : M \to N` be a smooth diffeomorphism of manifolds modelled on $`\mathbb{R}^n`, and fix
chart partitions on $`M` and on $`N`: finitely many cutoffs $`\psi_i` in charts $`e_i` of $`M`, and
$`\varphi_j` in charts $`f_j` of $`N`, whose readings on the manifolds add up to $`1`. They define
the Sobolev spaces $`H^s(M)` and $`H^s(N)` ({name}`TauCeti.chartSobolevSpace`), the closures of the
chart readings of smooth functions. This file shows that precomposition $`u \mapsto u \circ \Phi`
extends to an isomorphism

$`\Phi^*`, a continuous linear equivalence from $`H^s(N)` to $`H^s(M)`

for every real $`s` ({forward}`Diffeomorph.chartSobolevCompEquiv`), and that the extensions of
operators to the Sobolev spaces are transported by these isomorphisms.

The chart $`\Phi \gg f_j` of $`M` has the same target as $`f_j`, and the reading of $`u \circ \Phi`
in it through $`\varphi_j` is the reading $`\varphi_j \cdot (u \circ f_j^{-1})` of $`u` in $`f_j`
({forward}`Diffeomorph.cutoffPushforwardSchwartz_transOpenPartialHomeomorph`). So the chart readings
of $`u \circ \Phi` in the charts $`\Phi \gg f_j` are those of $`u` in the charts $`f_j`
({forward}`Diffeomorph.chartReading_compRightComplexAlgEquiv`), and the readings of the cutoffs
$`\varphi_j` on $`M` through the charts $`\Phi \gg f_j` again add up to $`1`. Chart readings in any
family of charts are bounded by those in a chart partition
({name}`TauCeti.exists_norm_chartReading_le`), so

$`\|u \circ \Phi\|_{H^s(M)} \le C \|u\|_{H^s(N)}`

for smooth $`u` ({forward}`Diffeomorph.exists_norm_chartReading_compRightComplexAlgEquiv_le`), and
likewise for $`\Phi^{-1}`. Precomposition with $`\Phi` therefore extends by continuity to
$`H^s(N) \to H^s(M)`, with inverse the extension of precomposition with $`\Phi^{-1}`. These
isomorphisms are functorial ({forward}`Diffeomorph.chartSobolevCompEquiv_refl`,
{forward}`Diffeomorph.chartSobolevCompEquiv_trans`) and commute with the inclusions
$`H^s \subseteq H^r` ({forward}`Diffeomorph.chartSobolevInclusion_comp_chartSobolevCompEquiv`).

An operator $`P` on the smooth functions on $`M` is carried to $`N` by the pushforward
$`\Phi_* P : u \mapsto P(u \circ \Phi) \circ \Phi^{-1}` ({name}`Diffeomorph.pushforwardOperator`).
When $`P` extends to $`H^s(M) \to H^t(M)`, so does $`\Phi_* P` to $`H^s(N) \to H^t(N)`, and its
extension is the conjugate

$`\Phi_* P = (\Phi^*)^{-1} \circ P \circ \Phi^*` on $`H^s(N)`

({forward}`Diffeomorph.chartSobolevExtension_pushforwardOperator`). In particular, when a
diffeomorphism $`\Phi` of $`M` leaves $`P` invariant, $`\Phi_* P = P`, the extension of $`P`
commutes with the action of $`\Phi` on the Sobolev spaces
({forward}`Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`). This is how an operator
invariant under a group of diffeomorphisms, such as a Haar average, becomes an equivariant operator
between Sobolev spaces.

## Main definitions

* {forward}`Diffeomorph.chartSobolevCompEquiv`: the isomorphism $`H^s(N) \simeq L H^s(M)` extending
  precomposition with a diffeomorphism $`\Phi : M \to N`.

## Main results

* {forward}`Diffeomorph.chartSobolevCompEquiv_toChartSobolevSpace`: on smooth functions it is
  $`u \mapsto u \circ \Phi`.
* {forward}`Diffeomorph.chartSobolevCompEquiv_symm`,
  {forward}`Diffeomorph.chartSobolevCompEquiv_refl`,
  {forward}`Diffeomorph.chartSobolevCompEquiv_trans`: functoriality.
* {forward}`Diffeomorph.chartSobolevInclusion_comp_chartSobolevCompEquiv`: compatibility with the
  inclusions between the Sobolev spaces.
* {forward}`Diffeomorph.chartSobolevExtension_pushforwardOperator`: the extension of the pushforward
  of an operator is the conjugate of its extension.
* {forward}`Diffeomorph.chartSobolevExtension_comp_chartSobolevCompEquiv`: the extension of an
  invariant operator commutes with the action on the Sobolev spaces.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and their invariance under diffeomorphisms).
-/

public section

noncomputable section

open Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace Diffeomorph

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ N)

/-! ### Chart readings of $`u \circ \Phi` -/

/-- *Chart readings along a diffeomorphism.* For a chart {lean}`f` of {lean}`N` and a cutoff
{lean}`φ` in its target, the reading of $`u \circ \Phi` through {lean}`φ` in the chart $`\Phi \gg f`
of {lean}`M`, which has the same target, is the reading $`\varphi \cdot (u \circ f^{-1})` of
{lean}`u` in {lean}`f`. -/
@[simp]
theorem cutoffPushforwardSchwartz_transOpenPartialHomeomorph
    {f : OpenPartialHomeomorph N (CoordinateSpace n)}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
    (φ : 𝓓(⟨f.target, f.open_target⟩, ℝ)) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    (Φ.toHomeomorph.transOpenPartialHomeomorph f).cutoffPushforwardSchwartz
        (Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hf) φ
        (Φ.compRightComplexAlgEquiv u) =
      f.cutoffPushforwardSchwartz hf φ u := by
  ext y
  refine (cutoffPushforwardSchwartz_apply _ _ _ y).trans
    (Eq.trans ?_ (cutoffPushforwardSchwartz_apply hf φ u y).symm)
  rw [compRightComplexAlgEquiv_apply, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    Function.comp_apply, coe_toHomeomorph_symm, apply_symm_apply]
  -- The two cutoffs are `φ`, read in the target of `f` or in that of `Φ ≫ f`, which is the
  -- target of `f` by definition.
  rfl

/-- The reading on {lean}`M` of a cutoff {lean}`φ` through the chart $`\Phi \gg f` is the reading on
{lean}`N` of {lean}`φ` through the chart {lean}`f`, composed with {lean}`Φ`. -/
@[simp]
theorem cutoffPullback_transOpenPartialHomeomorph [T2Space M] [T2Space N]
    {f : OpenPartialHomeomorph N (CoordinateSpace n)}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N)
    (φ : 𝓓(⟨f.target, f.open_target⟩, ℝ)) (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (x : M) :
    (Φ.toHomeomorph.transOpenPartialHomeomorph f).cutoffPullback
        (Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl hf) φ g x =
      f.cutoffPullback hf φ g (Φ x) := by
  by_cases hx : Φ x ∈ f.source
  · rw [cutoffPullback_apply_of_mem hf _ _ hx]
    exact cutoffPullback_apply_of_mem _ _ _ (by simpa using hx)
  · rw [cutoffPullback_apply_of_notMem hf _ _ hx]
    exact cutoffPullback_apply_of_notMem _ _ _ (by simpa using hx)

variable {κ : Type*} {f : κ → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf : ∀ j, f j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ : ∀ j, 𝓓(⟨(f j).target, (f j).open_target⟩, ℝ)}

/-- *The chart readings of $`u \circ \Phi`* in the charts $`\Phi \gg f_j`, through the cutoffs
$`\varphi_j`, are the chart readings of {lean}`u` in the charts $`f_j`. -/
@[simp]
theorem chartReading_compRightComplexAlgEquiv (s : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartReading (fun j ↦ Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (hf j)) φ s
        (Φ.compRightComplexAlgEquiv u) =
      chartReading hf φ s u := by
  ext1 j
  exact (chartReading_apply _ _ s _ j).trans ((congrArg _
    (cutoffPushforwardSchwartz_transOpenPartialHomeomorph Φ (hf j) (φ j) u)).trans
      (chartReading_apply hf φ s u j).symm)

variable [T2Space M] [T2Space N] [Fintype κ] {ι : Type*} [Fintype ι]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- *Precomposition with a diffeomorphism is bounded in the Sobolev norms.* If the readings of the
cutoffs $`\varphi_j` on {lean}`N` through the charts $`f_j` add up to $`1`, then for every family of
cutoffs $`\psi_i` in charts $`e_i` of {lean}`M` there is a constant $`C` such that every smooth $`u`
on {lean}`N` satisfies

$`\|(\psi_i \cdot ((u \circ \Phi) \circ e_i^{-1}))_i\|_{\bigoplus H^s} \le C \|(\varphi_j \cdot (u \circ f_j^{-1}))_j\|_{\bigoplus H^s}`.
-/
theorem exists_norm_chartReading_compRightComplexAlgEquiv_le
    (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1) (s : ℝ) :
    ∃ C, ∀ u, ‖chartReading he ψ s (Φ.compRightComplexAlgEquiv u)‖ ≤
      C * ‖chartReading hf φ s u‖ := by
  -- The cutoffs `φⱼ` in the charts `Φ ≫ fⱼ` form a chart partition of `M`.
  obtain ⟨C, hC⟩ := exists_norm_chartReading_le
    (fun j ↦ Φ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (hf j)) φ he ψ
    (fun x ↦ (Finset.sum_congr rfl fun j _ ↦
      cutoffPullback_transOpenPartialHomeomorph Φ (hf j) (φ j) 1 x).trans (hφ (Φ x))) s
  exact ⟨C, fun u ↦ (hC _).trans_eq (by rw [chartReading_compRightComplexAlgEquiv])⟩

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hφ : ∀ y, ∑ j, (f j).cutoffPullback (hf j) (φ j) 1 y = 1)

/-! ### The action on the Sobolev spaces -/

/-- *A diffeomorphism acts on the Sobolev spaces.* For a diffeomorphism $`\Phi : M \to N` and chart
partitions of {lean}`M` and {lean}`N`, precomposition $`u \mapsto u \circ \Phi` of smooth functions
extends by continuity to an isomorphism $`H^s(N) \simeq L H^s(M)` of the Sobolev spaces, for every
real order {lean}`s`. Its inverse is the extension of precomposition with $`\Phi^{-1}`
({forward}`Diffeomorph.chartSobolevCompEquiv_symm`). -/
def chartSobolevCompEquiv (s : ℝ) : chartSobolevSpace hf φ s ≃L[ℂ] chartSobolevSpace he ψ s :=
  (Φ.compRightComplexAlgEquiv.toLinearEquiv).extend (toChartSobolevSpace hf φ s)
    (toChartSobolevSpace he ψ s) (chartReading hf φ s).denseRange_toRangeClosure
    (by
      simpa using Φ.exists_norm_chartReading_compRightComplexAlgEquiv_le (he := he) (ψ := ψ) hφ s)
    (chartReading he ψ s).denseRange_toRangeClosure
    (by
      simpa using Φ.symm.exists_norm_chartReading_compRightComplexAlgEquiv_le (he := hf)
        (ψ := φ) hψ s)

/-- On smooth functions the action of {lean}`Φ` on the Sobolev spaces is precomposition with
{lean}`Φ`. -/
@[simp]
theorem chartSobolevCompEquiv_toChartSobolevSpace {s : ℝ}
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), N; 𝓘(ℝ, ℂ), ℂ⟯) :
    Φ.chartSobolevCompEquiv hψ hφ s (toChartSobolevSpace hf φ s u) =
      toChartSobolevSpace he ψ s (Φ.compRightComplexAlgEquiv u) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ u

/-- The inverse of the action of {lean}`Φ` on the Sobolev spaces is the action of $`\Phi^{-1}`. -/
@[simp]
theorem chartSobolevCompEquiv_symm {s : ℝ} :
    (Φ.chartSobolevCompEquiv hψ hφ s).symm = Φ.symm.chartSobolevCompEquiv hφ hψ s := by
  refine ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    chartSobolevCompEquiv_toChartSobolevSpace, ContinuousLinearEquiv.symm_apply_eq,
    chartSobolevCompEquiv_toChartSobolevSpace]
  congr 1
  ext x
  simp

/-- The identity of {lean}`M` acts between the Sobolev spaces of two chart partitions of {lean}`M`
as the isomorphism {name}`TauCeti.chartSobolevSpaceCongr` between them, and so as the identity when
the two partitions agree. -/
@[simp]
theorem chartSobolevCompEquiv_refl {ι₂ : Type*} [Fintype ι₂]
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1) {s : ℝ} :
    (Diffeomorph.refl 𝓘(ℝ, CoordinateSpace n) M ∞).chartSobolevCompEquiv hψ hψ₂ s =
      chartSobolevSpaceCongr he₂ ψ₂ he ψ hψ₂ hψ s :=
  ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ by simp)

/-- *The action on the Sobolev spaces is functorial.* For diffeomorphisms $`\Phi : M \to N` and
$`\Psi : N \to P`, acting by {lean}`Ψ` and then by {lean}`Φ` is acting by $`\Psi \circ \Phi`. -/
theorem chartSobolevCompEquiv_trans {P : Type*} [TopologicalSpace P]
    [ChartedSpace (CoordinateSpace n) P] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ P] [T2Space P]
    (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ P) {ν : Type*} [Fintype ν]
    {c : ν → OpenPartialHomeomorph P (CoordinateSpace n)}
    {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ P}
    {χ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
    (hχ : ∀ z, ∑ k, (c k).cutoffPullback (hc k) (χ k) 1 z = 1) {s : ℝ} :
    (Ψ.chartSobolevCompEquiv hφ hχ s).trans (Φ.chartSobolevCompEquiv hψ hφ s) =
      (Φ.trans Ψ).chartSobolevCompEquiv hψ hχ s :=
  ContinuousLinearEquiv.coe_injective
    (LinearMap.rangeClosure_ext _ fun u ↦ by simp [compRightComplexAlgEquiv_trans])

/-- *The action commutes with the inclusions* $`H^s \subseteq H^r` for $`r \le s`. -/
theorem chartSobolevInclusion_comp_chartSobolevCompEquiv {r s : ℝ} (h : r ≤ s) :
    chartSobolevInclusion he ψ h ∘L (Φ.chartSobolevCompEquiv hψ hφ s : _ →L[ℂ] _) =
      (Φ.chartSobolevCompEquiv hψ hφ r : _ →L[ℂ] _) ∘L chartSobolevInclusion hf φ h :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-! ### Transporting operators -/

variable {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ' : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  (hψ' : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ' i) 1 x = 1)
  {f' : κ' → OpenPartialHomeomorph N (CoordinateSpace n)}
  {hf' : ∀ j, f' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ N}
  {φ' : ∀ j, 𝓓(⟨(f' j).target, (f' j).open_target⟩, ℝ)}
  (hφ' : ∀ y, ∑ j, (f' j).cutoffPullback (hf' j) (φ' j) 1 y = 1)
  {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s t : ℝ}

/-- *The extension of a pushforward is the conjugate of the extension.* Let {lean}`P` be an operator
on the smooth functions on {lean}`M` satisfying an a priori estimate
$`\|P u\|_{H^t(M)} \le C \|u\|_{H^s(M)}`, so that it extends to $`H^s(M) \to H^t(M)`. Then its
pushforward $`\Phi_* P : u \mapsto P(u \circ \Phi) \circ \Phi^{-1}` extends to $`H^s(N) \to H^t(N)`
as the conjugate of the extension of {lean}`P` by the action of {lean}`Φ` on the Sobolev spaces. -/
theorem chartSobolevExtension_pushforwardOperator
    (hP : ∃ C, ∀ u, ‖chartReading he' ψ' t (P u)‖ ≤ C * ‖chartReading he ψ s u‖) :
    chartSobolevExtension hf φ hf' φ' (Φ.pushforwardOperator P) s t =
      ((Φ.chartSobolevCompEquiv hψ' hφ' t).symm : _ →L[ℂ] _) ∘L
        chartSobolevExtension he ψ he' ψ' P s t ∘L (Φ.chartSobolevCompEquiv hψ hφ s : _ →L[ℂ] _) :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartSobolevCompEquiv_toChartSobolevSpace, chartSobolevCompEquiv_symm]
    rw [chartSobolevExtension, LinearMap.rangeClosureExtension_toRangeClosure hP,
      chartSobolevCompEquiv_toChartSobolevSpace]
    congr 1
    ext y
    simp

/-- *Invariant operators commute with the action on the Sobolev spaces.* If a diffeomorphism
{lean}`Φ` of {lean}`M` leaves an operator {lean}`P` invariant, $`\Phi_* P = P`, and {lean}`P`
satisfies an a priori estimate $`\|P u\|_{H^t(M)} \le C \|u\|_{H^s(M)}`, then the extension
$`H^s(M) \to H^t(M)` of {lean}`P` commutes with the action of {lean}`Φ` on the Sobolev spaces. -/
theorem chartSobolevExtension_comp_chartSobolevCompEquiv
    {Φ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
    (hP : ∃ C, ∀ u, ‖chartReading he' ψ' t (P u)‖ ≤ C * ‖chartReading he ψ s u‖)
    (hΦP : Φ.pushforwardOperator P = P) :
    chartSobolevExtension he ψ he' ψ' P s t ∘L (Φ.chartSobolevCompEquiv hψ hψ s : _ →L[ℂ] _) =
      (Φ.chartSobolevCompEquiv hψ' hψ' t : _ →L[ℂ] _) ∘L chartSobolevExtension he ψ he' ψ' P s t :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    have hu := (pushforwardOperator_eq_self_iff Φ).1 hΦP u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      chartSobolevCompEquiv_toChartSobolevSpace]
    rw [chartSobolevExtension, LinearMap.rangeClosureExtension_toRangeClosure hP,
      LinearMap.rangeClosureExtension_toRangeClosure hP, chartSobolevCompEquiv_toChartSobolevSpace,
      hu]

end Diffeomorph
