/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back group-level moment maps along equivariant maps

Let a Lie group $`G` act on $`(M, \sigma)` with a group-level moment map
$`\mu : M \to \mathfrak{g}^*`. If $`f : N \to M` is a smooth $`G`-equivariant map, then
$`\mu \circ f` is a group-level moment map for the pulled-back form $`f^* \sigma`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`): an equivariant map sends
fundamental vector fields to fundamental vector fields
({name}`TauCeti.mfderiv_fundamentalVectorField_of_map_smul`), so the infinitesimal moment map
condition pulls back ({name}`TauCeti.SmoothTwoForm.IsMomentMap.mpullback`), and the defect of
$`\mu \circ f` is the defect of $`\mu` along $`f` ({forward}`TauCeti.momentDefect_comp`). In
particular an equivariant symplectomorphism $`f`, for which $`f^* \sigma = \tau`, carries
group-level moment maps of $`(M, \sigma)` to those of $`(N, \tau)`. For a map $`f` which is
equivariant and symplectic only on an open set $`S`, such as a partial diffeomorphism, a group-level
moment map $`\mu'` of $`(N, \tau)` with $`\mu(f(y_0)) = \mu'(y_0)` at some $`y_0 \in S` agrees with
$`\mu \circ f` on some $`G`-invariant open neighbourhood of $`y_0`.

Conversely, moment maps on two manifolds can be compared through an equivariant map
$`\Phi : Y \to M` whose differential carries $`\sigma` to a form $`\theta` on $`Y` at every point of
an open set $`s`, such as an equivariant symplectomorphism between invariant open sets. Moment maps
$`\mu` of $`(M, \sigma)` and $`\mu'` of $`(Y, \theta)` then satisfy
$`d\langle\mu \circ \Phi - \mu', \xi\rangle = 0` on $`s`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_apply_comp_sub_eq_zero`), so if
$`\mu(\Phi(y)) = \mu'(y)` at some $`y \in s` the two agree on a neighbourhood of $`y`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.eventually_apply_comp_eq`). Equivariance makes the set
where they agree invariant, so an equivariant partial diffeomorphism restricts to an invariant open
neighbourhood of an orbit on which they agree
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_restrOpen_apply_eq`).

## Main results

* {forward}`TauCeti.momentDefect_comp`: the defect of $`\mu \circ f` at $`(g, y)` is the defect of
  $`\mu` at $`(g, f(y))`.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback`: pullback of a group-level
  moment map along a smooth equivariant map.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_isOpen_forall_apply_eq_of_apply_eq)}`exists_isOpen_forall_apply_eq_of_apply_eq`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: along a map which is
  equivariant and symplectic only on an open set, two group-level moment maps agreeing at one point
  agree on a $`G`-invariant open neighbourhood of it.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.eventually_apply_comp_eq`: moment maps matched by an
  equivariant map whose differential carries one form to the other agree near every point where
  they agree.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_restrOpen_apply_eq`: an equivariant
  symplectic partial diffeomorphism restricts to an invariant neighbourhood of an orbit on which
  two equivariant moment maps agree.

## References

* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26.
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  Chapters 11 and 12 (momentum maps and their equivariance).
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace TauCeti

section Defect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G] {M : Type*} [MulAction G M] {μ : M → Module.Dual 𝕜 (GroupLieAlgebra I G)}

/-- *The defect along an equivariant map.* If $`f : N \to M` is {lean}`G`-equivariant, the defect of
$`\mu \circ f` at $`(g, y)` is the defect of {lean}`μ` at {lean}`(g, f y)`. -/
theorem momentDefect_comp {N : Type*} [MulAction G N] {f : N → M}
    (hf : ∀ (g : G) (y : N), f (g • y) = g • f y) (g : G) (y : N) :
    momentDefect (μ ∘ f) g y = momentDefect μ g (f y) := by
  simp only [momentDefect_def, Function.comp_apply, hf]

end Defect

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

-- The tangent adjoint maps only need `C¹` Lie groups; `lieGroupOne` lowers the smoothness.
attribute [local instance] lieGroupOne

namespace IsEquivariantMomentMap

/-- *Pullback of a group-level moment map along an equivariant map.* If $`f : N \to M` is a smooth
{lean}`G`-equivariant map and {lean}`μ` is a group-level moment map for {lean}`σ`, then
$`\mu \circ f` is a group-level moment map for the pullback $`f^* \sigma`. In particular, an
equivariant symplectomorphism carries group-level moment maps to group-level moment maps. -/
theorem mpullback {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N] [ContMDiffSMul I IN ∞ G N]
    (h : σ.IsEquivariantMomentMap μ) {f : N → M} (hf : ContMDiff IN I' ∞ f)
    (hfg : ∀ (g : G) (y : N), f (g • y) = g • f y) :
    IsEquivariantMomentMap (SmoothForm.mpullback f hf σ) (μ ∘ f) where
  toIsMomentMap := h.toIsMomentMap.mpullback hf fun ξ y ↦ by
    simpa only [InfinitesimalAction.fundamental_apply] using
      mfderiv_fundamentalVectorField_of_map_smul (hf.mdifferentiableAt (by simp))
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) (hfg · y) ξ
  apply_smul g y := by rw [Function.comp_apply, Function.comp_apply, hfg, h.apply_smul]

open Set Pointwise in
/-- *Group-level moment maps agree near an orbit along an equivariant symplectic map.* Let
$`f : N \to M` be differentiable on an open set {lean}`S`, satisfy $`f (g \cdot y) = g \cdot f y`
for $`y \in S`, and pull {lean}`σ` back to {lean}`τ` at the points of {lean}`S`. Let {lean}`μ` and
{lean}`μ'` be group-level moment maps of $`(M, \sigma)` and $`(N, \tau)` with
{lean}`μ (f y₀) = μ' y₀` for some $`y_0 \in S`. Then $`\mu \circ f = \mu'` on some
{lean}`G`-invariant open neighbourhood of {lean}`y₀`. -/
theorem exists_isOpen_forall_apply_eq_of_apply_eq {EN HN : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [CompleteSpace EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction G N]
    [ContMDiffSMul I IN ∞ G N] (h : σ.IsEquivariantMomentMap μ) {τ : SmoothTwoForm IN N}
    {μ' : N → Module.Dual ℝ (GroupLieAlgebra I G)} (h' : τ.IsEquivariantMomentMap μ')
    {f : N → M} {S : Set N} (hS : IsOpen S) (hf : ∀ y ∈ S, MDifferentiableAt IN I' f y)
    (hfg : ∀ (g : G), ∀ y ∈ S, f (g • y) = g • f y)
    (hfσ : ∀ y ∈ S, ∀ v w : TangentSpace IN y,
      σ.eval₂ (f y) (mfderiv IN I' f y v) (mfderiv IN I' f y w) = τ.eval₂ y v w)
    {y₀ : N} (hy₀ : y₀ ∈ S) (hμ : μ (f y₀) = μ' y₀) :
    ∃ W : Set N, IsOpen W ∧ y₀ ∈ W ∧ (∀ g : G, ∀ y ∈ W, g • y ∈ W) ∧ ∀ y ∈ W, μ (f y) = μ' y := by
  have : LocallyPathConnectedSpace N := IN.locallyPathConnectedSpace_of_chartedSpace N
  have : ContinuousSMul G N := ContMDiffSMul.continuousSMul (I := I) (I' := IN) ∞
  set C := connectedComponentIn S y₀
  have hC : IsOpen C := hS.connectedComponentIn
  have hCS : C ⊆ S := connectedComponentIn_subset S y₀
  have hy₀C : y₀ ∈ C := mem_connectedComponentIn hy₀
  -- On `S`, `f` relates the fundamental vector fields, so `μ ∘ f` and `μ'` have components with
  -- the same differential; they are equal on the connected component `C`.
  have hgen (y : N) (hy : y ∈ S) (ξ : GroupLieAlgebra I G) :
      mfderiv IN I' f y (InfinitesimalAction.fundamental I G IN N ξ y) =
        InfinitesimalAction.fundamental I G I' M ξ (f y) := by
    simpa only [InfinitesimalAction.fundamental_apply] using
      mfderiv_fundamentalVectorField_of_map_smul (hf y hy)
        ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero)
        (fun g ↦ hfg g y hy) ξ
  have hC₀ : ∀ y ∈ C, μ (f y) = μ' y := by
    intro y hy
    refine LinearMap.ext fun ξ ↦ sub_eq_zero.1 ?_
    have hdiff : MDifferentiableOn IN 𝓘(ℝ) (fun z ↦ μ (f z) ξ - μ' z ξ) C := fun z hz ↦
      (((h.mdifferentiableAt ξ (f z)).comp z (hf z (hCS hz))).sub
        (h'.mdifferentiableAt ξ z)).mdifferentiableWithinAt
    refine (hdiff.apply_eq_of_mfderiv_eq_zero hC isPreconnected_connectedComponentIn
      (fun z hz ↦ h'.mfderiv_comp_sub_eq_zero h.toIsMomentMap (hf z (hCS hz)) (hgen z (hCS hz))
        (hfσ z (hCS hz)) ξ) hy hy₀C).trans ?_
    rw [hμ, sub_self]
  -- By coadjoint equivariance they also agree on the translates of `C`.
  have hmem {y : N} : y ∈ ⋃ g : G, g • C ↔ ∃ g : G, ∃ c ∈ C, g • c = y := by
    simp only [mem_iUnion, mem_smul_set]
  refine ⟨⋃ g : G, g • C, isOpen_iUnion fun g ↦ hC.smul g, hmem.2 ⟨1, y₀, hy₀C, one_smul G y₀⟩,
    fun g y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨k, c, hc, rfl⟩ := hmem.1 hy
    exact hmem.2 ⟨g * k, c, hc, mul_smul g k c⟩
  · obtain ⟨g, c, hc, rfl⟩ := hmem.1 hy
    rw [hfg g c (hCS hc), h.apply_smul, hC₀ c hc, h'.apply_smul]

end IsEquivariantMomentMap

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [CompleteSpace EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold J ∞ Y] [MulAction G Y] [ContMDiffSMul I J ∞ G Y]
  {θ : SmoothTwoForm J Y} {μ' : Y → Module.Dual ℝ (GroupLieAlgebra I G)}

namespace IsMomentMap

/-- *Moment maps matched by an equivariant map have the same differential.* Let {lean}`μ` be a
moment map of $`(M, \sigma)` and {lean}`μ'` one of $`(Y, \theta)` for the actions of {lean}`G` by
fundamental vector fields, and let $`\Phi : Y \to M` be differentiable at {lean}`y`, equivariant at
{lean}`y`, with differential carrying {lean}`σ` to {lean}`θ` there. Then
$`d\langle\mu \circ \Phi - \mu', \xi\rangle_y = 0` for every $`\xi \in \mathfrak{g}`. -/
theorem mfderiv_apply_comp_sub_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : θ.IsMomentMap (InfinitesimalAction.fundamental I G J Y) μ') {Φ : Y → M} {y : Y}
    (hΦ : MDifferentiableAt J I' Φ y) (hΦG : ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ v w : TangentSpace J y,
      σ.eval₂ (Φ y) (mfderiv J I' Φ y v) (mfderiv J I' Φ y w) = θ.eval₂ y v w)
    (ξ : GroupLieAlgebra I G) :
    mfderiv J 𝓘(ℝ) (fun z ↦ μ (Φ z) ξ - μ' z ξ) y = 0 := by
  -- `Φ` carries the fundamental vector fields on `Y` to those on `M`.
  refine h'.mfderiv_comp_sub_eq_zero h hΦ (fun ζ ↦ ?_) hΦσ ξ
  simpa only [InfinitesimalAction.fundamental_apply] using
    mfderiv_fundamentalVectorField_of_map_smul hΦ
      ((ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero) hΦG ζ

/-- *Moment maps matched by an equivariant map agree near a point where they agree.* Let {lean}`μ`
be a moment map of $`(M, \sigma)` and {lean}`μ'` one of $`(Y, \theta)` for the actions of {lean}`G`
by fundamental vector fields, and let $`\Phi : Y \to M` be differentiable on an open set {lean}`s`,
equivariant at its points, with differential carrying {lean}`σ` to {lean}`θ` there. If
{lean}`μ (Φ y) = μ' y` at a point $`y \in s`, then $`\mu(\Phi(z)) = \mu'(z)` for all $`z` near
{lean}`y`. -/
theorem eventually_apply_comp_eq [FiniteDimensional ℝ E]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (h' : θ.IsMomentMap (InfinitesimalAction.fundamental I G J Y) μ') {Φ : Y → M} {s : Set Y}
    (hs : IsOpen s) (hΦ : MDifferentiableOn J I' Φ s)
    (hΦG : ∀ y ∈ s, ∀ g : G, Φ (g • y) = g • Φ y)
    (hΦσ : ∀ y ∈ s, ∀ v w : TangentSpace J y,
      σ.eval₂ (Φ y) (mfderiv J I' Φ y v) (mfderiv J I' Φ y w) = θ.eval₂ y v w)
    {y : Y} (hy : y ∈ s) (hμ : μ (Φ y) = μ' y) : ∀ᶠ z in 𝓝 y, μ (Φ z) = μ' z := by
  have hd (z : Y) (hz : z ∈ s) : MDifferentiableAt J I' Φ z := hΦ.mdifferentiableAt (hs.mem_nhds hz)
  -- Each component of `μ ∘ Φ - μ'` is locally constant on `s`; compare on a basis of `𝔤`.
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hb (i : Fin (Module.finrank ℝ (GroupLieAlgebra I G))) :
      ∀ᶠ z in 𝓝 y, μ (Φ z) (b i) - μ' z (b i) = 0 := by
    filter_upwards [MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
      (f := fun z ↦ μ (Φ z) (b i) - μ' z (b i))
      (fun z hz ↦ (((h.mdifferentiableAt (b i) (Φ z)).comp z (hd z hz)).sub
        (h'.mdifferentiableAt (b i) z)).mdifferentiableWithinAt) hs
      (fun z hz ↦ mfderiv_apply_comp_sub_eq_zero h h' (hd z hz) (hΦG z hz) (hΦσ z hz) (b i))
      hy] with z hz
    rw [hz, hμ, sub_self]
  filter_upwards [Filter.eventually_all.2 hb] with z hz
  exact b.ext fun i ↦ sub_eq_zero.1 (hz i)

end IsMomentMap

namespace IsEquivariantMomentMap

/-- *Restricting to where two equivariant moment maps agree.* Let $`\Psi : Y \to M` be an
equivariant partial diffeomorphism with invariant source, whose differential carries {lean}`σ` to
{lean}`θ` there, and let equivariant moment maps {lean}`μ` of $`(M, \sigma)` and {lean}`μ'` of
$`(Y, \theta)` agree through {lean}`Ψ` at a point {lean}`y₀` of its source. Then {lean}`Ψ` restricts
to an invariant open neighbourhood of the orbit of {lean}`y₀` on which $`\mu \circ \Psi = \mu'`. -/
theorem exists_restrOpen_apply_eq [FiniteDimensional ℝ E] (hμ : σ.IsEquivariantMomentMap μ)
    (hμ' : θ.IsEquivariantMomentMap μ') (Ψ : PartialDiffeomorph J I' Y M ∞)
    (hΨG : ∀ (g : G), ∀ y ∈ Ψ.source, g • y ∈ Ψ.source ∧ Ψ (g • y) = g • Ψ y)
    (hΨσ : ∀ y ∈ Ψ.source, ∀ v w : TangentSpace J y,
      σ.eval₂ (Ψ y) (mfderiv J I' Ψ y v) (mfderiv J I' Ψ y w) = θ.eval₂ y v w)
    {y₀ : Y} (hy₀ : y₀ ∈ Ψ.source) (h₀ : μ (Ψ y₀) = μ' y₀) :
    ∃ Φ : PartialDiffeomorph J I' Y M ∞, (∀ g : G, g • y₀ ∈ Φ.source) ∧ ⇑Φ = ⇑Ψ ∧
      Φ.source ⊆ Ψ.source ∧ (∀ (g : G), ∀ y ∈ Φ.source, g • y ∈ Φ.source) ∧
      ∀ y ∈ Φ.source, μ (Φ y) = μ' y := by
  -- Where the moment maps agree on the source is invariant, as both are equivariant.
  have hmem {g : G} {y : Y} (hy : y ∈ Ψ.source ∧ μ (Ψ y) = μ' y) :
      g • y ∈ Ψ.source ∧ μ (Ψ (g • y)) = μ' (g • y) := by
    obtain ⟨hgy, hΨg⟩ := hΨG g y hy.1
    exact ⟨hgy, by rw [hΨg, hμ.apply_smul, hμ'.apply_smul, hy.2]⟩
  -- It is open: the moment maps agree near each point where they agree.
  have hS : IsOpen {y | y ∈ Ψ.source ∧ μ (Ψ y) = μ' y} := isOpen_iff_mem_nhds.2 fun y hy ↦
    (hμ.toIsMomentMap.eventually_apply_comp_eq hμ'.toIsMomentMap Ψ.open_source
      (Ψ.contMDiffOn.mdifferentiableOn (by simp)) (fun z hz g ↦ (hΨG g z hz).2) hΨσ hy.1 hy.2).and
      (Ψ.open_source.mem_nhds hy.1) |>.mono fun _ h ↦ ⟨h.2, h.1⟩
  have hsource : (Ψ.restrOpen _ hS).source = {y | y ∈ Ψ.source ∧ μ (Ψ y) = μ' y} := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact Set.inter_eq_right.2 fun y hy ↦ hy.1
  refine ⟨Ψ.restrOpen _ hS, fun g ↦ ?_, PartialDiffeomorph.coe_restrOpen _ hS, ?_,
    fun g y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hsource]
    exact hmem ⟨hy₀, h₀⟩
  · rw [hsource]
    exact fun y hy ↦ hy.1
  · rw [hsource] at hy ⊢
    exact hmem hy
  · rw [hsource] at hy
    rw [PartialDiffeomorph.coe_restrOpen]
    exact hy.2

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
