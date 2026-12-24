/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Topology.VectorBundle.Associated.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of the determinant line isomorphism of an associated bundle

Let $`P` be a principal $`G`-bundle over a manifold $`B`, and let $`G` act linearly on
finite-dimensional normed spaces $`F` and $`F'` over a field $`\mathbb{k}`, with $`F` of dimension
$`n`. A nonzero equivariant alternating map $`\eta : F^n \to F'` with values in a line induces the
isomorphism of line bundles $`\det(P \times_G F) \simeq P \times_G F'`
({name}`TauCeti.AssociatedBundle.detHomeomorph`), reading
$`[p, v_0] \land \cdots \land [p, v_{n-1}] \mapsto [p, \eta v]` in every principal frame $`p`. This
file shows that it is a $`C^k` diffeomorphism of total spaces for every $`k`
({forward}`TauCeti.AssociatedBundle.detDiffeomorph`).

Smoothness is taken over a field $`\mathbb{k}_0` over which $`\mathbb{k}` is a normed algebra, so
that the complex determinant line of a complex associated bundle over a real manifold is covered
($`\mathbb{k}_0 = \mathbb{R}`, $`\mathbb{k} = \mathbb{C}`). It is measured in the charts of the two
total spaces: the charts of $`\det(P \times_G F)` induced by the preferred charts of
$`P \times_G F`, and the preferred charts of $`P \times_G F'`. Both come from the preferred
trivializations of $`P`, so no smoothness of $`P` itself is used; when $`P` is a smooth principal
bundle and $`G` acts smoothly, these charts form the smooth vector bundle structures of
$`P \times_G F`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic")}`TauCeti.AssociatedBundle.contMDiffVectorBundle`),
of its determinant line
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Determinant")}`TauCeti.DetBundle.contMDiffVectorBundle`,
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Determinant")}`TauCeti.DetBundle.contMDiffVectorBundle_restrictScalars`)
and of $`P \times_G F'`.

* *The determinant map.* In the charts at $`a` the determinant map is multiplication of the chart
  coordinate by the fixed vector $`c = \eta (b_0, \ldots, b_{n-1})` of $`F'`
  ({name}`TauCeti.AssociatedBundle.trivializationAt_detMap_snd`), a constant linear map, so it is
  $`C^k` on total spaces ({forward}`TauCeti.AssociatedBundle.contMDiff_detMap`).
* *Its inverse.* Since $`\eta \ne 0`, the vector $`c` is nonzero, because an alternating map of top
  degree that vanishes on a basis vanishes ({name}`AlternatingMap.map_basis_ne_zero_iff'`). So a
  linear form $`f` on the line $`F'` with $`f(c) = 1` reads off the chart coordinate of the
  preimage: the inverse is $`f` in the same charts, again a constant linear map
  ({forward}`TauCeti.AssociatedBundle.contMDiff_detEquiv_symm`).

For a principal $`\operatorname{Spin}^c(4)`-bundle this makes the identification
$`\det W^{\varepsilon} \simeq L` of the determinant line of a spinor bundle with the determinant
line of the $`\operatorname{Spin}^c` structure smooth
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.SpinC.Basic")}`Orientation.spinorDetDiffeomorph`,
and
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothDeterminantLine")}`TauCeti.SpinCStructure.halfSpinorDetDiffeomorph`
for the half-spinor bundles of a $`\operatorname{Spin}^c` structure).

## Main definitions

* {forward}`TauCeti.AssociatedBundle.detDiffeomorph`: the determinant line isomorphism
  $`\det(P \times_G F) \simeq P \times_G F'` as a $`C^k` diffeomorphism of total spaces.

## Main results

* {forward}`TauCeti.AssociatedBundle.contMDiff_detMap`: the determinant map is $`C^k` on total
  spaces.
* {forward}`TauCeti.AssociatedBundle.contMDiff_detEquiv_symm`: so is the inverse of the determinant
  line isomorphism.
* {forward}`TauCeti.AssociatedBundle.toHomeomorph_detDiffeomorph`: the underlying homeomorphism is
  {name}`TauCeti.AssociatedBundle.detHomeomorph`.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §10.7.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
-/

public section

noncomputable section

open Bundle Module

open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

variable {𝕜₀ 𝕜 B G F F' : Type*} [NontriviallyNormedField 𝕜₀] [NontriviallyNormedField 𝕜]
  [NormedAlgebra 𝕜₀ 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜₀ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜₀ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜₀ F'] [IsScalarTower 𝕜₀ 𝕜 F']
  [DistribMulAction G F'] [SMulCommClass G 𝕜 F'] [ContinuousSMul G F']
  {n : ℕ} {k : ℕ∞ω}

/-- *The determinant map is smooth.* For an equivariant {lean}`η`, the fibre maps
{name}`TauCeti.AssociatedBundle.detMap` form a $`C^k` map from the total space of the determinant
line $`\det(P \times_G F)` to the total space of $`P \times_G F'`, for every {lean}`k`: in the
charts at $`a` they are multiplication of the chart coordinate by the fixed vector
$`\eta (b_0, \ldots, b_{n-1})`.
-/
theorem contMDiff_detMap (hn : finrank 𝕜 F = n) {η : F [⋀^Fin n]→ₗ[𝕜] F'}
    (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v) :
    ContMDiff (IB.prod 𝓘(𝕜₀, 𝕜)) (IB.prod 𝓘(𝕜₀, F')) k
      fun w : TotalSpace 𝕜 (DetBundle 𝕜 F (AssociatedBundle G P F)) ↦
        TotalSpace.mk' F' w.proj (detMap G P hn η w.proj w.snd) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ↦ detMap G P hn η x)
    ((ContinuousLinearMap.toSpanSingleton 𝕜
      (η fun i ↦ finBasis 𝕜 F (Fin.cast hn.symm i))).restrictScalars 𝕜₀)
    fun _ _ hx w ↦ by
      have hx' := hx.1
      rw [DetBundle.trivializationAt_baseSet] at hx'
      rw [trivializationAt_detMap_snd hn hη hx', DetBundle.trivializationAt_apply_mk hx',
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]

/-- *The inverse of the determinant line isomorphism is smooth.* If {lean}`F'` is a line and
{lean}`η` is a nonzero equivariant alternating map, the inverses of the fibre isomorphisms
{name}`TauCeti.AssociatedBundle.detEquiv` form a $`C^k` map from the total space of $`P \times_G F'`
to the total space of $`\det(P \times_G F)`, for every {lean}`k`: in the charts at $`a` they are a
fixed linear form on {lean}`F'`. -/
theorem contMDiff_detEquiv_symm (hn : finrank 𝕜 F = n) (hF' : finrank 𝕜 F' = 1)
    {η : F [⋀^Fin n]→ₗ[𝕜] F'} (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v)
    (hη₀ : η ≠ 0) :
    ContMDiff (IB.prod 𝓘(𝕜₀, F')) (IB.prod 𝓘(𝕜₀, 𝕜)) k
      fun z : TotalSpace F' (AssociatedBundle G P F') ↦
        TotalSpace.mk' 𝕜 (E := DetBundle 𝕜 F (AssociatedBundle G P F)) z.proj
          ((detEquiv G P hn hF' hη₀ z.proj).symm z.snd) := by
  have : FiniteDimensional 𝕜 F' := Module.finite_of_finrank_eq_succ hF'
  -- `η` does not vanish on the basis `b₀, …, bₙ₋₁` of `F` coordinatizing determinant lines.
  have hc : η (fun i ↦ finBasis 𝕜 F (Fin.cast hn.symm i)) ≠ 0 := by
    simpa [Function.comp_def] using
      (η.map_basis_ne_zero_iff' ((finBasis 𝕜 F).reindex (finCongr hn))).2 hη₀
  -- A linear form `f` with `f (η (b₀, …, bₙ₋₁)) = 1` reads off the chart coordinate.
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one (V := F') 𝕜 hc
  refine contMDiff_bundleMap_of_constant_coordinates
    (fun x ↦ (detEquiv G P hn hF' hη₀ x).symm)
    ((LinearMap.toContinuousLinearMap f).restrictScalars 𝕜₀) fun _ x hx z ↦ ?_
  have hx' := hx.2
  rw [DetBundle.trivializationAt_baseSet] at hx'
  -- The image of the preimage `w` of `z` has chart coordinate `chartCoord w • η (b₀, …, bₙ₋₁)`.
  have h := trivializationAt_detMap_snd (P := P) hn hη hx' ((detEquiv G P hn hF' hη₀ x).symm z)
  rw [← detEquiv_apply hn hF' hη₀, LinearEquiv.apply_symm_apply] at h
  rw [DetBundle.trivializationAt_apply_mk hx', ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', h, map_smul, hf, smul_eq_mul, mul_one]

variable (G P k) in
/-- *The determinant line of an associated bundle, smoothly.* If {lean}`F'` is a line and {lean}`η`
is a nonzero equivariant alternating map of $`n = \dim F` arguments, the fibre maps
{name}`TauCeti.AssociatedBundle.detMap` form a $`C^k` diffeomorphism of total spaces
$`\det(P \times_G F) \simeq P \times_G F'` over the identity of {lean}`B`, linear on each fibre,
reading $`[p, v_0] \land \cdots \land [p, v_{n-1}] \mapsto [p, \eta v]` in every principal frame
$`p`. Its underlying homeomorphism is {name}`TauCeti.AssociatedBundle.detHomeomorph`
({forward}`toHomeomorph_detDiffeomorph`). -/
def detDiffeomorph (hn : finrank 𝕜 F = n) (hF' : finrank 𝕜 F' = 1)
    {η : F [⋀^Fin n]→ₗ[𝕜] F'} (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v)
    (hη₀ : η ≠ 0) :
    TotalSpace 𝕜 (DetBundle 𝕜 F (AssociatedBundle G P F)) ≃ₘ^k⟮IB.prod 𝓘(𝕜₀, 𝕜),
      IB.prod 𝓘(𝕜₀, F')⟯ TotalSpace F' (AssociatedBundle G P F') where
  toFun w := ⟨w.proj, detMap G P hn η w.proj w.snd⟩
  invFun z := ⟨z.proj, (detEquiv G P hn hF' hη₀ z.proj).symm z.snd⟩
  left_inv w := by
    simp only [← detEquiv_apply hn hF' hη₀, LinearEquiv.symm_apply_apply]
  right_inv z := by
    simp only [← detEquiv_apply hn hF' hη₀, LinearEquiv.apply_symm_apply]
  contMDiff_toFun := contMDiff_detMap hn hη
  contMDiff_invFun := contMDiff_detEquiv_symm hn hF' hη hη₀

@[simp]
theorem detDiffeomorph_apply (hn : finrank 𝕜 F = n) (hF' : finrank 𝕜 F' = 1)
    {η : F [⋀^Fin n]→ₗ[𝕜] F'} (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v)
    (hη₀ : η ≠ 0) (w : TotalSpace 𝕜 (DetBundle 𝕜 F (AssociatedBundle G P F))) :
    detDiffeomorph (IB := IB) G P k hn hF' hη hη₀ w = ⟨w.proj, detMap G P hn η w.proj w.snd⟩ :=
  (rfl)

@[simp]
theorem detDiffeomorph_symm_apply (hn : finrank 𝕜 F = n) (hF' : finrank 𝕜 F' = 1)
    {η : F [⋀^Fin n]→ₗ[𝕜] F'} (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v)
    (hη₀ : η ≠ 0) (z : TotalSpace F' (AssociatedBundle G P F')) :
    (detDiffeomorph (IB := IB) G P k hn hF' hη hη₀).symm z =
      ⟨z.proj, (detEquiv G P hn hF' hη₀ z.proj).symm z.snd⟩ :=
  (rfl)

/-- The underlying homeomorphism of {name}`TauCeti.AssociatedBundle.detDiffeomorph` is
{name}`TauCeti.AssociatedBundle.detHomeomorph`. -/
@[simp]
theorem toHomeomorph_detDiffeomorph (hn : finrank 𝕜 F = n) (hF' : finrank 𝕜 F' = 1)
    {η : F [⋀^Fin n]→ₗ[𝕜] F'} (hη : ∀ (g : G) (v : Fin n → F), η (fun i ↦ g • v i) = g • η v)
    (hη₀ : η ≠ 0) :
    (detDiffeomorph (IB := IB) G P k hn hF' hη hη₀).toHomeomorph =
      detHomeomorph G P hn hF' hη hη₀ :=
  Homeomorph.ext fun w ↦ by
    rw [Diffeomorph.coe_toHomeomorph, detDiffeomorph_apply, detHomeomorph_apply]

end TauCeti.AssociatedBundle
