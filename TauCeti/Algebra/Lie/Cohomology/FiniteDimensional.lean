/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chevalley–Eilenberg differential on continuous forms with trivial coefficients

Let $`L` be a finite-dimensional Hausdorff topological Lie algebra over a complete nontrivially
normed field $`\mathbb{k}`, and $`N` a topological vector space over $`\mathbb{k}`. Every
alternating map on $`L` is continuous ({name}`AlternatingMap.toContinuousAlternatingMap`), so the
Chevalley–Eilenberg differential {name}`TauCeti.LieModule.Cohomology.d` with coefficients in $`N`,
regarded as a trivial $`L`-module through Mathlib's type synonym
{forward_lean}`TrivialLieModule 𝕜 L N`, acts on continuous alternating forms continuous alternating
$`\mathbb{k}`-multilinear maps from $`L^n` to $`N` ({name}`ContinuousAlternatingMap`). This is
{forward}`TauCeti.LieModule.Cohomology.trivialD`. No Lie module structure on $`N` itself is needed.
Since $`L` acts trivially, the differential has only bracket terms:

$`(d\omega)(x_0, \ldots, x_{n+1}) = \sum_{i < j} (-1)^{i + j} \omega([x_i, x_j], x_0, \ldots, \hat{x}_i, \ldots, \hat{x}_j, \ldots, x_{n+1})`,

and it vanishes in degree zero.

## Main definitions

* {forward}`TauCeti.LieModule.Cohomology.trivialD`: the Chevalley–Eilenberg differential with
  trivial coefficients on continuous alternating forms.

## Main results

* {forward}`TauCeti.LieModule.Cohomology.trivialD_apply`:
  {forward (full := TauCeti.LieModule.Cohomology.trivialD)}`trivialD` is $`d` with coefficients in
  {forward_lean}`TrivialLieModule 𝕜 L N`, transported along {name}`TrivialLieModule.equiv`.
* {forward}`TauCeti.LieModule.Cohomology.trivialD_zero`,
  {forward}`TauCeti.LieModule.Cohomology.trivialD_succ_apply`: the explicit formula.
* {forward}`TauCeti.LieModule.Cohomology.trivialD_trivialD`:
  {forward (full := TauCeti.LieModule.Cohomology.trivialD)}`trivialD` squares to zero.

## References

* C. Chevalley and S. Eilenberg, _Cohomology theory of Lie groups and Lie algebras_,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
-/

public section

noncomputable section

namespace TauCeti.LieModule.Cohomology

variable (𝕜 L N : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [LieRing L] [LieAlgebra 𝕜 L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul 𝕜 L] [T2Space L] [FiniteDimensional 𝕜 L]
  [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [ContinuousSMul 𝕜 N]

/-- The Chevalley–Eilenberg differential on continuous alternating forms on a finite-dimensional Lie
algebra {lean}`L`, with values in {lean}`N` regarded as a trivial {lean}`L`-module
({name}`TrivialLieModule`). -/
def trivialD (n : ℕ) : (L [⋀^Fin n]→L[𝕜] N) →ₗ[𝕜] L [⋀^Fin (n + 1)]→L[𝕜] N :=
  AlternatingMap.toContinuousAlternatingMap.toLinearMap ∘ₗ
    (TrivialLieModule.equiv 𝕜 L N).alternatingMapCongrRight.toLinearMap ∘ₗ
    d 𝕜 L (TrivialLieModule 𝕜 L N) n ∘ₗ
    (TrivialLieModule.equiv 𝕜 L N).alternatingMapCongrRight.symm.toLinearMap ∘ₗ
    AlternatingMap.toContinuousAlternatingMap.symm.toLinearMap

variable {𝕜 L N}

/-- {name}`trivialD` is the Chevalley–Eilenberg differential {name}`d` with coefficients in the
trivial module {lean}`TrivialLieModule 𝕜 L N`, transported along {name}`TrivialLieModule.equiv`. -/
theorem trivialD_apply {n : ℕ} (ω : L [⋀^Fin n]→L[𝕜] N) (v : Fin (n + 1) → L) :
    trivialD 𝕜 L N n ω v = TrivialLieModule.equiv 𝕜 L N (d 𝕜 L (TrivialLieModule 𝕜 L N) n
      ((TrivialLieModule.equiv 𝕜 L N).alternatingMapCongrRight.symm ω.toAlternatingMap) v) := by
  simp only [trivialD, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    AlternatingMap.toContinuousAlternatingMap_symm_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, LinearEquiv.alternatingMapCongrRight_apply_apply]

/-- With trivial coefficients, the differential vanishes in degree zero. -/
@[simp]
theorem trivialD_zero : trivialD 𝕜 L N 0 = 0 := by
  ext ω v
  simp [trivialD_apply, trivial_lie_zero]

/-- *The Chevalley–Eilenberg formula with trivial coefficients*:
$`(d\omega)(x_0, \ldots, x_{n+1}) = \sum_{i < j} (-1)^{i + j} \omega([x_i, x_j], \ldots)`, where the
pairs $`i < j` are written as {lean}`fun (i j : Fin (n + 1)) => (i.castSucc, j.succ)` with
$`i \le j`. -/
theorem trivialD_succ_apply {n : ℕ} (ω : L [⋀^Fin (n + 1)]→L[𝕜] N) (v : Fin (n + 2) → L) :
    trivialD 𝕜 L N (n + 1) ω v =
      ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  simp [trivialD_apply, d_succ_apply, trivial_lie_zero, map_sum, map_zsmul]

/-- The Chevalley–Eilenberg differential with trivial coefficients squares to zero. -/
@[simp]
theorem trivialD_trivialD (n : ℕ) (ω : L [⋀^Fin n]→L[𝕜] N) :
    trivialD 𝕜 L N (n + 1) (trivialD 𝕜 L N n ω) = 0 := by
  ext v
  simp [trivialD]

/-- The Chevalley–Eilenberg differential with trivial coefficients squares to zero, as a composite
of linear maps. -/
theorem trivialD_comp_trivialD (n : ℕ) : trivialD 𝕜 L N (n + 1) ∘ₗ trivialD 𝕜 L N n = 0 :=
  LinearMap.ext (trivialD_trivialD n)

end TauCeti.LieModule.Cohomology
