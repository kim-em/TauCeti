/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak-star continuity and the real structure on a weak dual

The canonical map from the strong dual to the weak dual and precomposition on weak duals are
continuous, and polars of any zero-neighbourhood basis cover
$`\operatorname{WeakDual}(\mathbb{k}, M)` ({forward}`WeakDual.exists_mem_polar_of_hasBasis`). Every
weak-star continuous linear functional on $`\operatorname{WeakDual}(\mathbb{k}, F)` is evaluation at
a point of $`F`. This is Mathlib's weak representation theorem
{name}`LinearMap.IsCompatibleDual.toStrongDual_surjective` for the canonical pairing
$`\operatorname{topDualPairing}(\mathbb{k}, F)`, stated directly for the {name}`WeakDual` type
synonym, so that it applies to $`\operatorname{WeakDual}(\mathbb{k}, F)` whatever instance path
elaborated it. Hahn–Banach separation in a weak dual produces such functionals, and this lemma turns
them into points of the predual.

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, the dual $`\operatorname{WeakDual}(\mathbb{k}, F)`
is also a real vector space. A real multiple $`c \cdot f` is the multiple of $`f` by the scalar
$`(c : \mathbb{k})`, and acts pointwise as multiplication by $`(c : \mathbb{k})`. This real
structure is compatible with the $`\mathbb{k}`-structure by the general scalar tower instance
{name}`WeakDual.instIsScalarTower` from {module}`TauCeti.Topology.Algebra.Module.Spaces.WeakDual`,
and the instance {forward}`WeakDual.instLocallyConvexSpaceReal` records that the weak-star topology
is real locally convex, as needed for real Hahn–Banach separation and the Krein–Milman theorem.
-/

public section

namespace WeakDual

/-- Every weak-star continuous linear functional on {lean}`WeakDual 𝕜 F` is evaluation at a point
of {lean}`F`. -/
theorem exists_forall_apply_eq_apply {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (l : StrongDual 𝕜 (WeakDual 𝕜 F)) :
    ∃ x : F, ∀ φ : WeakDual 𝕜 F, l φ = φ x := by
  obtain ⟨x, rfl⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakDual.pairing 𝕜 F) l
  -- `LinearMap.IsCompatibleDual.toStrongDual` sends `x` to the functional
  -- `(WeakDual.pairing 𝕜 F).flip x`, that is, `φ ↦ φ x`.
  exact ⟨x, fun φ ↦ rfl⟩

section Polar

open Filter
open scoped Topology

/-- For any basis {lean}`B` of neighbourhoods of $`0` in {lean}`M`, every continuous linear
functional {lean}`ψ : WeakDual 𝕜 M` lies in {lean}`fun i => WeakDual.polar 𝕜 (B i)` for some $`i`
satisfying the basis predicate. -/
theorem exists_mem_polar_of_hasBasis {𝕜 M ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    {p : ι → Prop} {B : ι → Set M} (hB : (𝓝 (0 : M)).HasBasis p B) (ψ : WeakDual 𝕜 M) :
    ∃ i, p i ∧ ψ ∈ WeakDual.polar 𝕜 (B i) := by
  have hψ : ψ ⁻¹' Metric.closedBall (0 : 𝕜) 1 ∈ 𝓝 (0 : M) :=
    (WeakDual.toStrongDual ψ).continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds 0 one_pos)
  obtain ⟨i, hi, hBi⟩ := hB.mem_iff.1 hψ
  exact ⟨i, hi, (WeakDual.polar_def 𝕜 (B i)).symm ▸ fun x hx ↦ by simpa using hBi hx⟩

end Polar

section Continuity

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The canonical identity map {lean}`StrongDual 𝕜 E → WeakDual 𝕜 E` is continuous for any
topological module {lean}`E`. -/
@[fun_prop]
theorem continuous_toWeakDual [ContinuousSMul 𝕜 E] :
    Continuous (StrongDual.toWeakDual : StrongDual 𝕜 E → WeakDual 𝕜 E) :=
  continuous_of_continuous_eval fun z ↦ continuous_eval_const z

/-- Precomposition with a continuous linear map {lean}`T : E →L[𝕜] F` is weak-star continuous. -/
@[fun_prop]
theorem continuous_precomp (T : E →L[𝕜] F) :
    Continuous (fun φ : WeakDual 𝕜 F ↦ StrongDual.toWeakDual (T.precomp 𝕜 (toStrongDual φ))) := by
  refine continuous_of_continuous_eval fun x ↦ ?_
  simpa only [ContinuousLinearMap.precomp_apply, StrongDual.toWeakDual_apply,
    ContinuousLinearMap.comp_apply, toStrongDual_apply, id_eq] using
    continuous_eval (continuous_id : Continuous (id : WeakDual 𝕜 F → WeakDual 𝕜 F)) (T x)

end Continuity

section RCLike

variable {𝕜 F : Type*} [RCLike 𝕜] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- A real multiple of a functional in {lean}`WeakDual 𝕜 F` acts as multiplication by the
corresponding scalar of {lean}`𝕜`. -/
theorem real_smul_apply (c : ℝ) (f : WeakDual 𝕜 F) (x : F) : (c • f) x = (c : 𝕜) * f x :=
  -- The real action on `WeakDual 𝕜 F` is pointwise, so `(c • f) x` is `c • f x` by definition,
  -- which `RCLike.real_smul_eq_coe_mul` rewrites.
  RCLike.real_smul_eq_coe_mul c (f x)

/-- A real multiple of a functional in {lean}`WeakDual 𝕜 F` is its multiple by the corresponding
scalar of {lean}`𝕜`. -/
theorem real_smul_eq_coe_smul (c : ℝ) (f : WeakDual 𝕜 F) : c • f = (c : 𝕜) • f :=
  DFunLike.ext _ _ fun x ↦ real_smul_apply c f x

/-- The weak-star topology on {lean}`WeakDual 𝕜 F` is real locally convex: it is defined by the
seminorms of the canonical dual pairing. -/
instance instLocallyConvexSpaceReal {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] : LocallyConvexSpace ℝ (WeakDual 𝕜 F) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing 𝕜 F)))

end RCLike

end WeakDual
