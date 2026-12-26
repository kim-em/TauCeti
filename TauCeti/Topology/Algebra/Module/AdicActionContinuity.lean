/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.Module.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of linear group actions from adic stabilizer bounds

Let $`R` be a commutative ring, $`K` a normed field that is an $`R`-algebra, and $`\pi \in R` an
element whose image in $`K` is topologically nilpotent (for instance
$`\lVert \operatorname{algebraMap}(R, K, \pi) \rVert < 1`, such as $`R = \mathbb{Z}_p`,
$`K = \mathbb{Q}_p`, $`\pi = p`). Suppose a topological group $`G` acts $`R`-linearly on an
$`R`-module $`M` so that every $`m \in M` is fixed modulo $`\pi^k \cdot M` on a neighbourhood of
$`1 \in G`.

Whenever an $`R`-linear map $`L` from $`M` into a topological $`K`-vector space $`E` has von Neumann
bounded range over $`K`, every orbit map $`g \mapsto L (g \cdot m)` is continuous. This holds
automatically when $`M` is finitely generated over $`R` and either $`E` is normed with
$`\forall r,\ \lVert \operatorname{algebraMap}(R, K, r) \rVert \le 1`, or $`R` is compact and acts
continuously on $`E`. Passing to $`K \otimes_{R} M` with the induced action
$`g \mapsto id_K \otimes (g \cdot \cdot)`, every $`K`-linear map $`l` from $`K \otimes_{R} M` to
$`E` such that $`m \mapsto l(1 \otimes m)` has von Neumann bounded range (in particular under either
finiteness condition above) yields continuous orbit maps $`G \to E`.

## Main results

* {forward}`LinearMap.continuousAt_one_comp_smul_of_isVonNBounded`,
  {forward}`LinearMap.continuous_comp_smul_of_isVonNBounded`: continuity of
  $`g \mapsto L (g \cdot m)` when {forward_lean}`Set.range L` is von Neumann bounded over $`K`.
* {forward}`LinearMap.continuous_comp_smul_of_finite`: continuity for a finitely generated
  $`R`-module into a normed $`K`-space when
  $`\forall r \in R,\ \lVert \operatorname{algebraMap}(R, K, r) \rVert \le 1`.
* {forward}`LinearMap.continuous_linearMap_lTensor_smul_of_isVonNBounded`,
  {forward}`LinearMap.continuous_linearMap_lTensor_smul_of_finite`,
  {forward}`LinearMap.continuous_linearMap_lTensor_smul_of_compact`: continuity of
  $`g \mapsto l((\mathrm{id}_K \otimes (g \cdot \cdot))(x))` on $`K \otimes_{R} M`, where
  the action is {name}`LinearMap.lTensor` of {name}`DistribSMul.toLinearMap`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean][ComparisonTheorem]
(the source's theorem on continuity of the Galois action on ℓ-adic cohomology).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ComparisonTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean
-/

public section

open Filter Topology
open scoped TensorProduct Pointwise

namespace LinearMap

section VonNBounded

variable {G R K M E : Type*} [CommSemiring R] [NormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module K E] [Module R E] [IsScalarTower R K E]

/-- If {lean}`L : M →ₗ[R] E` has von Neumann bounded range over {lean}`K`, $`\pi : R` is
topologically nilpotent in {lean}`K`, and for every $`k` a neighbourhood of $`1 : G` moves {lean}`m`
by a multiple of $`\pi^k`, then $`g \mapsto L (g \cdot m)` is continuous at $`1`. -/
theorem continuousAt_one_comp_smul_of_isVonNBounded [Monoid G] [TopologicalSpace G]
    [MulAction G M] (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    ContinuousAt (fun g : G ↦ L (g • m)) 1 := by
  rw [ContinuousAt, one_smul]
  refine tendsto_sub_nhds_zero_iff.mp fun U hU ↦ Filter.mem_map.mpr ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Set.MapsTo ((algebraMap R K π) ^ k • ·) (Set.range L) U :=
    (hπ.eventually ((hL hU).eventually_nhds_zero (mem_of_mem_nhds hU))).exists
  filter_upwards [hmod k] with g ⟨y, hy⟩
  have hdiff : L (g • m) - L m = (algebraMap R K π) ^ k • L y := by
    rw [← map_sub, ← hy, map_smul, ← algebraMap_smul K (π ^ k), map_pow]
  simpa only [Set.mem_preimage, hdiff] using hk ⟨y, rfl⟩

/-- If a group {lean}`G` with separately continuous multiplication acts {lean}`R`-linearly on
{lean}`M`, {lean}`L : M →ₗ[R] E` has von Neumann bounded range over {lean}`K`, $`\pi : R` is
topologically nilpotent in {lean}`K`, and {lean}`m` is fixed modulo $`\pi^k \cdot M` near $`1`, then
$`g \mapsto L (g \cdot m)` is continuous on all of {lean}`G`. -/
theorem continuous_comp_smul_of_isVonNBounded [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M]
    (L : M →ₗ[R] E) (hL : Bornology.IsVonNBounded K (Set.range L))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  let L' : M →ₗ[R] E := L.comp (DistribSMul.toLinearMap R M g₀)
  have hrange : Set.range L' = Set.range L := by
    have hfun : (L' : M → E) = L ∘ (g₀ • ·) := funext fun y ↦ by simp [L']
    rw [hfun]
    exact (MulAction.surjective g₀).range_comp L
  have h1 := continuousAt_one_comp_smul_of_isVonNBounded L' (hrange ▸ hL) hπ hmod
  have h1' : ContinuousAt (fun g : G ↦ L' (g • m)) (g₀⁻¹ * g₀) := by
    rwa [inv_mul_cancel]
  simpa only [Function.comp_def, L', LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
    Homeomorph.coe_mulLeft, mul_smul, smul_inv_smul] using
    h1'.comp (Homeomorph.mulLeft g₀⁻¹).continuous.continuousAt

/-- If {lean}`l : K ⊗[R] M →ₗ[K] E` sends $`1 \otimes M` to a von Neumann bounded subset of
{lean}`E`, $`\pi : R` is topologically nilpotent in {lean}`K`, and every $`m : M` is fixed modulo
$`\pi^k \cdot M` near $`1`, then
{lean}`fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` is continuous for
every {lean}`x`. -/
theorem continuous_linearMap_lTensor_smul_of_isVonNBounded [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M]
    (l : K ⊗[R] M →ₗ[K] E)
    (hl : Bornology.IsVonNBounded K (Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)))
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have htmul : (fun g : G ↦
        l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) (a ⊗ₜ[R] m))) =
        fun g : G ↦ (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a) (g • m) :=
      funext fun g ↦ by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          TensorProduct.mk_apply, LinearMap.lTensor_tmul, DistribSMul.toLinearMap_apply]
    have hrange : Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a) =
        a • Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1) := by
      rw [← Set.image_smul, ← Set.range_comp]
      congr 1; funext m
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        TensorProduct.mk_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul]
    exact continuous_comp_smul_of_isVonNBounded
      (l.restrictScalars R ∘ₗ TensorProduct.mk R K M a) (hrange ▸ hl.smul_set a) hπ (hmod m)
  | add x y hx hy => exact (hx.add hy).congr fun g ↦ by simp only [Pi.add_apply, map_add]

/-- Continuity of {lean}`fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` when
{lean}`R` is a compact ring acting continuously on {lean}`E`, {lean}`M` is finitely generated over
{lean}`R`, $`\pi : R` is topologically nilpotent in {lean}`K`, and every $`m : M` is fixed modulo
$`\pi^k \cdot M` on a neighbourhood of $`1`. -/
theorem continuous_linearMap_lTensor_smul_of_compact [TopologicalSpace R] [CompactSpace R]
    [Module.Finite R M] [ContinuousSMul K E] [ContinuousSMul R E]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [DistribMulAction G M] [SMulCommClass G R M] (l : K ⊗[R] M →ₗ[K] E)
    {π : R} (hπ : Tendsto (fun k : ℕ ↦ (algebraMap R K π) ^ k) atTop (𝓝 0))
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) := by
  have hcomp : IsCompact (Set.range (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)) := by
    simpa [Submodule.map_top, LinearMap.coe_range] using
      ((Module.Finite.fg_top (R := R) (M := M)).map
        (l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1)).isCompact
  exact continuous_linearMap_lTensor_smul_of_isVonNBounded l (hcomp.isVonNBounded K) hπ hmod x

end VonNBounded

section Normed

variable {G R K M E : Type*} [CommSemiring R] [NormedField K] [Algebra R K]
  [AddCommGroup M] [Module R M] [SeminormedAddCommGroup E] [NormedSpace K E]
  [Module R E] [IsScalarTower R K E]

/-- Continuity of $`g \mapsto L (g \cdot m)` for a finitely generated {lean}`R`-module {lean}`M` and
a normed {lean}`K`-space {lean}`E`, when $`\lVert \operatorname{algebraMap}(R, K, r) \rVert \le 1`
for all $`r : R`, {lean}`‖algebraMap R K π‖ < 1`, and {lean}`m` is fixed modulo $`\pi^k \cdot M`
near $`1` for every $`k`. -/
theorem continuous_comp_smul_of_finite [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1) (L : M →ₗ[R] E)
    {m : M} (hmod : ∀ k : ℕ, ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) :
    Continuous (fun g : G ↦ L (g • m)) :=
  continuous_comp_smul_of_isVonNBounded L (L.isVonNBounded_range_of_finite hR)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod

/-- Continuity of {lean}`fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)` on
$`K \otimes_{R} M` into a normed {lean}`K`-space {lean}`E`, when {lean}`M` is finitely generated
over {lean}`R`, {lean}`∀ r : R, ‖algebraMap R K r‖ ≤ 1`, {lean}`‖algebraMap R K π‖ < 1`, and every
$`m : M` is fixed modulo $`\pi^k \cdot M` near $`1`. -/
theorem continuous_linearMap_lTensor_smul_of_finite [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [DistribMulAction G M] [SMulCommClass G R M] [Module.Finite R M]
    (hR : ∀ r : R, ‖algebraMap R K r‖ ≤ 1) {π : R} (hπ : ‖algebraMap R K π‖ < 1)
    (l : K ⊗[R] M →ₗ[K] E)
    (hmod : ∀ (m : M) (k : ℕ), ∀ᶠ g : G in 𝓝 1, ∃ y : M, π ^ k • y = g • m - m) (x : K ⊗[R] M) :
    Continuous (fun g : G ↦ l (LinearMap.lTensor K (DistribSMul.toLinearMap R M g) x)) :=
  continuous_linearMap_lTensor_smul_of_isVonNBounded l
    ((l.restrictScalars R ∘ₗ TensorProduct.mk R K M 1).isVonNBounded_range_of_finite hR)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ) hmod x

end Normed

end LinearMap
