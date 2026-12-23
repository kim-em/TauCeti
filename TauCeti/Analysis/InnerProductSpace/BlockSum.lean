/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Data.Set.Card
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary-orbit estimates for orthogonal block sums

The orthogonal block sum of a $`\Bbbk`-linear map $`A` from $`E_1` to $`F_1` and a $`\Bbbk`-linear
map $`B` from $`E_2` to $`F_2` is Mathlib's {name}`LinearMap.withLpMap` with exponent $`2` applied
to {name}`LinearMap.prodMap` of $`A` and $`B`, acting componentwise on the Hilbert $`L^2` products.
No separate block-sum construction is needed.

Two-sided unitary orbits and their convex hulls are stable under block sums. Consequently,
Ky Fan domination on each block implies domination of the block sum, both for Ky Fan sums
and for every rectangular unitarily invariant seminorm. These estimates combine independent
bounds on orthogonal pieces without increasing their constants.

The orbit and orbit-hull statements require neither finite dimension nor completeness.
Only the consequences using Fan dominance require finite-dimensional spaces.

On the spectral side, the adjoint and the Gram operator are formed blockwise, so the eigenspaces of
the Gram operator of $`A \oplus B` are products of those of $`A` and $`B`: every positive singular
value of $`A \oplus B` occurs as often as in $`A` and $`B` together. In particular the doubled block
$`A \oplus A` repeats each singular value of $`A` twice, and its Ky Fan sums are
$`K_{2k}(A \oplus A) = 2 K_k(A)`.

## Main results

* {forward}`LinearMap.prodMap_withLpMap_apply`: a block sum acts componentwise.
* {forward}`LinearMap.prodMap_withLpMap_mem_twoSidedUnitaryOrbitHull`: stability of orbit hulls.
* {forward}`LinearMap.kyFanSum_prodMap_withLpMap_le`: blockwise Ky Fan domination.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_prodMap_withLpMap_le`: the sharp block-sum
  comparison for all unitarily invariant seminorms.
* {forward}`LinearMap.adjoint_prodMap_withLpMap`:
  $`(A \oplus B)^\dagger = A^\dagger \oplus B^\dagger`.
* {forward}`LinearMap.finrank_eigenspace_prodMap_withLpMap`: the eigenspaces of $`T_1 \oplus T_2`
  have dimension $`\dim \ker(T_1 - \mu) + \dim \ker(T_2 - \mu)`.
* {forward}`LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap`: a value occurs among the
  singular values of $`A \oplus B` as often as among those of $`A` and $`B` together, counted by
  {name}`Set.ncard`; for a value $`s \le 0` both sides are $`0` (no negative value occurs, and $`0`
  occurs infinitely often).
* {forward}`LinearMap.singularValues_prodMap_withLpMap_self`:
  $`\sigma_i(A \oplus A) = \sigma_{\lfloor i/2\rfloor}(A)`.
* {forward}`LinearMap.kyFanSum_prodMap_withLpMap_self`: $`K_{2k}(A \oplus A) = 2 K_k(A)`.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997,
  Sections III.1 and IV.2.
-/

public section

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

namespace LinearMap

/-- A block sum acts componentwise: $`(f \oplus g) (u, v) = (f u, g v)`. -/
theorem prodMap_withLpMap_apply {R V₁ V₂ W₁ W₂ : Type*} [Semiring R] [AddCommGroup V₁]
    [Module R V₁] [AddCommGroup V₂] [Module R V₂] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] (p : ENNReal) (f : V₁ →ₗ[R] W₁) (g : V₂ →ₗ[R] W₂)
    (x : WithLp p (V₁ × V₂)) :
    (f.prodMap g).withLpMap p x = WithLp.toLp p (f x.fst, g x.snd) := by
  rw [coe_withLpMap, WithLp.map, prodMap_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

section Field

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]

open Module Module.End in
/-- The eigenspace of a block sum of endomorphisms is the product of the eigenspaces of the
blocks, so its dimension is the sum of their dimensions. -/
theorem finrank_eigenspace_prodMap_withLpMap (T₁ : V₁ →ₗ[K] V₁) (T₂ : V₂ →ₗ[K] V₂) (μ : K) :
    finrank K (eigenspace ((T₁.prodMap T₂).withLpMap 2) μ) =
      finrank K (eigenspace T₁ μ) + finrank K (eigenspace T₂ μ) := by
  let a := WithLp.linearEquiv 2 K (V₁ × V₂)
  have hinter : ∀ x, a (((T₁.prodMap T₂).withLpMap 2) x) = (T₁.prodMap T₂) (a x) := fun _ ↦ rfl
  have hmap : (eigenspace ((T₁.prodMap T₂).withLpMap 2) μ).map a.toLinearMap =
      (eigenspace T₁ μ).prod (eigenspace T₂ μ) := by
    rw [TauCeti.eigenspace_eq_comap_of_intertwine hinter μ, eigenspace_prodMap,
      Submodule.map_comap_eq_of_surjective a.surjective]
  rw [(a.ofSubmodules _ _ hmap).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]

end Field

/-- Block sums of points in two-sided unitary orbits lie in the orbit of the block sum. -/
theorem prodMap_withLpMap_mem_twoSidedUnitaryOrbit
    {A C : E₁ →ₗ[𝕜] F₁} {B D : E₂ →ₗ[𝕜] F₂}
    (hA : A ∈ C.twoSidedUnitaryOrbit) (hB : B ∈ D.twoSidedUnitaryOrbit) :
    (A.prodMap B).withLpMap 2 ∈ ((C.prodMap D).withLpMap 2).twoSidedUnitaryOrbit := by
  obtain ⟨U, V, rfl⟩ := mem_twoSidedUnitaryOrbit.mp hA
  obtain ⟨U', V', rfl⟩ := mem_twoSidedUnitaryOrbit.mp hB
  refine mem_twoSidedUnitaryOrbit.mpr
    ⟨U.withLpProdCongr 2 U', V.withLpProdCongr 2 V', ?_⟩
  ext x
  simp [LinearIsometryEquiv.withLpProdCongr_apply, WithLp.map, prodMap_apply]

/-- Convex unitary-orbit bounds on two blocks combine into the same bound on their
orthogonal block sum. -/
theorem prodMap_withLpMap_mem_twoSidedUnitaryOrbitHull
    {A C : E₁ →ₗ[𝕜] F₁} {B D : E₂ →ₗ[𝕜] F₂}
    (hA : A ∈ C.twoSidedUnitaryOrbitHull) (hB : B ∈ D.twoSidedUnitaryOrbitHull) :
    (A.prodMap B).withLpMap 2 ∈ ((C.prodMap D).withLpMap 2).twoSidedUnitaryOrbitHull := by
  -- Restrict scalars locally so that Mathlib's convex-hull product theorem applies.
  let := Module.compHom F₁ (algebraMap ℝ 𝕜)
  let := Module.compHom F₂ (algebraMap ℝ 𝕜)
  let : IsScalarTower ℝ 𝕜 F₁ := IsScalarTower.of_compHom ℝ 𝕜 F₁
  let : IsScalarTower ℝ 𝕜 F₂ := IsScalarTower.of_compHom ℝ 𝕜 F₂
  rw [twoSidedUnitaryOrbitHull_eq_convexHull] at hA hB ⊢
  let L := ((LinearEquiv.arrowCongr
    (WithLp.linearEquiv 2 𝕜 (E₁ × E₂)).symm
    (WithLp.linearEquiv 2 𝕜 (F₁ × F₂)).symm).toLinearMap.comp
      (prodMapLinear 𝕜 E₁ E₂ F₁ F₂ (S := 𝕜))).restrictScalars ℝ
  have hL (p : (E₁ →ₗ[𝕜] F₁) × (E₂ →ₗ[𝕜] F₂)) :
      L p = (p.1.prodMap p.2).withLpMap 2 := by
    ext x
    simp [L, WithLp.map, prodMap_apply]
  have hmem : L (A, B) ∈
      convexHull ℝ (L '' (C.twoSidedUnitaryOrbit ×ˢ D.twoSidedUnitaryOrbit)) := by
    rw [← L.image_convexHull]
    exact ⟨(A, B), mk_mem_convexHull_prod hA hB, rfl⟩
  rw [hL] at hmem
  refine convexHull_mono (fun Z hZ ↦ ?_) hmem
  obtain ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩ := hZ
  rw [hL]
  exact prodMap_withLpMap_mem_twoSidedUnitaryOrbit hX hY

section FiniteDimensional

variable [FiniteDimensional 𝕜 E₁] [FiniteDimensional 𝕜 E₂]
  [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]

/-- Ky Fan domination on each block implies Ky Fan domination on the orthogonal block sum. -/
theorem kyFanSum_prodMap_withLpMap_le
    {A C : E₁ →ₗ[𝕜] F₁} {B D : E₂ →ₗ[𝕜] F₂}
    (hA : ∀ k, A.kyFanSum k ≤ C.kyFanSum k) (hB : ∀ k, B.kyFanSum k ≤ D.kyFanSum k)
    (k : ℕ) :
    ((A.prodMap B).withLpMap 2).kyFanSum k ≤ ((C.prodMap D).withLpMap 2).kyFanSum k :=
  (mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le.mp
    (prodMap_withLpMap_mem_twoSidedUnitaryOrbitHull
      (mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le.mpr hA)
      (mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le.mpr hB))) k

/-- *Adjoint of a block sum.* $`(A \oplus B)^\dagger = A^\dagger \oplus B^\dagger`. -/
@[simp]
theorem adjoint_prodMap_withLpMap (A : E₁ →ₗ[𝕜] F₁) (B : E₂ →ₗ[𝕜] F₂) :
    adjoint ((A.prodMap B).withLpMap 2) = ((adjoint A).prodMap (adjoint B)).withLpMap 2 := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp [WithLp.map, prodMap_apply, WithLp.prod_inner_apply, adjoint_inner_left]

/-- A value {lean}`s` occurs among the singular values of $`A \oplus B` as often as among those of
{lean}`A` and of {lean}`B` together (counted by {name}`Set.ncard`, so $`0` when infinite, as for
$`s = 0`). -/
theorem ncard_ofPred_singularValues_prodMap_withLpMap (A : E₁ →ₗ[𝕜] F₁) (B : E₂ →ₗ[𝕜] F₂)
    {s : ℝ} :
    {i | ((A.prodMap B).withLpMap 2).singularValues i = s}.ncard =
      {i | A.singularValues i = s}.ncard + {i | B.singularValues i = s}.ncard := by
  rcases le_or_gt s 0 with hs | hs
  · rw [ncard_ofPred_singularValues_eq_zero_of_nonpos _ hs,
      ncard_ofPred_singularValues_eq_zero_of_nonpos _ hs,
      ncard_ofPred_singularValues_eq_zero_of_nonpos _ hs]
  rw [ncard_ofPred_singularValues_eq _ hs, ncard_ofPred_singularValues_eq _ hs,
    ncard_ofPred_singularValues_eq _ hs, adjoint_prodMap_withLpMap, ← withLpMap_comp,
    prodMap_comp, finrank_eigenspace_prodMap_withLpMap]

/-- *Singular values of a doubled block.* The singular values of $`A \oplus A` are those of
{lean}`A`, each repeated twice: $`\sigma_i(A \oplus A) = \sigma_{\lfloor i/2\rfloor}(A)`. -/
theorem singularValues_prodMap_withLpMap_self (A : E₁ →ₗ[𝕜] F₁) (i : ℕ) :
    ((A.prodMap A).withLpMap 2).singularValues i = A.singularValues (i / 2) := by
  -- The sequence `i ↦ σ_{⌊i/2⌋}(A)` lists every singular value of `A` twice; it vanishes from
  -- `2 * dim E₁` on.
  let d : ℕ →₀ ℝ :=
    Finsupp.ofSupportFinite (fun i ↦ A.singularValues (i / 2))
      ((Set.finite_Iio (2 * Module.finrank 𝕜 E₁)).subset fun i hi ↦ Set.mem_Iio.mpr <| by
        by_contra h
        exact hi (A.singularValues_of_finrank_le (by omega)))
  have hd (i : ℕ) : d i = A.singularValues (i / 2) := congrFun Finsupp.ofSupportFinite_coe i
  suffices ((A.prodMap A).withLpMap 2).singularValues = d by rw [this, hd]
  refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
    (fun i j hij ↦ by simpa only [hd] using A.singularValues_antitone (Nat.div_le_div_right hij))
    fun s _ ↦ ?_
  rw [ncard_ofPred_singularValues_prodMap_withLpMap A A, ← mul_two, ← Set.ncard_preimage_div]
  simp only [hd, Set.preimage_ofPred_eq]

/-- *Ky Fan sums of a doubled block.* $`K_{2k}(A \oplus A) = 2 K_k(A)`. -/
theorem kyFanSum_prodMap_withLpMap_self (A : E₁ →ₗ[𝕜] F₁) (k : ℕ) :
    ((A.prodMap A).withLpMap 2).kyFanSum (2 * k) = 2 * A.kyFanSum k := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- Splitting `2 * (k + 1)` as `2 * k + 1 + 1` exposes two steps of the Ky Fan recurrence, which
    -- add `σ_{2k}(A ⊕ A)` and `σ_{2k+1}(A ⊕ A)`; both indices halve to `k`, so each is `σₖ(A)`.
    have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    have hodd : (2 * k + 1) / 2 = k := by omega
    have heven : 2 * k / 2 = k := by omega
    rw [hidx, kyFanSum_succ, kyFanSum_succ, ih, singularValues_prodMap_withLpMap_self,
      singularValues_prodMap_withLpMap_self, hodd, heven, kyFanSum_succ]
    ring

end FiniteDimensional

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

/-- Blockwise Ky Fan estimates give the sharp comparison for every unitarily invariant
seminorm on the orthogonal block sums. -/
theorem map_prodMap_withLpMap_le
    [FiniteDimensional 𝕜 E₁] [FiniteDimensional 𝕜 E₂]
    [FiniteDimensional 𝕜 F₁] [FiniteDimensional 𝕜 F₂]
    (N : UnitarilyInvariantSeminorm 𝕜 (WithLp 2 (E₁ × E₂)) (WithLp 2 (F₁ × F₂)))
    {A C : E₁ →ₗ[𝕜] F₁} {B D : E₂ →ₗ[𝕜] F₂}
    (hA : ∀ k, A.kyFanSum k ≤ C.kyFanSum k) (hB : ∀ k, B.kyFanSum k ≤ D.kyFanSum k) :
    N ((A.prodMap B).withLpMap 2) ≤ N ((C.prodMap D).withLpMap 2) :=
  N.map_le_of_kyFanSum_le (LinearMap.kyFanSum_prodMap_withLpMap_le hA hB)

end TauCeti.UnitarilyInvariantSeminorm
