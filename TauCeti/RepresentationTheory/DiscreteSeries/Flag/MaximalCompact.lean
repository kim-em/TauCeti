/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Density
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Integral
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Blocks
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of densities over the maximal compact subgroup $`K_{\varepsilon}`

Let $`\varepsilon : \iota \to \mathbb{Z}^x` be a sign vector, $`K_{\varepsilon}` the maximal compact
subgroup of $`U(\varepsilon)` and $`K_{\mathbb{C}}` the group of invertible matrices that are block
diagonal for $`\varepsilon`. For an injective $`l : \iota \to \mathbb{Z}`, let $`F` be a continuous
function on $`K_{\mathbb{C}}` with
$`F(yb) = \left|\prod_i b_{ii}^{(-2\rho_c)_i}\right|^2 \cdot F(y)` for $`y, b \in K_{\mathbb{C}}`
with $`b` triangular for $`-l`, where
$`2\rho_c = \operatorname{twoRhoOn}(l, \varepsilon \cdot = \varepsilon \cdot)` is the sum of the
compact roots positive for $`l`. Then
$`\int_{K_{\varepsilon}} F(xk)\,dk = \int_{K_{\varepsilon}} F(k)\,dk` for every
$`x \in K_{\mathbb{C}}`.

Let $`p` and $`q` be the numbers of indices of sign $`1` and $`-1`. Since
$`K_{\varepsilon} \simeq U(p) \times U(q)` and $`-2\rho_c` is, on each block, the weight $`2\rho` of
the restriction of $`-l`, the function $`F` is a density on flags in each block when the other block
is fixed, and the statement follows from the one for a single unitary group and Fubini's theorem.

## Main results

* {forward}`TauCeti.DiscreteSeries.integral_haarProb_maxCompact_mul_left_eq_self`: for such an $`F`
  and $`x \in K_{\mathbb{C}}`,
  $`\int_{K_{\varepsilon}} F(xk)\,dk = \int_{K_{\varepsilon}} F(k)\,dk`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean][FlagDensities]: the
theorem from the source's theorem New.integral\_haarK\_mul\_left\_of\_density, and the private
lemmas from the source's lemma that sign blocks lie in the block diagonal algebra, the source's
lemma that every block diagonal matrix is of sign block form, the source's Borel measurability lemma
for sign blocks, the source's lemma on the diagonal character of sign blocks and the source's
continuity lemma for sign blocks. Here the functions have values in a real normed space.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FlagDensities]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open MeasureTheory Matrix TauCeti.Fock

namespace TauCeti.DiscreteSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

variable (ε) in
/-- The invertible block diagonal matrix $`\operatorname{diag}(a, b)` for {lean}`ε`. -/
private def blockGL : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ →* GL ι ℂ :=
  ((Equiv.sumCompl (ε · = 1)).reindexGL ℂ).toMonoidHom.comp fromBlocksGL

private theorem coe_blockGL (a : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ) :
    (blockGL ε a : Matrix ι ι ℂ) = reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1))
      (fromBlocks a.1 0 0 a.2) := by
  simp [blockGL]

private theorem continuous_blockGL : Continuous (blockGL ε) :=
  Equiv.continuous_reindexGL.comp continuous_fromBlocksGL

private theorem blockGL_mem (a : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ) :
    (blockGL ε a : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
  mem_blockDiagonalSubalgebra_iff_exists_fromBlocks.2 ⟨_, _, (coe_blockGL a).symm⟩

private theorem exists_blockGL_eq {x : GL ι ℂ}
    (hx : (x : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε) : ∃ a, blockGL ε a = x := by
  obtain ⟨a, b, hab⟩ := mem_blockDiagonalSubalgebra_iff_exists_fromBlocks.1 hx
  obtain ⟨⟨y, rfl⟩, ⟨z, rfl⟩⟩ : IsUnit a ∧ IsUnit b := by simpa [← hab] using x.isUnit
  exact ⟨(y, z), Units.ext ((coe_blockGL _).trans hab)⟩

private theorem blockGL_mem_blockTriangularGroup {o : ι → ℤ}
    {b : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ}
    (h1 : b.1 ∈ blockTriangularGroup ℂ fun i : {i // ε i = 1} ↦ o i)
    (h2 : b.2 ∈ blockTriangularGroup ℂ fun i : {i // ¬ε i = 1} ↦ o i) :
    blockGL ε b ∈ blockTriangularGroup ℂ o := by
  rw [mem_blockTriangularGroup_iff, coe_blockGL, blockTriangular_reindex_iff]
  rintro (i | i) (j | j) h
  exacts [mem_blockTriangularGroup_iff.1 h1 h, rfl, rfl, mem_blockTriangularGroup_iff.1 h2 h]

/-- For the order {lean}`o`, the character $`\prod_i b_{ii}^{(2\rho_c)_i}` of
$`\operatorname{diag}(b_1, b_2)` is the product of the characters $`\prod_i b_{ii}^{(2\rho)_i}` of
the two blocks. -/
private theorem diagChar_blockGL (o : ι → ℤ) (b : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ) :
    diagChar (twoRhoOn o fun i j ↦ ε i = ε j) (blockGL ε b : Matrix ι ι ℂ) =
      diagChar (twoRhoOn (fun i : {i // ε i = 1} ↦ o i) fun _ _ ↦ True) (b.1 : Matrix _ _ ℂ) *
        diagChar (twoRhoOn (fun i : {i // ¬ε i = 1} ↦ o i) fun _ _ ↦ True)
          (b.2 : Matrix _ _ ℂ) := by
  have e1 (i : {i // ε i = 1}) := twoRhoOn_subtype o (r := fun i j ↦ ε i = ε j) i
    fun b ↦ by rw [i.property, eq_comm]
  have e2 (i : {i // ¬ε i = 1}) := twoRhoOn_subtype o (r := fun i j ↦ ε i = ε j) i
    fun b ↦ by
      rcases Int.units_eq_one_or (ε b) with h | h <;>
        simp [(Int.units_eq_one_or _).resolve_left i.property, h]
  rw [coe_blockGL]
  simp only [diagChar_def, e1, e2]
  simp [← (Equiv.sumCompl (ε · = 1)).prod_comp, Fintype.prod_sum_type]

variable {o : ι → ℤ} {F : Matrix ι ι ℂ → E}

/-- The transformation rule of a density on the block diagonal matrices, in terms of the blocks. -/
private theorem apply_blockGL_mul
    (hF : ∀ y b : GL ι ℂ, (y : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε →
      (b : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε → b ∈ blockTriangularGroup ℂ o →
      F (y * b) = ‖diagChar (twoRhoOn o fun i j ↦ ε i = ε j) (b : Matrix ι ι ℂ)‖ ^ 2 • F y)
    (a : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ)
    {b : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ}
    (h1 : b.1 ∈ blockTriangularGroup ℂ fun i : {i // ε i = 1} ↦ o i)
    (h2 : b.2 ∈ blockTriangularGroup ℂ fun i : {i // ¬ε i = 1} ↦ o i) :
    F (blockGL ε (a * b)) =
      ‖diagChar (twoRhoOn (fun i : {i // ε i = 1} ↦ o i) fun _ _ ↦ True) (b.1 : Matrix _ _ ℂ) *
        diagChar (twoRhoOn (fun i : {i // ¬ε i = 1} ↦ o i) fun _ _ ↦ True)
          (b.2 : Matrix _ _ ℂ)‖ ^ 2 • F (blockGL ε a) := by
  rw [map_mul, Units.val_mul, hF _ _ (blockGL_mem a) (blockGL_mem b)
    (blockGL_mem_blockTriangularGroup h1 h2), diagChar_blockGL]

omit [NormedSpace ℝ E] in
private theorem continuous_comp_blockGL
    (hFc : ContinuousOn F {y | y ∈ blockDiagonalSubalgebra ε ∧ IsUnit y}) :
    Continuous fun a ↦ F (blockGL ε a) :=
  hFc.comp_continuous (Units.continuous_val.comp continuous_blockGL) fun a ↦
    ⟨blockGL_mem a, (blockGL ε a).isUnit⟩

/-- Fubini's theorem for $`k \mapsto F(\operatorname{diag}(y, z) k)` on $`K_{\varepsilon}`. -/
private theorem integral_blockGL_mul
    (hFc : ContinuousOn F {y | y ∈ blockDiagonalSubalgebra ε ∧ IsUnit y})
    (a : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ) :
    ∫ k : maxCompact ε, F ((blockGL ε a : Matrix ι ι ℂ) * (k : GL ι ℂ)) ∂haarProb (maxCompact ε) =
      ∫ u : Matrix.unitaryGroup {i // ε i = 1} ℂ, ∫ v : Matrix.unitaryGroup {i // ¬ε i = 1} ℂ,
        F (blockGL ε (a.1 * Unitary.toUnits u, a.2 * Unitary.toUnits v))
          ∂haarProb _ ∂haarProb _ := by
  rw [integral_haarProb_maxCompact]
  · simp [coe_blockGL, submatrix_mul_equiv, fromBlocks_multiply]
  · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact hFc.comp_continuous
      (f := fun k : maxCompact ε ↦ ((blockGL ε a * k : GL ι ℂ) : Matrix ι ι ℂ))
      (Units.continuous_val.comp (continuous_const.mul continuous_subtypeVal)) fun k ↦
      ⟨mul_mem (blockGL_mem a)
        (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).2,
        Units.isUnit _⟩

/-- *Invariance of integrals of densities over $`K_{\varepsilon}`.* Let {lean}`l` be injective and
{lean}`F` a function with values in a real normed space, continuous on the invertible matrices that
are block diagonal for {lean}`ε`, with
$`F(yb) = \left|\prod_i b_{ii}^{(-2\rho_c)_i}\right|^2 \cdot F(y)` for such $`y` and $`b` with $`b`
triangular for $`-l`, where
$`2\rho_c = \operatorname{twoRhoOn}(l, \varepsilon \cdot = \varepsilon \cdot)`. Then
$`\int_{K_{\varepsilon}} F(xk)\,dk = \int_{K_{\varepsilon}} F(k)\,dk` for every invertible block
diagonal {lean}`x`. -/
theorem integral_haarProb_maxCompact_mul_left_eq_self {l : ι → ℤ} (hl : l.Injective)
    (hFc : ContinuousOn F {y | y ∈ blockDiagonalSubalgebra ε ∧ IsUnit y})
    (hF : ∀ y b : GL ι ℂ, (y : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε →
      (b : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε → b ∈ blockTriangularGroup ℂ (-l) →
      F (y * b) = ‖diagChar (-twoRhoOn l fun i j ↦ ε i = ε j) (b : Matrix ι ι ℂ)‖ ^ 2 • F y)
    {x : GL ι ℂ} (hx : (x : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε) :
    ∫ k : maxCompact ε, F ((x : Matrix ι ι ℂ) * (k : GL ι ℂ)) ∂haarProb (maxCompact ε) =
      ∫ k : maxCompact ε, F (k : GL ι ℂ) ∂haarProb (maxCompact ε) := by
  have hρ : -twoRhoOn l (fun i j ↦ ε i = ε j) = twoRhoOn (-l) fun i j ↦ ε i = ε j :=
    funext fun i ↦ (twoRhoOn_neg l _ i).symm
  rw [hρ] at hF
  have ho : Function.Injective (-l) := neg_injective.comp hl
  have hc := continuous_comp_blockGL hFc
  have hP (y z) : ∫ u : Matrix.unitaryGroup {i // ε i = 1} ℂ,
      F (blockGL ε (y * Unitary.toUnits u, z)) ∂haarProb _ =
        ∫ u : Matrix.unitaryGroup {i // ε i = 1} ℂ, F (blockGL ε (Unitary.toUnits u, z))
          ∂haarProb _ := by
    have h : IsFlagDensity (fun i : {i // ε i = 1} ↦ (-l) i) fun s ↦ F (reindex
        (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks s 0 0 z)) :=
      isFlagDensity_def.2 ⟨ho.comp Subtype.val_injective, fun y b hb ↦ by
        simpa [coe_blockGL, diagChar_one] using
          apply_blockGL_mul hF (y, z) (b := (b, 1)) hb (one_mem _)⟩
    simpa [coe_blockGL] using h.integral_haarProb_mul_left_eq_self
      (by simpa [coe_blockGL, Function.comp_def] using
        hc.comp (continuous_id.prodMk continuous_const)) y
  have hQ (y z) : ∫ v : Matrix.unitaryGroup {i // ¬ε i = 1} ℂ,
      F (blockGL ε (y, z * Unitary.toUnits v)) ∂haarProb _ =
        ∫ v : Matrix.unitaryGroup {i // ¬ε i = 1} ℂ, F (blockGL ε (y, Unitary.toUnits v))
          ∂haarProb _ := by
    have h : IsFlagDensity (fun i : {i // ¬ε i = 1} ↦ (-l) i) fun s ↦ F (reindex
        (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks y 0 0 s)) :=
      isFlagDensity_def.2 ⟨ho.comp Subtype.val_injective, fun z' b hb ↦ by
        simpa [coe_blockGL, diagChar_one] using
          apply_blockGL_mul hF (y, z') (b := (1, b)) (one_mem _) hb⟩
    simpa [coe_blockGL] using h.integral_haarProb_mul_left_eq_self
      (by simpa [coe_blockGL, Function.comp_def] using
        hc.comp (continuous_const.prodMk continuous_id)) z
  -- the order of integration over the two blocks can be exchanged
  have hswap (y) := integral_integral_swap
    (μ := haarProb (Matrix.unitaryGroup {i // ε i = 1} ℂ))
    (ν := haarProb (Matrix.unitaryGroup {i // ¬ε i = 1} ℂ))
    (f := fun u v ↦ F (blockGL ε (y * Unitary.toUnits u, Unitary.toUnits v)))
    (Continuous.integrable_of_hasCompactSupport
      (hc.comp ((continuous_const.mul (Unitary.continuous_toUnits.comp continuous_fst)).prodMk
        (Unitary.continuous_toUnits.comp continuous_snd))) (HasCompactSupport.of_compactSpace _))
  obtain ⟨⟨y, z⟩, rfl⟩ := exists_blockGL_eq hx
  have hone := integral_blockGL_mul hFc 1
  have hswap1 := hswap 1
  simp only [map_one, Prod.fst_one, Prod.snd_one, Units.val_one, one_mul] at hone hswap1
  rw [integral_blockGL_mul hFc, hone, hswap1]
  simp only [hQ, hswap, hP]

end TauCeti.DiscreteSeries
