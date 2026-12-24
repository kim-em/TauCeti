/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite Parseval frames of sections

Let $`V` be a $`C^n` Riemannian vector bundle of finite rank over a finite-dimensional Hausdorff
manifold $`M`, and $`K` a compact subset of $`M`. This file shows that there are finitely many
compactly supported $`C^n` sections $`s_i` of $`V` forming a *Parseval frame* of every fibre over
$`K`: $`y = \sum_i \langle s_i(x), y\rangle\, s_i(x)` for all $`x \in K` and $`y \in V x`
({forward}`IsCompact.exists_sum_inner_smul_apply_eq`).

The sections are $`g_j e_{ja}`, where the $`e_{ja}` are orthonormal frames near points $`c_j`
({name}`TauCeti.exists_nhds_orthonormal_sections`) and the $`g_j` are smooth functions with compact
supports in their domains such that $`\sum_j g_j^2 = 1` on $`K`
({name}`IsCompact.exists_sum_sq_eq_one`). Then
$`\sum_j \sum_a \langle g_j e_{ja}, y\rangle\, g_j e_{ja} = \sum_j g_j^2 y = y`.

Such a frame turns operators between sections of bundles into finite matrices of scalar operators:
every section $`u` is the finite sum $`\sum_i \langle s_i, u\rangle\, s_i` over $`K`. Unlike frames
read off trivializations, its coefficients are the pairings with the frame sections themselves,
which is what makes it compatible with adjoints.

A bundle whose fibres are complex vector spaces with real inner products then has, over a compact
set $`K`, a finite Parseval frame for the complex pairings: finitely many compactly supported $`C^n`
sections $`s_k` with $`y = \sum_k \langle s_k(x), y\rangle_{\mathbb{C}} \cdot s_k(x)` for every
vector $`y` of every fibre over $`K`, where
$`\langle v, y\rangle_{\mathbb{C}} = \langle v, y\rangle - i \langle v, i y\rangle` is the
complex-linear extension of $`\langle v, \cdot\rangle`. These are the sections $`2^{-1/2} s_i`, by
{name}`TauCeti.sum_extendRCLike_innerₗ_smul_eq`. Every section $`u` supported in $`K` is then the
finite sum $`\sum_k \langle s_k, u\rangle_{\mathbb{C}} \cdot s_k` of the frame sections with $`C^n`
coefficients ({name}`ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset`); over a
compact manifold, taking $`K` to be the whole manifold, this reduces operators between bundles to
finitely many operators on complex-valued functions.

## Main results

* {forward}`IsCompact.exists_sum_inner_smul_apply_eq`: finite Parseval frames of sections over a
  compact set.
* {forward}`IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq`: finite Parseval frames for the
  complex pairings over a compact set.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- *Finite Parseval frames of sections.* Let {lean}`V` be a $`C^n` Riemannian vector bundle of
finite rank over a finite-dimensional Hausdorff manifold, and {lean}`K` a compact subset of the
base. There are finitely many compactly supported $`C^n` sections $`s_i` of {lean}`V` such that
$`y = \sum_i \langle s_i(x), y\rangle\, s_i(x)` for every $`x \in K` and every $`y \in V x`. -/
theorem IsCompact.exists_sum_inner_smul_apply_eq {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯), (∀ i, IsCompact (s i).tsupport) ∧
      ∀ x ∈ K, ∀ y : V x, ∑ i, ⟪s i x, y⟫ • s i x = y := by
  choose U hU _ e he using fun x : M ↦
    TauCeti.exists_nhds_orthonormal_sections (I := I) (n := n) (F := F) (V := V) x
  obtain ⟨ι, _, c, g, hg, hg1⟩ := hK.exists_sum_sq_eq_one I (U := U) fun x _ ↦ hU x
  -- The cut-off frames `gⱼ eⱼₐ`, indexed by `ι × Fin (finrank ℝ F)` and then by `Fin N`.
  set g' : ι → C^n⟮I, M; ℝ⟯ := fun j ↦ ⟨g j, (g j).contMDiff.of_le ENat.LEInfty.out⟩
  set t : ι × Fin (Module.finrank ℝ F) → Cₛ^n⟮I; F, V⟯ := fun p ↦ g' p.1 • e (c p.1) p.2
  set σ := Fintype.equivFin (ι × Fin (Module.finrank ℝ F))
  refine ⟨_, t ∘ σ.symm, fun i ↦ ?_, fun x hx y ↦ ?_⟩
  · exact (hg (σ.symm i).1).1.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset _ _).trans inter_subset_left)
  -- Each `j` contributes `gⱼ(x)² y`: where `gⱼ(x) ≠ 0`, `x` lies in the domain of the orthonormal
  -- frame `eⱼ`.
  have key (j : ι) : ∑ a, ⟪t (j, a) x, y⟫ • t (j, a) x = (g j x ^ 2) • y := by
    by_cases hj : g j x = 0
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (by simp [hj])
      rw [ContMDiffSection.smul_apply]
      simp [g', hj]
    obtain ⟨hon, hsp⟩ := he (c j) x ((hg j).2 (subset_tsupport _ hj))
    conv_rhs => rw [← (OrthonormalBasis.mk hon hsp).sum_repr' y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContMDiffSection.smul_apply]
    simp only [g', ContMDiffMap.coeFn_mk, inner_smul_left, OrthonormalBasis.coe_mk,
      RCLike.conj_to_real, smul_smul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [σ.symm.sum_comp (fun p ↦ ⟪t p x, y⟫ • t p x), Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.sum_smul, hg1 x hx, one_smul]

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- *Finite Parseval frames for the complex pairings over a compact set.* Let {lean}`V` be a $`C^n`
vector bundle of finite rank over a finite-dimensional Hausdorff manifold {lean}`M`, whose fibres
are complex vector spaces and carry real inner products forming a $`C^n` Riemannian bundle, and let
{lean}`K` be a compact subset of {lean}`M`. There are finitely many compactly supported $`C^n`
sections $`s_k` of {lean}`V` such that every vector $`y` of every fibre $`V x` over {lean}`K` is

$`y = \sum_k \langle s_k(x), y\rangle_{\mathbb{C}} \cdot s_k(x)`,

for the complex-linear extensions
$`\langle v, y\rangle_{\mathbb{C}} = \langle v, y\rangle - i \langle v, i y\rangle` of
$`\langle v, \cdot\rangle`. -/
theorem IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯), (∀ k, IsCompact (s k).tsupport) ∧
      ∀ x ∈ K, ∀ y : V x,
        ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y := by
  -- The sections `2^{-1/2} sᵢ` for a real Parseval frame `(sᵢ)` of the fibres over `K`.
  obtain ⟨N, s, hsc, hs⟩ := hK.exists_sum_inner_smul_apply_eq (I := I) (n := n) (F := F) (V := V)
  refine ⟨N, fun k ↦ Real.sqrt 2⁻¹ • s k, fun k ↦ (hsc k).of_isClosed_subset
    (ContMDiffSection.isClosed_tsupport _) (ContMDiffSection.tsupport_smul_subset _ _),
    fun x hx y ↦ ?_⟩
  have h2 : ((Real.sqrt 2⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have key (k : Fin N) : Module.Dual.extendRCLike (𝕜 := ℂ)
      (innerₗ _ ((Real.sqrt 2⁻¹ • s k) x)) y • (Real.sqrt 2⁻¹ • s k) x =
        (2⁻¹ : ℂ) • (Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x) := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, TauCeti.extendRCLike_innerₗ_apply,
      TauCeti.extendRCLike_innerₗ_apply, real_inner_smul_left, real_inner_smul_left,
      RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt 2⁻¹) (s k x), smul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination ((⟪s k x, y⟫ : ℂ) - Complex.I * (⟪s k x, Complex.I • y⟫ : ℂ)) * h2
  rw [Finset.sum_congr rfl fun k _ ↦ key k, ← Finset.smul_sum,
    TauCeti.sum_extendRCLike_innerₗ_smul_eq (hs x hx), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end Complex
