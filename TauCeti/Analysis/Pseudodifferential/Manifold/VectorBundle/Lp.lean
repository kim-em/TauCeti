/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Lp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import Mathlib.Analysis.Normed.Operator.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` boundedness of pseudodifferential operators of order at most $`0` between vector bundles

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a measure on $`M`, finite on
compact sets, with a smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), and $`E`,
$`F` smooth complex vector bundles of finite rank over $`M` whose fibres carry norms varying
continuously ({name}`TauCeti.ContinuousFiberNorm`). This file shows that every classical
pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order $`m \le 0`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`) is bounded for the $`L^p` norms of
sections, $`\|u\|_{L^p(E, \mu)} = \|x \mapsto \|u x\|\|_{L^p(\mu)}`, for every $`1 < p < \infty`:
there is a constant $`C` with

$`\|P u\|_{L^p(F, \mu)} \le C \|u\|_{L^p(E, \mu)}`

for every smooth section $`u` of $`E`
({forward}`TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators`). This is
the bundle form of {name}`TauCeti.exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators`,
for operators on functions.

Since the smooth sections are dense in $`L^p(E, \mu)` for $`p < \infty`
({name}`ContMDiffSection.denseRange_toLp`), $`P` then extends by continuity to a bounded operator
$`L^p(E, \mu) \to L^p(F, \mu)` ({forward}`TauCeti.sectionLpExtension`) when the fibres of $`F` carry
Hermitian inner products, which make $`L^p(F, \mu)` complete. It agrees with $`P` on smooth sections
({forward}`TauCeti.sectionLpExtension_toLp`), and it is the only continuous linear map doing so
({forward}`TauCeti.eq_sectionLpExtension`).

## The argument

The estimate reduces to the scalar one through the matrix entries of $`P`
({name}`TauCeti.sectionEntry`), which are classical pseudodifferential operators of order $`m` on
the complex-valued functions. Over the compact manifold, finitely many cut-off frames expand every
smooth section of $`E` and of $`F`
({name}`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`): with
trivializations $`t_i`, functions $`\rho_i`, $`\psi_i` supported in their base sets and a basis
$`(b_k)` of the model fibre, $`u = \sum_i \sum_k f_{ik} \cdot \psi_i\, t_i^{-1}(b_k)` for the
cut-off frame coefficients $`f_{ik} = \rho_i(b_k)\cdot(t_i(u))`, and likewise
$`P(u) = \sum_j \sum_l \rho'_j\, c_l^*(t'_j(P(u))) \cdot \psi'_j\, {t'_j}^{-1}(c_l)` for $`F`. By
linearity, the coefficient $`\rho'_j(c_l)\cdot(t'_j(P(u)))` is the sum over $`i` and $`k` of the
entries of $`P` applied to the $`f_{ik}`. The frame sections $`\psi'_j\, {t'_j}^{-1}(c_l)` have
bounded fibre norm on the compact manifold, so pointwise $`\|P u x\|` is at most a constant times
the sum of the moduli of these entries at $`x`. Each entry is bounded on $`L^p(\mu)`, and the
$`L^p(\mu)` norm of the coefficient $`f_{ik}` is bounded by a constant times that of
$`x \mapsto \|u x\|`, since over the compact support of $`\rho_i`, inside the base set of $`t_i`,
the fibre norms and the norm of the model fibre are uniformly comparable
({name}`Bundle.Trivialization.exists_eLpNorm_cutoffFrameCoeff_le`).

## Main results

* {forward}`TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators`: on a
  compact manifold, a classical pseudodifferential operator of order at most $`0` between bundles is
  bounded on $`L^p`, $`1 < p < \infty`, on smooth sections.
* {forward}`TauCeti.sectionLpExtension`: the extension of an operator between the smooth sections to
  $`L^p(E, \mu) \to L^p(F, \mu)` by continuity, with {forward}`TauCeti.sectionLpExtension_toLp` and
  the uniqueness {forward}`TauCeti.eq_sectionLpExtension` for operators of order at most $`0`.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §3 and §8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ENNReal NNReal ContDiff Manifold

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {p : ℝ≥0∞} {μ : Measure M} {m : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

section Estimate

variable {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- *Pseudodifferential operators of order at most $`0` between bundles are bounded on $`L^p`.* Let
{lean}`M` be a compact manifold modelled on $`\mathbb{R}^n`, {lean}`μ` a measure on {lean}`M`,
finite on compact sets, with a smooth positive density, and {lean}`E`, {lean}`F` smooth complex
vector bundles of finite rank with continuous fibre norms. For every classical pseudodifferential
operator $`P : \Gamma(E) \to \Gamma(F)` of order $`m \le 0` and every $`1 < p < \infty` there is a
constant $`C` with $`\|P u\|_{L^p(F, \mu)} \le C \|u\|_{L^p(E, \mu)}` for every smooth section $`u`
of {lean}`E`, the $`L^p` norms being those of the fibre norms. -/
theorem exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      eLpNorm (fun x ↦ ‖P u x‖) p μ ≤ C * eLpNorm (fun x ↦ ‖u x‖) p μ := by
  -- Cut-off frames expanding every section `u` of `E` as `∑ᵢ ∑ₖ fᵢₖ(u) · ψᵢ tᵢ⁻¹ b_k`, and frame
  -- coefficients of `F` controlling the `Lᵖ` norm of every section of `F`.
  set b := Module.finBasis ℂ V
  obtain ⟨ι, _, c, ρ, ψ, hρ, hψ, hE⟩ :=
    isCompact_univ.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) b
  obtain ⟨ι', _, c', ρ', hρ', B, hF⟩ :=
    exists_eLpNorm_le_sum_eLpNorm_cutoffFrameCoeff (n := n) (V := W) (E := F) hp.le μ
  set b' := Module.finBasis ℂ W
  set f : ι × Fin (Module.finrank ℂ V) → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    (trivializationAt V E (c ik.1)).cutoffFrameCoeff (ρ ik.1) (hρ ik.1)
      (b.coord ik.2).toContinuousLinearMap
  -- The matrix entries of `P` between these frames are bounded on `Lᵖ(μ)`, and the frame
  -- coefficients `fᵢₖ(u)` are bounded by the fibre norm of `u`.
  set A : ι' → Fin (Module.finrank ℂ W) → ι × Fin (Module.finrank ℂ V) →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun j l ik ↦
    sectionEntry (trivializationAt V E (c ik.1)) (ψ ik.1) (hψ ik.1) (b ik.2)
      (trivializationAt W F (c' j)) (ρ' j) (hρ' j) (b'.coord l).toContinuousLinearMap P
  choose C hC using fun j l ik ↦ exists_eLpNorm_le_of_mem_classicalPseudodifferentialOperators hμ
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 _ _ _ _ _ _ _ _ :
      A j l ik ∈ classicalPseudodifferentialOperators m) hm hp hp_top
  choose D hD using fun ik : ι × Fin (Module.finrank ℂ V) ↦
    (trivializationAt V E (c ik.1)).exists_eLpNorm_cutoffFrameCoeff_le (ρ ik.1) (hρ ik.1)
      (HasCompactSupport.of_compactSpace _) (b.coord ik.2).toContinuousLinearMap p μ
  refine ⟨∑ j, ∑ l, ∑ ik, B j l * C j l ik * D ik, fun u ↦ ?_⟩
  -- The frame coefficients of `P u` are sums of entries of `P` applied to the `fᵢₖ(u)`.
  have hu : u = ∑ i, ∑ k, f (i, k) u •
      (trivializationAt V E (c i)).cutoffFrameSection (ψ i) (hψ i) (b k) :=
    ContMDiffSection.ext fun x ↦ (hE u x (mem_univ x)).symm
  have hcoeff (j : ι') (l : Fin (Module.finrank ℂ W)) :
      (trivializationAt W F (c' j)).cutoffFrameCoeff (ρ' j) (hρ' j)
        (b'.coord l).toContinuousLinearMap (P u) = ∑ ik, A j l ik (f ik u) := by
    conv_lhs => rw [hu]
    simp only [map_sum, Fintype.sum_prod_type, A, sectionEntry_apply_eq_cutoffFrameCoeff]
  calc eLpNorm (fun x ↦ ‖P u x‖) p μ
      ≤ ∑ j, ∑ l, B j l * eLpNorm (∑ ik, A j l ik (f ik u)) p μ := by
        simpa only [hcoeff, ContMDiffMap.coe_sum] using hF (P u)
    _ ≤ ∑ j, ∑ l, B j l * ∑ ik, C j l ik * (D ik * eLpNorm (fun x ↦ ‖u x‖) p μ) := by
        gcongr with j _ l
        refine (eLpNorm_sum_le hp.le).trans (Finset.sum_le_sum fun ik _ ↦ ?_)
        exact (hC j l ik (f ik u)).trans (by gcongr; exact hD ik u)
    _ = _ := by
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

end Estimate

/-! ### The extension to $`L^p` sections -/

section Extension

variable [SecondCountableTopology M] [Fact (1 ≤ p)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

variable (p μ) in
/-- The *extension of an operator* {lean}`P` from the smooth sections of {lean}`E` to those of
{lean}`F` to a continuous linear map $`L^p(E, \mu) \to L^p(F, \mu)`, by continuity from the classes
of smooth sections ({name}`ContMDiffSection.toLp`), which are dense for $`p < \infty`. The fibres of
{lean}`F` carry Hermitian inner products, which make $`L^p(F, \mu)` complete. For a classical
pseudodifferential operator of order at most $`0` and $`1 < p < \infty` it agrees with {lean}`P` on
smooth sections ({forward}`TauCeti.sectionLpExtension_toLp`); for an operator without such an $`L^p`
estimate it is a junk value. -/
def sectionLpExtension [IsFiniteMeasure μ]
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ :=
  (ContMDiffSection.toLp p μ ∘ₗ P).extendOfNorm (ContMDiffSection.toLp p μ)

omit [Fact (1 ≤ p)] in
/-- The estimate of
{name}`TauCeti.exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators` for the norms
of $`L^p(E, \mu)` and $`L^p(F, \mu)`. -/
private theorem exists_norm_toLp_le [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u, ‖(ContMDiffSection.toLp p μ ∘ₗ P) u‖ ≤ C * ‖ContMDiffSection.toLp p μ u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_le_of_mem_sectionClassicalPseudodifferentialOperators hμ hP hm hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  have hu : eLpNorm (fun x ↦ ‖u x‖) p μ ≠ ⊤ :=
    (ContMDiffSection.memLp_norm_of_mem_compactlySupported (I := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞) (s := u) (by simp)).eLpNorm_ne_top
  rw [LinearMap.comp_apply, ContMDiffSection.norm_toLp, ContMDiffSection.norm_toLp,
    ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (by finiteness) (hC u)

/-- *$`L^p` extensions of pseudodifferential operators of order at most $`0`.* On a compact
manifold, the extension $`L^p(E, \mu) \to L^p(F, \mu)` of a classical pseudodifferential operator
{lean}`P` of order $`m \le 0`, for $`1 < p < \infty`, agrees with {lean}`P` on the classes of smooth
sections. -/
theorem sectionLpExtension_toLp [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionLpExtension p μ P (ContMDiffSection.toLp p μ u) = ContMDiffSection.toLp p μ (P u) :=
  LinearMap.extendOfNorm_eq (ContMDiffSection.denseRange_toLp p μ hp_top)
    (exists_norm_toLp_le hμ hP hm hp hp_top) u

/-- *Uniqueness of the $`L^p` extension.* On a compact manifold, a continuous linear map
$`L^p(E, \mu) \to L^p(F, \mu)` which agrees with a classical pseudodifferential operator {lean}`P`
of order $`m \le 0` on the classes of smooth sections, for $`1 < p < \infty`, is the extension of
{lean}`P`. -/
theorem eq_sectionLpExtension [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ 0) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (T : LpSection ℂ V E p μ →L[ℂ] LpSection ℂ W F p μ)
    (hT : ∀ u, T (ContMDiffSection.toLp p μ u) = ContMDiffSection.toLp p μ (P u)) :
    T = sectionLpExtension p μ P := by
  obtain ⟨C, hC⟩ := exists_norm_toLp_le hμ hP hm hp hp_top
  exact (LinearMap.extendOfNorm_unique (ContMDiffSection.denseRange_toLp p μ hp_top) C hC T
    (LinearMap.ext hT)).symm

end Extension

end TauCeti
