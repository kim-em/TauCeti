/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Action
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Averaging classical pseudodifferential operators between bundles over a compact group

Let $`M` be a compact manifold of positive dimension modelled on $`\mathbb{R}^n`, $`E` and $`F`
smooth complex vector bundles of finite rank over $`M`, and let a compact boundaryless manifold $`G`
with a group structure, for instance a compact Lie group, act on $`M` by diffeomorphisms $`\rho g`,
with $`(g, x) \mapsto (\rho g)^{-1} x` smooth on $`G \times M`. Let
$`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` and $`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` be
continuous linear fibre maps which, read in trivializations, are smooth jointly in $`g` and the base
point. They move an operator $`P : \Gamma(E) \to \Gamma(F)` to

$`(g \cdot P) s (x) = \Phi_g(x) (P (\sigma_g s) ((\rho g)^{-1} x))`,

where $`\sigma_g s` is the section with $`(\sigma_g s) ((\rho g)^{-1} y) = \Psi_g(y) (s y)`. For a
smooth action of $`G` on $`E` and $`F` by linear maps of the fibres covering $`\rho`, $`\Phi_g` is
the action of $`g` on $`F` and $`\Psi_g` that of $`g^{-1}` on $`E`, so that
$`g \cdot P = g \circ P \circ g^{-1}`, and for the normalized Haar measure $`\nu` the average
$`\int g \cdot P \, d\nu(g)` is the Haar average of $`P`.

* {forward}`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`:
  *the average of a classical pseudodifferential operator of order $`m` between bundles is a
  classical pseudodifferential operator of order $`m`*: there is such an operator $`Q` with
  $`\varphi(Q(s)(x)) = \int \varphi((g \cdot P)(s)(x)) \, d\nu(g)` for every smooth section $`s` and
  every continuous linear functional $`\varphi` on $`F_x`, the integrand being integrable. The
  fibres of $`F` carry no norm, so the average is read weakly; it determines $`Q`, since such
  functionals separate the points of a fibre.

This is the bundle form of
{name}`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`
for operators on functions, and the classical counterpart of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage")}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`
for operators of order $`-\infty`. It is the statement about orders behind making an operator
between bundles equivariant by averaging it over a compact group; the principal symbol of the
average is not computed here.

## The argument

Choose finitely many trivializations $`t_k` of $`F`, smooth functions $`g_k` supported in their base
sets with $`\sum_k g_k^2 = 1` ({name}`IsCompact.exists_sum_sq_eq_one_trivializationAt`), and a basis
$`(b_j)` of the model fibre; likewise for $`E`. Every section $`h` of $`F` is
$`\sum_{k,j} g_k b_j^*(t_k h) \cdot g_k t_k^{-1} b_j`
({name}`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`), and every vector of a
fibre has the same expansion
({name}`Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply`). Expand the
output of $`g \cdot P` in the frames of $`F` at $`x`, its input $`\sigma_g s` in the frames of $`E`,
and $`P` applied to a frame section of $`E` in the frames of $`F` at $`(\rho g)^{-1} x`. Then every
frame coefficient of $`(g \cdot P) s` at $`x` is a finite sum of terms

$`c(g, x) \, ((\rho g)_* A) (D(g, \cdot) u) (x)`,

where $`A` is a matrix entry of $`P` ({name}`TauCeti.sectionEntry`), a classical scalar operator of
order $`m`, $`u` is a frame coefficient of $`s`, and the weights $`c` and $`D` are frame
coefficients of $`\Phi_g` and $`\Psi_g` multiplied by cutoffs ({name}`TauCeti.movedCutoffFrameCoeff`
and {name}`TauCeti.movedCutoffFrameCoord`), smooth jointly in $`g` and the base point. In the
namespace TauCeti, the weighted Haar average of each such term is a classical scalar operator of
order $`m`
({name (full := TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator)}`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`),
and the operator $`s \mapsto A' (u) \cdot g_k t_k^{-1} b_j` built from a scalar classical operator
$`A'` is a classical operator between the bundles
({name (full := TauCeti.toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators)}`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`).
Their sum is $`Q`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}

/-! ### The moved operator in cut-off frames -/

section Expansion

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ιE κE : Type*} [Fintype ιE] [Fintype κE] {tE : ιE → Trivialization V (π V E)}
  [∀ a, MemTrivializationAtlas (tE a)] {χE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχE : ∀ a, tsupport (χE a) ⊆ (tE a).baseSet} {bE : Module.Basis κE ℂ V}
  {ιF κF : Type*} [Fintype ιF] [Fintype κF] {tF : ιF → Trivialization W (π W F)}
  [∀ k, MemTrivializationAtlas (tF k)] {χF : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχF : ∀ k, tsupport (χF k) ⊆ (tF k).baseSet} {bF : Module.Basis κF ℂ W}

/-- At {lean}`x`, a functional {lean}`φ` of the moved value $`\Phi_g(x) (h ((\rho g)^{-1} x))` of a
section {lean}`h` of {lean}`F` is the combination of the frame coefficients of {lean}`h` at
{lean}`(ρ g)⁻¹ x` with the output weights and the values of {lean}`φ` on the cut-off frame vectors
at {lean}`x`, the output weights being the cut-off frame coefficients of the moved cut-off frame
sections ({name}`TauCeti.movedCutoffFrameCoeff`). -/
private theorem apply_apply_eq_sum_movedCutoffFrameCoeff (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (g : G) (x : M) (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (h ((ρ g).symm x))) = ∑ q₂, ∑ qo, cutoffFrameCoord tF hχF bF q₂ h ((ρ g).symm x) *
      movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF bF q₂) g x * φ (cutoffFrame tF hχF bF qo x) := by
  rw [apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame hχF hχF1 bF h ((ρ g).symm x)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  conv_lhs => rw [Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply tF χF
    hχF bF (Φ g x (cutoffFrame tF hχF bF q₂ ((ρ g).symm x))) fun _ ↦ hχF1 x]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, movedCutoffFrameCoeff_def,
    cutoffFrame_apply, Fintype.sum_prod_type, mul_assoc]

omit [Fintype ιF] [Fintype κF] in
/-- The frame coefficients of {lean}`P h` are the sums of the matrix entries of {lean}`P` applied to
the frame coefficients of {lean}`h`. -/
private theorem frameCoeff_apply_eq_sum_sectionEntry (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (q₂ : ιF × κF) (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    cutoffFrameCoord tF hχF bF q₂ (P h) = ∑ q, sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2)
      (tF q₂.1) (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P
        (cutoffFrameCoord tE hχE bE q h) := by
  conv_lhs => rw [eq_sum_cutoffFrameCoord_smul_cutoffFrame hχE hχE1 bE h]
  simp only [map_sum, sectionEntry_apply_eq_cutoffFrameCoeff, cutoffFrameCoord_apply,
    cutoffFrame_def]

variable [TopologicalSpace G] [ChartedSpace HG G]
  (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})

/-- *The moved operator in cut-off frames.* At {lean}`x`, a functional {lean}`φ` of the moved value
$`\Phi_g(x) (P (\sigma_g s) ((\rho g)^{-1} x))` is a finite sum of the terms
$`c(g, x) \, ((\rho g)_* A) (D(g) u) (x) \, \varphi(e(x))`, where $`A` is a matrix entry of
{lean}`P`, $`u` a frame coefficient of {lean}`s`, $`e` a cut-off frame section of {lean}`F`, and
$`c` and $`D` the output and input weights ({name}`TauCeti.movedCutoffFrameCoeff` and
{name}`TauCeti.movedCutoffFrameCoord`).
-/
private theorem apply_apply_eq_sum (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (P (σ g s) ((ρ g).symm x))) = ∑ q₂, ∑ q, ∑ q₃, ∑ qo,
      movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF bF q₂) g x * (ρ g).pushforwardOperator
          (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1) (χF q₂.1) (hχF q₂.1)
            (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * cutoffFrameCoord tE hχE bE q₃ s) x *
            φ (cutoffFrame tF hχF bF qo x) := by
  rw [apply_apply_eq_sum_movedCutoffFrameCoeff (hχF := hχF) (bF := bF) hχF1 g x (P (σ g s)) φ]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [frameCoeff_apply_eq_sum_sectionEntry (hχE := hχE) (bE := bE) hχE1 P q₂ (σ g s),
    cutoffFrameCoord_eq_compRightComplexAlgEquiv hρ hΨ tE hχE bE hχE1 hσ, ContMDiffMap.coe_sum,
    Finset.sum_apply, ← Diffeomorph.pushforwardOperator_apply_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q₃ _ ↦ Finset.sum_congr rfl fun qo _ ↦ by ring

/-- *Integrating the moved operator term by term.* If the scalar operators {lean}`A` are the
weighted Haar averages of the terms of the expansion of the moved operators in cut-off frames
({name}`apply_apply_eq_sum`), then the moved values $`\varphi ((g \cdot P) s x)` are integrable in
$`g`, with integral $`\varphi(Q(s)(x))` for the operator $`Q` assembled from the {lean}`A` and the
cut-off frames. -/
private theorem integrable_and_apply_eq_integral [MeasurableSpace G] (ν : Measure G)
    (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1) (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    {A : ιF × κF → ιE × κE → ιE × κE → ιF × κF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ q₂ q q₃ qo u x, Integrable (fun g ↦ movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1)
        (bF.coord qo.2).toContinuousLinearMap (cutoffFrame tF hχF bF q₂) g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * u) x) ν ∧
      A q₂ q q₃ qo u x = ∫ g, movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1)
        (bF.coord qo.2).toContinuousLinearMap (cutoffFrame tF hχF bF q₂) g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * u) x ∂ν)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
      φ ((∑ q₂, ∑ q, ∑ q₃, ∑ qo,
        (LinearMap.toSpanSingleton _ _ (cutoffFrame tF hχF bF qo)).restrictScalars ℂ ∘ₗ
          A q₂ q q₃ qo ∘ₗ cutoffFrameCoord tE hχE bE q₃) s x) =
        ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  have hint (q₂ q q₃ qo) := (hA q₂ q q₃ qo (cutoffFrameCoord tE hχE bE q₃ s) x).1.mul_const
    (φ (cutoffFrame tF hχF bF qo x))
  have hint₃ (q₂ q q₃) := integrable_finsetSum Finset.univ fun qo _ ↦ hint q₂ q q₃ qo
  have hint₂ (q₂ q) := integrable_finsetSum Finset.univ fun q₃ _ ↦ hint₃ q₂ q q₃
  have hint₁ (q₂) := integrable_finsetSum Finset.univ fun q _ ↦ hint₂ q₂ q
  rw [funext fun g ↦ apply_apply_eq_sum (hχE := hχE) (bE := bE) (hχF := hχF) (bF := bF) hρ hΨ
    hχE1 hχF1 hσ P g s x φ]
  refine ⟨integrable_finsetSum _ fun q₂ _ ↦ hint₁ q₂, ?_⟩
  rw [integral_finsetSum _ fun q₂ _ ↦ hint₁ q₂]
  simp only [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint₂ q₂ q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun q₃ _ ↦ hint₃ q₂ q q₃]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  rw [integral_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  refine Finset.sum_congr rfl fun qo _ ↦ ?_
  rw [integral_mul_const, ← (hA q₂ q q₃ qo _ x).2]
  simp [ContMDiffSection.smul_apply_of_normedAlgebra]

end Expansion

/-! ### The average -/

section Average

variable [TopologicalSpace G] [ChartedSpace HG G]

/-- *The average of a classical pseudodifferential operator between bundles over a compact group is
classical.* Let {lean}`M` be a compact manifold of positive dimension, {lean}`E` and {lean}`F`
smooth complex vector bundles of finite rank over {lean}`M`, and let a compact boundaryless manifold
{lean}`G` with a group structure act on {lean}`M` by diffeomorphisms $`\rho g`, with
$`(g, x) \mapsto (\rho g)^{-1} x` smooth. Let $`\Phi_g(x) : F_{(\rho g)^{-1} x} \to F_x` and
$`\Psi_g(y) : E_y \to E_{(\rho g)^{-1} y}` be fibre maps that are smooth in trivializations jointly
in $`g` and the base point, and let $`\sigma_g` move sections of {lean}`E` by
$`(\sigma_g s) ((\rho g)^{-1} y) = \Psi_g(y) (s y)`. For every finite measure {lean}`ν` on {lean}`G`
and every classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`,
the average
$`s \mapsto \left(x \mapsto \int \Phi_g(x) (P (\sigma_g s) ((\rho g)^{-1} x)) \, d\nu(g)\right)`,
read through every continuous linear functional $`\varphi` on $`F_x` and with integrable integrand,
is a classical pseudodifferential operator of order {lean}`m`. For a smooth linear action of a
compact Lie group on the bundles and its Haar measure, this is the Haar average
$`\int g \circ P \circ g^{-1} \, d\nu(g)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
    [IG.Boundaryless] [IsManifold IG ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s x (φ : F x →L[ℂ] ℂ),
      Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
        φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  -- Cut-off frames of `E` and `F` from square partitions of unity subordinate to the base sets of
  -- trivializations.
  obtain ⟨ιE, _, cE, χE, hχE, hχE1⟩ :=
    isCompact_univ.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) V E
  obtain ⟨ιF, _, cF, χF, hχF, hχF1⟩ :=
    isCompact_univ.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set tE : ιE → Trivialization V (π V E) := fun a ↦ trivializationAt V E (cE a)
  set tF : ιF → Trivialization W (π W F) := fun k ↦ trivializationAt W F (cF k)
  have hχE' (a : ιE) : tsupport (χE a) ⊆ (tE a).baseSet := (hχE a).2
  have hχF' (k : ιF) : tsupport (χF k) ⊆ (tF k).baseSet := (hχF k).2
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  -- The weighted Haar average of each term of the expansion of the moved operators.
  choose A hA hAeq using fun (q₂ : ιF × Fin (Module.finrank ℂ W))
      (q q₃ : ιE × Fin (Module.finrank ℂ V)) (qo : ιF × Fin (Module.finrank ℂ W)) ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF' bF q₂))
      (contMDiff_movedCutoffFrameCoeff_cutoffFrame hρ hΦ (tF qo.1) (hχF' qo.1)
        (bF.coord qo.2).toContinuousLinearMap tF hχF' bF q₂)
      (D := movedCutoffFrameCoord hρ hΨ tE hχE' bE q q₃)
      (contMDiff_movedCutoffFrameCoord hρ hΨ tE hχE' bE q q₃)
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 (tE q.1) (χE q.1) (hχE' q.1)
        (bE q.2) (tF q₂.1) (χF q₂.1) (hχF' q₂.1) (bF.coord q₂.2).toContinuousLinearMap)
  refine ⟨∑ q₂, ∑ q, ∑ q₃, ∑ qo,
    (LinearMap.toSpanSingleton _ _ (cutoffFrame tF hχF' bF qo)).restrictScalars ℂ ∘ₗ
      A q₂ q q₃ qo ∘ₗ cutoffFrameCoord tE hχE' bE q₃,
    Submodule.sum_mem _ fun q₂ _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun q₃ _ ↦
      Submodule.sum_mem _ fun qo _ ↦ cutoffFrameCoord_def hχE' bE q₃ ▸
        toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
          (hA q₂ q q₃ qo) (tE q₃.1) (χE q₃.1) (hχE' q₃.1) _ _,
    integrable_and_apply_eq_integral hρ hΨ ν (fun x ↦ hχE1 x (mem_univ x))
      (fun x ↦ hχF1 x (mem_univ x)) hσ P hAeq⟩

end Average

end TauCeti
