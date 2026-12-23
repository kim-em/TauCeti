/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's projected Ginzburg–Landau system at large parameter

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as $`\chi = \varphi + \beta`, with $`\varphi = P \chi` on
the canonical line of the positive spinors and $`\beta = \chi - P \chi` on its orthogonal
complement, for the field $`P` of orthogonal projections onto the canonical line. The Dirac and
curvature equations give an equation of Ginzburg–Landau type for the whole spinor,

$`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \rho = 0`,
$`|\rho| \le K |\chi|`

({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds")}`TauCeti.SeibergWitten.norm_roughLaplacian_add_smul_add_smul_le_of_diracOperator_eq_zero`).
The almost Kähler metric need not be Kähler, so $`P` is not parallel. In the projected connection
$`\nabla^P = \nabla + (\nabla P)(1 - 2P)` ({name}`CovariantDerivative.projected`), which preserves
the canonical line and its complement, this file splits the equation into Taubes's coupled system

$`(\nabla^P)^*\nabla^P\varphi = (r / 4) (1 - |\varphi|^2 - |\beta|^2) \varphi + \mathfrak{a}`,
$`(\nabla^P)^*\nabla^P\beta + (r / 4) (1 + |\varphi|^2 + |\beta|^2) \beta = \mathfrak{b}`,

with explicit remainders $`\mathfrak{a}` and $`\mathfrak{b}`, in any orthonormal basis of the
tangent space ({forward}`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`,
{forward}`TauCeti.SeibergWitten.roughLaplacian_projected_add_smul_eq_complement`), which are of
lower order and controlled by the other component:

$`|\mathfrak{a}| \le c (|\nabla^P\beta| + |\varphi| + |\beta|)`,
$`|\mathfrak{b}| \le c (|\nabla^P\varphi| + |\varphi| + |\beta|)`

({forward}`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`,
{forward}`TauCeti.SeibergWitten.norm_roughLaplacian_projected_add_smul_le_complement`). Here
$`|\nabla^P\sigma|` is the Hilbert–Schmidt norm
({name}`CovariantDerivative.innerCovariantDerivative`), $`n` is the dimension of the manifold, and
$`c = 2 n c_1 + 2 n c_1^2 + c_2 + K` for bounds $`|\nabla P| \le c_1` and
$`|\nabla\cdot\nabla P| \le c_2`, so $`c` does not depend on $`r` or on the solution. These are the
equations and the bounds of order zero of the differentiated Weitzenböck inequalities
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock")}`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`),
for the projected connection on both components. The equation, the self-adjointness of $`P` and the
bounds are only assumed at the point where the conclusion is stated.

*The derivation.* On a section of the canonical line
$`(\nabla^P)^*\nabla^P\varphi = P (\nabla^*\nabla\varphi) - \sum_i P (\nabla_i P)(\nabla_i P) \varphi`,
and on a section of the complement
$`(\nabla^P)^*\nabla^P\beta = (1 - P)(\nabla^*\nabla\beta) - \sum_i (1 - P)(\nabla_i P)(\nabla_i P) \beta`
({name}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_self`,
{name}`CovariantDerivative.roughLaplacian_projected_of_apply_eq_zero`). Projecting the equation onto
the canonical line leaves $`P(\nabla\cdot\nabla\beta)` beside $`P(\nabla\cdot\nabla\varphi)`; since
$`P \beta = 0`, the Leibniz rule
$`\nabla^*\nabla(P \beta) = (\nabla^*\nabla P) \beta - 2 \sum_i (\nabla_i P)(\nabla_i \beta) + P (\nabla^*\nabla\beta)`
({name}`CovariantDerivative.roughLaplacian_clm_apply`) makes it first order in $`\beta`, and
$`\nabla_i \beta = \nabla^P_i \beta - (\nabla_i P) \beta` puts it in terms of $`\nabla^P\beta`. The
projection onto the complement is symmetric. The two components are orthogonal, so
$`|\chi|^2 = |\varphi|^2 + |\beta|^2`, and the term $`(r / 2) \beta` combines with the potential
into $`(r / 4) (1 + |\chi|^2) \beta`.

## Main results

* {forward}`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`,
  {forward}`TauCeti.SeibergWitten.roughLaplacian_projected_add_smul_eq_complement`: the two
  equations with explicit remainders.
* {forward}`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`: the equation
  of the canonical component and the bound on $`\mathfrak{a}`.
* {forward}`TauCeti.SeibergWitten.norm_roughLaplacian_projected_add_smul_le_complement`: the
  equation of the complementary component and the bound on $`\mathfrak{b}`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten equations and the Weinstein conjecture_, Geom. Topol. 11
  (2007), 2117–2202, Section 2.
-/

public section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x} {φ β ρ : Π x : M, V x} {r K c₁ c₂ : ℝ}

/-- The arithmetic shared by the two remainder bounds: five terms bounded through
$`|\nabla P| \le c_1`, $`|\nabla\cdot\nabla P| \le c_2` and $`|\rho| \le K |\chi|` sum to at most
$`(2 n c_1 + 2 n c_1^2 + c_2 + K) (S + p + q)`. -/
private theorem remainder_le {n c₁ c₂ K S p q y₁ y₂ y₃ y₄ y₅ : ℝ} (hn : 0 ≤ n) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K) (hS : 0 ≤ S) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h₁ : y₁ ≤ c₂ * q) (h₂ : y₂ ≤ n * (c₁ * S)) (h₃ : y₃ ≤ n * (c₁ * (c₁ * q)))
    (h₄ : y₄ ≤ K * (p + q)) (h₅ : y₅ ≤ n * (c₁ * (c₁ * p))) :
    y₁ + 2 * y₂ + 2 * y₃ + y₄ + y₅ ≤ (2 * n * c₁ + 2 * n * c₁ ^ 2 + c₂ + K) * (S + p + q) := by
  have h : 0 ≤ 2 * n * c₁ * (p + q) + n * c₁ ^ 2 * (2 * S + p) + (c₂ + K) * S + c₂ * p := by
    positivity
  linarith

/-- The bounds shared by the two remainders on the terms that involve neither {lean}`P` nor $`\rho`,
for $`|\nabla P| \le c_1` and $`|\nabla\cdot\nabla P| \le c_2`: {lean}`σ` is the component whose
projected derivative $`\nabla^P\sigma` enters the remainder, and {lean}`τ` the other one. -/
private theorem norm_remainder_terms_le (x : M) (σ τ : Π x : M, V x)
    (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (hP₂ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₂) :
    letI b := stdOrthonormalBasis ℝ (TangentSpace I x)
    ‖(cov.hom cov).roughLaplacian covT P x (σ x)‖ ≤ c₂ * ‖σ x‖ ∧
      ‖∑ i, cov.hom cov P x (b i) (cov.projected P σ x (b i))‖ ≤
        finrank ℝ E * (c₁ * √((cov.projected P).innerCovariantDerivative σ σ x)) ∧
      ‖∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (σ x))‖ ≤
        finrank ℝ E * (c₁ * (c₁ * ‖σ x‖)) ∧
      ‖∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (τ x))‖ ≤
        finrank ℝ E * (c₁ * (c₁ * ‖τ x‖)) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hh (v : V x) (i) : ‖cov.hom cov P x (b i) v‖ ≤ c₁ * ‖v‖ :=
    ((cov.hom cov P x).norm_apply_orthonormalBasis_apply_le b i v).trans (by gcongr)
  refine ⟨(ContinuousLinearMap.le_opNorm _ _).trans (by gcongr), ?_, ?_, ?_⟩ <;>
    refine norm_sum_fin_finrank_tangentSpace_le x fun i ↦ (hh _ i).trans ?_ <;> gcongr
  · exact (cov.projected P).norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative σ x b i
  · exact hh _ i
  · exact hh _ i

omit [TopologicalSpace M] [T2Space M] in
/-- The two components are orthogonal at {lean}`x`, so
$`|\varphi + \beta|^2 = |\varphi|^2 + |\beta|^2`. -/
private theorem norm_add_sq_eq {x : M} (hPadj : ∀ u v : V x, ⟪P x u, v⟫ = ⟪u, P x v⟫)
    (hPφ : P x (φ x) = φ x) (hPβ : P x (β x) = 0) :
    ‖φ x + β x‖ ^ 2 = ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 := by
  have horth : ⟪φ x, β x⟫ = 0 := by rw [← hPφ, hPadj, hPβ, inner_zero_right]
  rw [norm_add_sq_real, horth]
  ring

variable (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ x u, P x (P x u) = P x u)
  (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
  (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0) (x : M)
  (hPadj : ∀ u v : V x, ⟪P x u, v⟫ = ⟪u, P x v⟫)
  (heq : cov.roughLaplacian covT (φ + β) x +
    (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
include hP hPadj hPP hφ hβ hPφ hPβ heq

/-- *The equation of the canonical component, with its explicit remainder.* Let {lean}`P` be a
smooth field of projections, self-adjoint at {lean}`x`, with $`P \varphi = \varphi` and
$`P \beta = 0`. If $`\chi = \varphi + \beta` satisfies
$`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \rho = 0` at {lean}`x`, then,
for the projected connection $`\nabla^P` and in every orthonormal basis $`e_i` of the tangent space
at {lean}`x`,
$`(\nabla^P)^*\nabla^P\varphi - (r / 4) (1 - |\varphi|^2 - |\beta|^2) \varphi = (\nabla^*\nabla P) \beta - 2 \sum_i (\nabla_i P)(\nabla^P_i \beta) + 2 \sum_i (\nabla_i P)(\nabla_i P) \beta - P \rho - \sum_i P (\nabla_i P)(\nabla_i P) \varphi`
at {lean}`x`. -/
theorem roughLaplacian_projected_sub_smul_eq_canonical {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).roughLaplacian covT φ x - (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x =
      (cov.hom cov).roughLaplacian covT P x (β x) -
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.projected P β x (b i)) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) - P x (ρ x) -
        ∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  -- The equation projected onto the canonical line.
  have hPeq := congrArg (P x) heq
  rw [roughLaplacian_add cov covT hφ hβ, norm_add_sq_eq hPadj (hPφ x) (hPβ x)] at hPeq
  simp only [map_add, map_smul, hPφ, hPβ, smul_zero, add_zero, map_zero] at hPeq
  -- `P (∇*∇β)` is first order in `β`, since `P β = 0`, and `∇ᵢβ = ∇ᴾᵢβ - (∇ᵢP) β`.
  have hβi (i : ι) :=
    (cov.projected_apply_sub_hom_apply_of_apply_eq_zero (hPβ x) (b i)).symm
  have hclm := roughLaplacian_clm_apply covT cov cov hP hβ x b
  rw [show (fun y ↦ P y (β y)) = 0 from funext hPβ, roughLaplacian_zero] at hclm
  simp only [hβi, map_sub, Finset.sum_sub_distrib] at hclm
  rw [cov.roughLaplacian_projected_of_apply_eq_self covT hP hPP hφ hPφ x b]
  linear_combination (norm := module) hPeq + hclm

/-- *The equation of the complementary component, with its explicit remainder.* Under the hypotheses
of {name}`TauCeti.SeibergWitten.roughLaplacian_projected_sub_smul_eq_canonical`, in every
orthonormal basis $`e_i` of the tangent space at {lean}`x`,
$`(\nabla^P)^*\nabla^P\beta + (r / 4) (1 + |\varphi|^2 + |\beta|^2) \beta = -(\nabla^*\nabla P) \varphi + 2 \sum_i (\nabla_i P)(\nabla^P_i \varphi) + 2 \sum_i (\nabla_i P)(\nabla_i P) \varphi - (1 - P) \rho - \sum_i (1 - P)(\nabla_i P)(\nabla_i P) \beta`
at {lean}`x`. -/
theorem roughLaplacian_projected_add_smul_eq_complement {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).roughLaplacian covT β x + (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x =
      -(cov.hom cov).roughLaplacian covT P x (φ x) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.projected P φ x (b i)) +
        (2 : ℝ) • ∑ i, cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x)) -
        (ρ x - P x (ρ x)) -
        ∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
          P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)))) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  -- The equation, and its projection onto the canonical line.
  have heqx := heq
  rw [roughLaplacian_add cov covT hφ hβ, norm_add_sq_eq hPadj (hPφ x) (hPβ x)] at heqx
  have hPeq := congrArg (P x) heqx
  simp only [map_add, map_smul, hPφ, hPβ, smul_zero, add_zero, map_zero] at hPeq
  -- `(1 - P)(∇*∇φ)` is first order in `φ`, since `P φ = φ`, and `∇ᵢφ = ∇ᴾᵢφ + (∇ᵢP) φ`.
  have hφi (i : ι) :=
    (cov.projected_apply_add_hom_apply_of_apply_eq_self (hPφ x) (b i)).symm
  have hclm := roughLaplacian_clm_apply covT cov cov hP hφ x b
  rw [show (fun y ↦ P y (φ y)) = φ from funext hPφ] at hclm
  simp only [hφi, map_add, Finset.sum_add_distrib] at hclm
  rw [cov.roughLaplacian_projected_of_apply_eq_zero covT hP hPP hβ hPβ x b]
  linear_combination (norm := module) heqx - hPeq - hclm

variable (hP₁ : ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ‖(cov.hom cov).roughLaplacian covT P x‖ ≤ c₂)
  (hK : 0 ≤ K) (hρ : ‖ρ x‖ ≤ K * ‖φ x + β x‖)
include hP₁ hP₂ hK hρ

/-- *The equation of the canonical component.* Let $`\chi = \varphi + \beta` solve
$`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \rho = 0` with
$`|\rho| \le K |\chi|`, where $`P \varphi = \varphi` and $`P \beta = 0` for a smooth field {lean}`P`
of orthogonal projections with $`|\nabla P| \le c_1` and $`|\nabla\cdot\nabla P| \le c_2` at
{lean}`x`. Then, for the projected connection $`\nabla^P`, the remainder
$`\mathfrak{a} = (\nabla^P)^*\nabla^P\varphi - (r / 4) (1 - |\varphi|^2 - |\beta|^2) \varphi`
satisfies $`|\mathfrak{a}| \le c (|\nabla^P\beta| + |\varphi| + |\beta|)`, with
$`c = 2 n c_1 + 2 n c_1^2 + c_2 + K`, $`n = \dim M`, and the Hilbert–Schmidt norm of
$`\nabla^P\beta`. -/
theorem norm_roughLaplacian_projected_sub_smul_le_canonical :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian covT φ x - (r / 4 * (1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2)) • φ x‖ ≤
      (2 * finrank ℝ E * c₁ + 2 * finrank ℝ E * c₁ ^ 2 + c₂ + K) *
        (√((cov.projected P).innerCovariantDerivative β β x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hp := ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₂
  -- Each term of the remainder is bounded through `|∇P| ≤ c₁`, `|∇*∇P| ≤ c₂` and `|ρ| ≤ K |χ|`.
  obtain ⟨h₄, h₁, h₂, h₃⟩ := norm_remainder_terms_le covT x β φ hP₁ hP₂
  have h₃' : ‖∑ i, P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (φ x)))‖ ≤
      finrank ℝ E * (c₁ * (c₁ * ‖φ x‖)) := by
    rw [← map_sum]
    exact (hp.norm_apply_le _).trans h₃
  have h₅ : ‖P x (ρ x)‖ ≤ K * (‖φ x‖ + ‖β x‖) :=
    (hp.norm_apply_le _).trans (hρ.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK))
  rw [roughLaplacian_projected_sub_smul_eq_canonical covT hP hPP hφ hβ hPφ hPβ x hPadj heq b]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le
    le_rfl (le_of_eq (norm_smul (2 : ℝ) _))) (le_of_eq (norm_smul (2 : ℝ) _))) le_rfl)
    le_rfl).trans ?_
  rw [Real.norm_two]
  exact remainder_le (Nat.cast_nonneg _) hc₁ hc₂ hK (Real.sqrt_nonneg _) (norm_nonneg _)
    (norm_nonneg _) h₄ h₁ h₂ h₅ h₃'

/-- *The equation of the complementary component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_roughLaplacian_projected_sub_smul_le_canonical`, the remainder
$`\mathfrak{b} = (\nabla^P)^*\nabla^P\beta + (r / 4) (1 + |\varphi|^2 + |\beta|^2) \beta` satisfies
$`|\mathfrak{b}| \le c (|\nabla^P\varphi| + |\varphi| + |\beta|)`, with
$`c = 2 n c_1 + 2 n c_1^2 + c_2 + K`, $`n = \dim M`, and the Hilbert–Schmidt norm of
$`\nabla^P\varphi`. -/
theorem norm_roughLaplacian_projected_add_smul_le_complement :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).roughLaplacian covT β x + (r / 4 * (1 + ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)) • β x‖ ≤
      (2 * finrank ℝ E * c₁ + 2 * finrank ℝ E * c₁ ^ 2 + c₂ + K) *
        (√((cov.projected P).innerCovariantDerivative φ φ x) + ‖φ x‖ + ‖β x‖) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hp := ContinuousLinearMap.isSymmetricProjection_of_apply (hPP x) hPadj
  have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
  have hc₂ : 0 ≤ c₂ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₂
  -- Each term of the remainder is bounded through `|∇P| ≤ c₁`, `|∇*∇P| ≤ c₂` and `|ρ| ≤ K |χ|`.
  obtain ⟨h₄, h₁, h₂, h₃⟩ := norm_remainder_terms_le covT x φ β hP₁ hP₂
  have h₃' : ‖∑ i, (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x)) -
      P x (cov.hom cov P x (b i) (cov.hom cov P x (b i) (β x))))‖ ≤
      finrank ℝ E * (c₁ * (c₁ * ‖β x‖)) := by
    rw [Finset.sum_sub_distrib, ← map_sum]
    exact (hp.norm_sub_apply_le _).trans h₃
  have h₅ : ‖ρ x - P x (ρ x)‖ ≤ K * (‖β x‖ + ‖φ x‖) :=
    (hp.norm_sub_apply_le _).trans (hρ.trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (add_comm _ _)) hK))
  rw [roughLaplacian_projected_add_smul_eq_complement covT hP hPP hφ hβ hPφ hPβ x hPadj heq b]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (le_of_eq (norm_neg _)) (le_of_eq (norm_smul (2 : ℝ) _))) (le_of_eq (norm_smul (2 : ℝ) _)))
    le_rfl) le_rfl).trans ?_
  rw [Real.norm_two]
  refine (remainder_le (Nat.cast_nonneg _) hc₁ hc₂ hK (Real.sqrt_nonneg _) (norm_nonneg _)
    (norm_nonneg _) h₄ h₁ h₂ h₅ h₃').trans_eq ?_
  ring

end TauCeti.SeibergWitten
