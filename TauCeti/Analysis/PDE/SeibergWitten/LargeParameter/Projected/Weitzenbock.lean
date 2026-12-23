/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The projected Weitzenböck inequalities at large parameter

On a symplectic four-manifold Taubes writes the normalized spinor of a solution of the
large-parameter Seiberg–Witten equations as $`\chi = \varphi + \beta`, where $`\varphi = \alpha u_0`
lies in the canonical line of the positive spinors and $`\beta` in its orthogonal complement.
Combining the Weitzenböck formula for the Dirac equation with the curvature equation gives an
equation of Ginzburg–Landau type for the whole spinor,

$`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \rho = 0`,
$`|\rho| \le K |\chi|`,

where $`\rho` collects the scalar curvature, the curvature of the canonical connection and the
forcing; the zeroth-order algebra behind this form is in
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Weitzenbock`. The canonical line
is the image of a field of self-adjoint endomorphisms $`P` (Clifford multiplication by the
symplectic form, suitably normalized), with $`P \varphi = \varphi` and $`P \beta = 0`. When the
almost complex structure is not integrable, the almost-Kähler metric is not Kähler, the symplectic
form is not parallel and neither is $`P`, so the projections of the equation onto the two summands
are coupled through the derivatives of $`P`.

This file derives from the vector equation Taubes's two scalar differential inequalities
({forward}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`,
{forward}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_complement`):

$`-\Delta|\varphi|^2 / 2 + |\nabla\varphi|^2_{HS} + (r / 4) (|\varphi|^2 + |\beta|^2 - 1) |\varphi|^2 \le c |\varphi| (|\nabla\beta| + |\varphi| + |\beta|)`,
$`-\Delta|\beta|^2 / 2 + |\nabla\beta|^2_{HS} + (r / 4) (|\varphi|^2 + |\beta|^2 + 1) |\beta|^2 \le c |\beta| (|\nabla\varphi| + |\varphi| + |\beta|)`,

with $`\Delta = \operatorname{div} \circ \operatorname{grad}`
({name}`TauCeti.Manifold.laplaceBeltrami`), the squared Hilbert–Schmidt norm
$`|\nabla\sigma|^2_{HS} = \langle \nabla\sigma, \nabla\sigma \rangle`
({name}`CovariantDerivative.innerCovariantDerivative`) on the left, operator norms of the covariant
derivatives on the right, and $`c = 2 n c_1 + c_2 + K` for $`n = \dim M`, where
$`c_1 \ge \sup |\nabla P|` and $`c_2 \ge \sup |\nabla\cdot\nabla P|` are uniform bounds, so that
$`c` is a constant independent of $`r`. These are exactly the hypotheses of the maximum-principle
bounds of {module}`TauCeti.Analysis.PDE.SeibergWitten.PointwiseBounds`, since the operator norm is
at most the Hilbert–Schmidt norm ({name}`CovariantDerivative.norm_sq_le_innerCovariantDerivative`);
for instance Taubes's bound $`|\beta|^2 \le (4 c^2 / r) (1 - |\varphi|^2) + O(r^{-2})` on a closed
manifold follows
({forward}`TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq_of_roughLaplacian_add_eq_zero`).

The derivation pairs the equation with $`\varphi` and $`\beta` and uses
$`-\Delta|\sigma|^2 / 2 + \sum_i |\nabla_{e_i}\sigma|^2 = \langle \nabla^*\nabla\sigma, \sigma \rangle`
for an orthonormal basis $`e_i`
({name}`CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq`), where
$`\sum_i |\nabla_{e_i}\sigma|^2 = |\nabla\sigma|^2_{HS}`
({name}`CovariantDerivative.innerCovariantDerivative_eq_sum`). Since
$`\langle \varphi, \beta \rangle = 0`, the term $`(r / 2) \beta` drops out of the pairing with
$`\varphi`. The cross terms $`\langle \nabla^*\nabla\beta, \varphi \rangle` and
$`\langle \nabla^*\nabla\varphi, \beta \rangle` are of lower order: as $`P \beta = 0`, the Leibniz
rule
$`\nabla^*\nabla(P \beta) = (\nabla^*\nabla P) \beta - 2 \sum_i (\nabla_{e_i} P)(\nabla_{e_i} \beta) + P (\nabla^*\nabla\beta)`
({name}`CovariantDerivative.roughLaplacian_clm_apply`) shows that $`P(\nabla\cdot\nabla\beta)`, the
only part of $`\nabla\cdot\nabla\beta` seen by $`\varphi = P \varphi`, is first order in $`\beta`
with coefficients the derivatives of $`P`. Symmetrically
$`\nabla\cdot\nabla\varphi - P(\nabla\cdot\nabla\varphi)` is first order in $`\varphi`.

## Main results

All in the namespace TauCeti.SeibergWitten:

* {forward (full := TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical)}`neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`:
  the projected inequality for $`|\varphi|^2`.
* {forward (full := TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_complement)}`neg_laplaceBeltrami_norm_sq_div_two_add_le_complement`:
  the projected inequality for $`|\beta|^2`.
* {forward (full := TauCeti.SeibergWitten.norm_sq_le_div_mul_one_sub_add_div_sq_of_roughLaplacian_add_eq_zero)}`norm_sq_le_div_mul_one_sub_add_div_sq_of_roughLaplacian_add_eq_zero`:
  Taubes's bound $`|\beta|^2 \le (4 c^2 / r) (1 - |\varphi|^2) + O(r^{-2})` for solutions of the
  vector equation on a closed manifold.

Integrated over a closed manifold, where the Laplacian drops out, the two inequalities give
Taubes's $`L^2` bounds on the derivatives of the two components of solutions
({module -checked}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.EnergyBound`).

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x} {φ β ρ : Π x : M, V x} {r K c₁ c₂ : ℝ}

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- *The commutator of the rough Laplacian with {lean}`P`, paired with a vector.* For a smooth
section {lean}`s` and a vector {lean}`w`, the pairing of
$`\nabla\cdot\nabla(P(s)) - P(\nabla\cdot\nabla s)` with {lean}`w` is at most
$`|w| (|\nabla^*\nabla P| |s| + 2 n |\nabla P| |\nabla s|)`. -/
private theorem inner_roughLaplacian_clm_apply_sub_le
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
    (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
    {s : Π x : M, V x} (hs : CMDiff ∞ (T% s)) (x : M) (w : V x) :
    |⟪cov.roughLaplacian (leviCivitaConnection I M) (fun y ↦ P y (s y)) x -
        P x (cov.roughLaplacian (leviCivitaConnection I M) s x), w⟫| ≤
      ‖w‖ * (c₂ * ‖s x‖ + 2 * finrank ℝ E * c₁ * ‖cov s x‖) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm ‖w‖]
  gcongr
  refine (norm_roughLaplacian_clm_apply_sub_le _ cov cov hP hs x).trans ?_
  gcongr
  · exact hP₂ x
  · exact hP₁ x

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The bounds $`|\nabla P| \le c_1` and $`|\nabla\cdot\nabla P| \le c_2` at a point force
$`0 \le c_1` and $`0 \le c_2`. -/
private theorem nonneg_of_norm_hom_le
    (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
    (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂) (x : M) :
    0 ≤ c₁ ∧ 0 ≤ c₂ :=
  ⟨(ContinuousLinearMap.opNorm_nonneg _).trans (hP₁ x), (norm_nonneg _).trans (hP₂ x)⟩

omit [TopologicalSpace M] [T2Space M] in
/-- The forcing term {lean}`ρ`, with $`|\rho| \le K |\varphi + \beta|`, pairs with a vector
{lean}`w` to at least $`-K (|\varphi| + |\beta|) |w|`. -/
private theorem neg_mul_le_inner_of_norm_le (hK : 0 ≤ K)
    (hρ : ∀ x, ‖ρ x‖ ≤ K * ‖φ x + β x‖) (x : M) (w : V x) :
    -(K * (‖φ x‖ + ‖β x‖) * ‖w‖) ≤ ⟪ρ x, w⟫ := by
  refine le_trans ?_ (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
  gcongr
  exact (hρ x).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hK)

variable (hcov : cov.IsMetricCompatible)
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫)
  (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hφ : CMDiff ∞ (T% φ)) (hβ : CMDiff ∞ (T% β))
  (hPφ : ∀ x, P x (φ x) = φ x) (hPβ : ∀ x, P x (β x) = 0)
  (hK : 0 ≤ K) (hρ : ∀ x, ‖ρ x‖ ≤ K * ‖φ x + β x‖)
  (heq : ∀ x, cov.roughLaplacian (leviCivitaConnection I M) (φ + β) x +
    (r / 4 * (‖φ x + β x‖ ^ 2 - 1)) • (φ x + β x) + (r / 2) • β x + ρ x = 0)
include hcov hP hPadj hP₁ hP₂ hφ hβ hPφ hPβ hK hρ heq

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  hcov hP hPadj hP₁ hP₂ hPφ hPβ hK hρ in
/-- The pairing of the equation with a vector {lean}`w`, with the rough Laplacian of
$`\chi = \varphi + \beta` split into those of {lean}`φ` and {lean}`β`. -/
private theorem inner_roughLaplacian_add (x : M) (w : V x) :
    ⟪cov.roughLaplacian (leviCivitaConnection I M) φ x, w⟫ +
        ⟪cov.roughLaplacian (leviCivitaConnection I M) β x, w⟫ +
          r / 4 * (‖φ x + β x‖ ^ 2 - 1) * (⟪φ x, w⟫ + ⟪β x, w⟫) + r / 2 * ⟪β x, w⟫ +
            ⟪ρ x, w⟫ = 0 := by
  have h := congrArg (⟪·, w⟫) (heq x)
  simpa only [roughLaplacian_add _ _ hφ hβ, inner_add_left, inner_smul_left, inner_zero_left,
    RCLike.conj_to_real] using h

/-- *The projected Weitzenböck inequality for the canonical component.* If $`\chi = \varphi + \beta`
solves $`\nabla^*\nabla\chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \rho = 0` with
$`|\rho| \le K |\chi|`, where $`P \varphi = \varphi` and $`P \beta = 0` for a smooth field {lean}`P`
of self-adjoint endomorphisms with $`|\nabla P| \le c_1` and $`|\nabla\cdot\nabla P| \le c_2`, then
$`-\Delta|\varphi|^2 / 2 + |\nabla\varphi|^2_{HS} + (r / 4) (|\varphi|^2 + |\beta|^2 - 1) |\varphi|^2 \le c |\varphi| (|\nabla\beta| + |\varphi| + |\beta|)`
with $`c = 2 n c_1 + c_2 + K`, $`n = \dim M`, where
$`|\nabla\varphi|^2_{HS} = \langle \nabla\varphi, \nabla\varphi \rangle` is the squared
Hilbert–Schmidt norm and $`|\nabla\beta|` the operator norm. -/
theorem neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical (x : M) :
    -laplaceBeltrami I (fun y ↦ ‖φ y‖ ^ 2) x / 2 + cov.innerCovariantDerivative φ φ x +
        r / 4 * (‖φ x‖ ^ 2 + ‖β x‖ ^ 2 - 1) * ‖φ x‖ ^ 2 ≤
      (2 * finrank ℝ E * c₁ + c₂ + K) * ‖φ x‖ * (‖cov β x‖ + ‖φ x‖ + ‖β x‖) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  -- The two components are orthogonal, since `P` is self-adjoint.
  have horth : ⟪β x, φ x⟫ = 0 := by rw [← hPφ x, ← hPadj, hPβ x, inner_zero_left]
  have horth' : ⟪φ x, β x⟫ = 0 := by rw [real_inner_comm, horth]
  -- `-Δ|φ|² / 2 + |∇φ|²_HS = ⟪∇*∇φ, φ⟫`, with `|∇φ|²_HS = ∑ᵢ |∇_{eᵢ}φ|²`.
  have hΔ := hcov.laplaceBeltrami_norm_sq hφ x b
  have hHS : cov.innerCovariantDerivative φ φ x = ∑ i, ‖cov φ x (b i)‖ ^ 2 := by
    simp only [cov.innerCovariantDerivative_eq_sum φ φ x b, real_inner_self_eq_norm_sq]
  -- The equation paired with `φ`; the term `(r / 2) β` drops out.
  have hpair := inner_roughLaplacian_add hφ hβ heq x (φ x)
  rw [real_inner_self_eq_norm_sq, horth, norm_add_sq_real, horth'] at hpair
  -- The cross term `⟪∇*∇β, φ⟫ = ⟪P (∇*∇β), φ⟫` is first order in `β`, since `∇*∇(P β) = 0`.
  have hcross := inner_roughLaplacian_clm_apply_sub_le hP hP₁ hP₂ hβ x (φ x)
  rw [show (fun y ↦ P y (β y)) = 0 from funext hPβ, roughLaplacian_zero, zero_sub,
    inner_neg_left, abs_neg, hPadj, hPφ] at hcross
  have hρφ := neg_mul_le_inner_of_norm_le hK hρ x (φ x)
  obtain ⟨hc₁, hc₂⟩ := nonneg_of_norm_hom_le hP₁ hP₂ x
  have hcb := (abs_le.1 hcross).1
  nlinarith [norm_nonneg (φ x), norm_nonneg (β x), norm_nonneg (cov β x),
    mul_nonneg (mul_nonneg hc₁ (norm_nonneg (φ x))) (add_nonneg (norm_nonneg (φ x))
      (norm_nonneg (β x))),
    mul_nonneg (mul_nonneg hc₂ (norm_nonneg (φ x))) (add_nonneg (norm_nonneg (cov β x))
      (norm_nonneg (φ x))),
    mul_nonneg (mul_nonneg hK (norm_nonneg (φ x))) (norm_nonneg (cov β x)),
    (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]

/-- *The projected Weitzenböck inequality for the complementary component.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`,
$`-\Delta|\beta|^2 / 2 + |\nabla\beta|^2_{HS} + (r / 4) (|\varphi|^2 + |\beta|^2 + 1) |\beta|^2 \le c |\beta| (|\nabla\varphi| + |\varphi| + |\beta|)`
with $`c = 2 n c_1 + c_2 + K`, $`n = \dim M`, where
$`|\nabla\beta|^2_{HS} = \langle \nabla\beta, \nabla\beta \rangle` is the squared Hilbert–Schmidt
norm and $`|\nabla\varphi|` the operator norm. -/
theorem neg_laplaceBeltrami_norm_sq_div_two_add_le_complement (x : M) :
    -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + cov.innerCovariantDerivative β β x +
        r / 4 * (‖φ x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
      (2 * finrank ℝ E * c₁ + c₂ + K) * ‖β x‖ * (‖cov φ x‖ + ‖φ x‖ + ‖β x‖) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have horth : ⟪φ x, β x⟫ = 0 := by rw [← hPφ x, hPadj, hPβ x, inner_zero_right]
  have hΔ := hcov.laplaceBeltrami_norm_sq hβ x b
  have hHS : cov.innerCovariantDerivative β β x = ∑ i, ‖cov β x (b i)‖ ^ 2 := by
    simp only [cov.innerCovariantDerivative_eq_sum β β x b, real_inner_self_eq_norm_sq]
  -- The equation paired with `β`.
  have hpair := inner_roughLaplacian_add hφ hβ heq x (β x)
  rw [real_inner_self_eq_norm_sq, horth, norm_add_sq_real, horth] at hpair
  -- The cross term `⟪∇*∇φ, β⟫ = ⟪∇*∇φ - P (∇*∇φ), β⟫` is first order in `φ`, since `P φ = φ`.
  have hcross := inner_roughLaplacian_clm_apply_sub_le hP hP₁ hP₂ hφ x (β x)
  rw [show (fun y ↦ P y (φ y)) = φ from funext hPφ, inner_sub_left, hPadj, hPβ,
    inner_zero_right, sub_zero] at hcross
  have hρβ := neg_mul_le_inner_of_norm_le hK hρ x (β x)
  obtain ⟨hc₁, hc₂⟩ := nonneg_of_norm_hom_le hP₁ hP₂ x
  have hcb := (abs_le.1 hcross).1
  nlinarith [norm_nonneg (φ x), norm_nonneg (β x), norm_nonneg (cov φ x),
    mul_nonneg (mul_nonneg hc₁ (norm_nonneg (β x))) (add_nonneg (norm_nonneg (φ x))
      (norm_nonneg (β x))),
    mul_nonneg (mul_nonneg hc₂ (norm_nonneg (β x))) (add_nonneg (norm_nonneg (cov φ x))
      (norm_nonneg (β x))),
    mul_nonneg (mul_nonneg hK (norm_nonneg (β x))) (norm_nonneg (cov φ x)),
    (Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ finrank ℝ E)]

/-- *Taubes's bound $`|\beta|^2 \le (4 c^2 / r) (1 - |\varphi|^2) + O(r^{-2})` from the vector
equation.* On a closed Riemannian manifold, under the hypotheses of
{name}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`, for every
$`c \ge 2 n c_1 + c_2 + K` and $`r \ge \max 1 (\max (32 c) (c^2 + 8 c))`,
$`|\beta|^2 \le (4 c^2 / r) (1 - |\varphi|^2) + (128 c^2 + 128 c^3 + 4 c^4 + 64 c^6) / r^2`
everywhere. -/
theorem norm_sq_le_div_mul_one_sub_add_div_sq_of_roughLaplacian_add_eq_zero [CompactSpace M]
    [I.Boundaryless] {c : ℝ} (hc : 2 * finrank ℝ E * c₁ + c₂ + K ≤ c) (hr1 : 1 ≤ r)
    (hr32 : 32 * c ≤ r) (hrK : c ^ 2 + 8 * c ≤ r) (x : M) :
    ‖β x‖ ^ 2 ≤ 4 * c ^ 2 / r * (1 - ‖φ x‖ ^ 2) +
      (128 * c ^ 2 + 128 * c ^ 3 + 4 * c ^ 4 + 64 * c ^ 6) / r ^ 2 := by
  obtain ⟨hc₁, hc₂⟩ := nonneg_of_norm_hom_le hP₁ hP₂ x
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  have hsq {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) : ContMDiff I 𝓘(ℝ) 2 fun y ↦ ‖σ y‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hσ.inner_bundle hσ).of_le (by simp)
  refine norm_sq_le_div_mul_one_sub_add_div_sq (Dα := cov φ) (Dβ := cov β) hc0 hr1 hr32 hrK
    (hsq hφ) (hsq hβ) (fun y ↦ ?_) (fun y ↦ ?_) x
  · refine le_trans ?_ ((neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical hcov hP hPadj hP₁ hP₂
      hφ hβ hPφ hPβ hK hρ heq y).trans ?_)
    · gcongr
      exact cov.norm_sq_le_innerCovariantDerivative φ y
    · gcongr
  · refine le_trans ?_ ((neg_laplaceBeltrami_norm_sq_div_two_add_le_complement hcov hP hPadj hP₁
      hP₂ hφ hβ hPφ hPβ hK hρ heq y).trans ?_)
    · gcongr
      exact cov.norm_sq_le_innerCovariantDerivative β y
    · gcongr

end TauCeti.SeibergWitten
