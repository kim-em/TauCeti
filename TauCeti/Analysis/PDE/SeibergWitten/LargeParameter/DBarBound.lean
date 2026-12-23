/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions of the large-parameter equations

On a closed symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations
perturbed by $`r \omega` through its normalized spinor $`\chi = \alpha u_0 + \beta`, with $`u_0` a
unit section of the canonical line and $`\beta` orthogonal to $`\mathbb{C} u_0`. The Dirac equation,
together with $`D_{A_0} u_0 = 0`, says that the complex-antilinear part $`\bar\partial_a \alpha` of
the covariant derivative $`\nabla_a \alpha` of $`\alpha` is controlled by the derivative of
$`\beta`. Combined with the $`L^2` bound on $`\beta` this gives Taubes's estimate

$`\|\bar\partial_a \alpha\|_2 \le C' r^{-1/2} (\|\partial_a \alpha\|_2 + 1)`,

with $`C'` independent of $`r` and of the solution: the antiholomorphic part of the derivative of
$`\alpha` is of order $`r^{-1/2}` relative to $`\|\partial_a \alpha\|_2 + 1` in $`L^2`. It is of
absolute order $`r^{-1/2}` only for solutions whose $`\|\partial_a \alpha\|_2` is bounded
independently of $`r`. This file proves it for the solutions of
{module}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.SolutionBounds`, in the following
setting.

* The reference connection $`\nabla` is adapted to a smooth unit section $`u` of the canonical line:
  $`\nabla u` is orthogonal to $`J u` ({name}`CovariantDerivative.phaseForm`), so that $`\nabla` is
  its own adapted connection ({name}`CovariantDerivative.unitSectionConnection_eq_self_iff`), and
  $`D_\nabla u = 0`. These are the properties of Taubes's canonical connection $`A_0` and spinor
  $`u_0`; on an almost Kähler manifold the second holds where $`d\omega = 0`
  ({name}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`).
* The projection $`P` onto the canonical line is the orthogonal projection onto $`\mathbb{C} u`,
  $`P s = \langle u, s \rangle u + \langle J u, s \rangle J u`. Then
  $`\varphi = P \chi = f u + g J u` with $`\alpha = f + i g`, $`f = \langle u, \chi \rangle`,
  $`g = \langle J u, \chi \rangle`.
* The solution's connection is $`\nabla' = \nabla + \theta \otimes J`, the covariant derivative of
  $`\alpha` is $`L = d\alpha + i \theta \alpha`, and $`\bar\partial_a \alpha` is its
  complex-antilinear part $`D w = (L w + i L(J_M w)) / 2` for the almost complex structure $`J_M` of
  $`M`, which the frames carry to a model complex structure.

*Pointwise steps.* At every point the projected Dirac equation bounds $`|D| \le |\nabla'\beta|`,
with the Hilbert–Schmidt norm $`|\nabla'\beta|^2 = \langle \nabla'\beta, \nabla'\beta \rangle`
({name}`TauCeti.SeibergWitten.norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero`). Since
$`\nabla'\varphi = L u + \alpha \nabla u`
({name}`TauCeti.SeibergWitten.covariantDerivative_clm_apply_eq_of_phaseForm_eq_zero`) and
$`\nabla u = (\nabla P) u`, the Hilbert–Schmidt norm of $`\nabla'\varphi` is controlled by $`L`, the
bound $`|\nabla P| \le c_1` and $`|\chi|`:
$`|\nabla'\varphi|^2 \le 8 n |L|^2 + 8 n c_1^2 |\chi|^2 = 32 |L|^2 + 32 c_1^2 |\chi|^2` in dimension
$`n = 4` ({name}`TauCeti.SeibergWitten.innerCovariantDerivative_le_of_phaseForm_eq_zero`).

*Integration.* The $`L^2` bound on $`\beta` (TauCeti.SeibergWitten.
{name (full := TauCeti.SeibergWitten.integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero)}`integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero`)
gives $`\int |D|^2 \le (8 C^2 / r) \left(\int |\nabla'\varphi|^2 + \int |\varphi|^2\right)`. Writing
$`L = (L - D) + D` and absorbing the resulting multiple of $`\int |D|^2` once
$`r \ge 1024 C^2 + 8 C`, with $`|\chi|^2 \le 2` from the coarse bound
({name}`TauCeti.SeibergWitten.norm_sq_le_two_of_diracOperator_eq_zero`), gives

$`\int |\bar\partial_a \alpha|^2 \le (1024 C^2 / r) \left(\int |\partial_a \alpha|^2 + (c_1^2 + 1) \operatorname{Vol}(M)\right)`,

where $`\partial_a \alpha = L - D` is the complex-linear part of $`L`. The norms of $`D`, $`L` and
$`L - D` are operator norms, and the square integrability of $`\partial_a \alpha` is a hypothesis.

*The adapted connection of another reference connection.* When instead the solution's connection is
$`\nabla'' = \nabla' + b \otimes J`, for the connection $`\nabla'` adapted to $`u_0` of an arbitrary
reference connection, and $`P` is any symmetric projection commuting with $`J` with
$`P \chi = \alpha u_0`, the same argument bounds $`\int |\bar\partial_b \alpha|^2` by
$`(8 C^2 / r) \left(\int |\nabla''\varphi|^2 + \int |\varphi|^2\right)`. Here
$`\nabla''\varphi = L u_0 + \alpha \nabla'u_0`, so
$`|\nabla''\varphi|^2 \le 8 |L|^2 + 8 |\nabla'u_0|^2 |\varphi|^2`
({name}`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`), and a bound
$`|\nabla'u_0| \le c_0` takes the place of the bound $`c_1` on $`\nabla P`: the same absorption
gives
$`\int |\bar\partial_b \alpha|^2 \le (1024 C^2 / r) \left(\int |\partial_b \alpha|^2 + (c_0^2 + 1) \operatorname{Vol}(M)\right)`.

## Main results

* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero)}`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero`:
  Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero)}`sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero`:
  its norm form
  $`\|\bar\partial_a \alpha\|_2 \le (32 C / \sqrt{r}) \left(\|\partial_a \alpha\|_2 + \sqrt{(c_1^2 + 1) \operatorname{Vol}(M)}\right)`.
* {forward}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`:
  when the solution's connection is the connection adapted to $`u_0`
  ({name}`CovariantDerivative.unitSectionConnection`) of another reference connection, twisted by a
  real one-form $`b`, and $`P \chi = f u_0 + g J u_0` for an arbitrary projection $`P`,
  $`\int |\bar\partial_b \alpha|^2 + (r / 16) \int |\beta|^2 \le (8 C^2 / r) \left(\int |\nabla''\varphi|^2 + \int |\varphi|^2\right)`
  for $`8 C \le r`, with the Hilbert–Schmidt norm of $`\nabla''\varphi` on the right.
* {forward}`TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_of_unitSectionConnection`: its norm form
  $`\|\bar\partial_b \alpha\|_2 \le (2 \sqrt{2} C / \sqrt{r}) \left(\|\nabla''\varphi\|_2 + \sqrt{2 \operatorname{Vol}(M)}\right)`.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection)}`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection`:
  Taubes's bound in this setting,
  $`\int |\bar\partial_b \alpha|^2 \le (1024 C^2 / r) \left(\int |\partial_b \alpha|^2 + (c_0^2 + 1) \operatorname{Vol}(M)\right)`,
  when $`|\nabla'u_0| \le c_0` for the connection $`\nabla'` adapted to $`u_0`.
* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection)}`sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection`:
  its norm form
  $`\|\bar\partial_b \alpha\|_2 \le (32 C / \sqrt{r}) \left(\|\partial_b \alpha\|_2 + \sqrt{(c_0^2 + 1) \operatorname{Vol}(M)}\right)`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MeasureTheory TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### The $`L^2` bound for solutions -/

section Global

variable [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ F V]
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  {e : OrthonormalBasis (Fin 4) ℝ U} {J₀ : AlmostComplexStructure U}
  (he₀ : J₀ (e 0) = e 1) (he₂ : J₀ (e 2) = e 3)
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  (hτJ : ∀ x a, τ x (JT x a) = J₀ (τ x a))
  {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
  (hcan : ∀ x v, c x (JT x v) (u x) = J x (c x v (u x)))
  (hu₀ : ∀ x, κ x (u x) ∈ positiveHalfSpinors o ρ)
  (hphase : ∀ x, cov.phaseForm J u x = 0) (hD₀ : ∀ x, cov.diracOperator c u x = 0)
  (hPu : ∀ x s, P x s = ⟪u x, s⟫ • u x + ⟪J x (u x), s⟫ • J x (u x))
  {L D : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hL : ∀ x w, L x w =
    ⟨mvfderiv I (fun y ↦ ⟪u y, σ y⟫) x w - θ.val x ![w] * ⟪J x (u x), σ x⟫,
      mvfderiv I (fun y ↦ ⟪J y (u y), σ y⟫) x w + θ.val x ![w] * ⟪u x, σ x⟫⟩)
  (hDL : ∀ x w, D x w = (L x w + Complex.I * L x (JT x w)) / 2)

variable [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleDBarBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- *Absorption.* If $`Z \ge 0` satisfies $`Z \le (8 C^2 / r) (64 T + 64 Z + (64 c_1^2 + 2) V)` with
$`V \ge 0` and $`1024 C^2 \le r`, then $`Z \le (1024 C^2 / r) (T + (c_1^2 + 1) V)`. -/
private theorem le_div_mul_add_of_le_div_mul {Z T V c₁ C : ℝ} (hr : 0 < r)
    (hCr : 1024 * C ^ 2 ≤ r) (hZ0 : 0 ≤ Z) (hV : 0 ≤ V)
    (hZ : Z ≤ 8 * C ^ 2 / r * (64 * T + 64 * Z + (64 * c₁ ^ 2 + 2) * V)) :
    Z ≤ 1024 * C ^ 2 / r * (T + (c₁ ^ 2 + 1) * V) := by
  have hsmall : 512 * C ^ 2 / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have hZZ : 512 * C ^ 2 / r * Z ≤ Z / 2 := by nlinarith
  have hrest : 0 ≤ 496 * (C ^ 2 / r) * V := by positivity
  have h₁ : 8 * C ^ 2 / r * (64 * T + 64 * Z + (64 * c₁ ^ 2 + 2) * V) =
      512 * C ^ 2 / r * T + 512 * C ^ 2 / r * Z + 8 * C ^ 2 / r * ((64 * c₁ ^ 2 + 2) * V) := by
    ring
  have h₂ : 1024 * C ^ 2 / r * (T + (c₁ ^ 2 + 1) * V) =
      2 * (512 * C ^ 2 / r * T) + 2 * (8 * C ^ 2 / r * ((64 * c₁ ^ 2 + 2) * V)) +
        2 * (496 * (C ^ 2 / r) * V) := by
    ring
  linarith

include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD
  hu₁ hPu hu hphase hL

/-- *The integrated bound on $`\nabla'\varphi`.* For solutions, with $`C^2 + 8 C \le r`, if
$`|\partial_a \alpha|^2` and $`|\bar\partial_a \alpha|^2` are integrable, then
$`\int |\nabla'\varphi|^2 \le 64 \int |\partial_a \alpha|^2 + 64 \int |\bar\partial_a \alpha|^2 + 64 c_1^2 \operatorname{Vol}(M)`,
for the squared Hilbert–Schmidt norm $`|\nabla'\varphi|^2` of the derivative of $`\varphi = P \chi`,
given that {lean}`P` is a symmetric projection commuting with {lean}`J`. -/
private theorem
    integral_innerCovariantDerivative_le_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero
    (hPadj : ∀ x (a b : V x), ⟪P x a, b⟫ = ⟪a, P x b⟫) (hPP : ∀ x s, P x (P x s) = P x s)
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M))
    (hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun z ↦ P z (σ z))
        (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      64 * ∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M +
        64 * ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M +
        64 * c₁ ^ 2 * riemannianTotalVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set μ := riemannianVolume I M
  have hσ2 := norm_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc
    hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have hσi : Integrable (fun x ↦ ‖σ x‖ ^ 2) μ :=
    ((contMDiff_norm_sq_bundle I ∞ F V).comp hσ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  -- Pointwise, from `∇'φ = L u + α ∇u` and `|L| ≤ |∂_a α| + |∂bar_a α|`.
  have hpt (x : M) : cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ≤
      64 * ‖L x - D x‖ ^ 2 + 64 * ‖D x‖ ^ 2 + 32 * c₁ ^ 2 * ‖σ x‖ ^ 2 := by
    have h := innerCovariantDerivative_le_of_phaseForm_eq_zero hcov
      ((hJs x).mdifferentiableAt (by simp)) (hJp x)
      (fun y ↦ inner_apply_eq_neg_inner_apply_of_isometry (κ y) (hκJ y))
      (apply_apply_eq_neg_of_isometry (κ x) (hκJ x)) ((hu x).mdifferentiableAt (by simp)) hu₁ hPu
      ((hP x).mdifferentiableAt (by simp)) (hphase x) θ ((hσ x).mdifferentiableAt (by simp))
      (hL x)
    have hE : (finrank ℝ E : ℝ) = 4 := mod_cast
      (τ x).toLinearEquiv.finrank_eq.trans (Fact.out : finrank ℝ U = 4)
    rw [hE] at h
    have hLD : ‖L x‖ ≤ ‖L x - D x‖ + ‖D x‖ := by
      simpa using norm_add_le (L x - D x) (D x)
    have hP1 : ‖cov.hom cov P x‖ ^ 2 ≤ c₁ ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) (hP₁ x) 2
    have hL2 : ‖L x‖ ^ 2 ≤ 2 * ‖L x - D x‖ ^ 2 + 2 * ‖D x‖ ^ 2 := by
      nlinarith [norm_nonneg (L x), sq_nonneg (‖L x - D x‖ - ‖D x‖)]
    nlinarith [sq_nonneg ‖σ x‖]
  have hσv : ∫ x, ‖σ x‖ ^ 2 ∂μ ≤ 2 * riemannianTotalVolume I M :=
    integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity) hσ2
  have h₁ := integral_add ((hint.const_mul 64).add (hDi.const_mul 64))
    (hσi.const_mul (32 * c₁ ^ 2))
  have h₂ := integral_add (hint.const_mul 64) (hDi.const_mul 64)
  simp only [Pi.add_apply] at h₁ h₂
  calc _ ≤ ∫ x, (64 * ‖L x - D x‖ ^ 2 + 64 * ‖D x‖ ^ 2 + 32 * c₁ ^ 2 * ‖σ x‖ ^ 2) ∂μ :=
        integral_mono (((cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hint.const_mul _).add (hDi.const_mul _)).add (hσi.const_mul _)) hpt
    _ = 64 * ∫ x, ‖L x - D x‖ ^ 2 ∂μ + 64 * ∫ x, ‖D x‖ ^ 2 ∂μ +
        32 * c₁ ^ 2 * ∫ x, ‖σ x‖ ^ 2 ∂μ := by
      rw [h₁, h₂, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith [sq_nonneg c₁]

include he₀ he₂ hτJ hcan hu₀ hD₀ hDL

/-- *The $`L^2` bound on $`\beta` controls $`\bar\partial_a \alpha`.* For solutions, with
$`8 C \le r`, if {lean}`P` is a symmetric projection commuting with {lean}`J` and
$`|\bar\partial_a \alpha|^2` is integrable, then
$`\int |\bar\partial_a \alpha|^2 \le (8 C^2 / r) \left(\int |\nabla'\varphi|^2 + \int |\varphi|^2\right)`
for $`\varphi = P \chi`, from the pointwise bound $`|\bar\partial_a \alpha|^2 \le |\nabla'\beta|^2`
and the $`L^2` bound on $`\beta = \chi - P \chi`. -/
private theorem integral_norm_sq_le_div_mul_of_diracOperator_eq_zero
    (hPadj : ∀ x (a b : V x), ⟪P x a, b⟫ = ⟪a, P x b⟫) (hPP : ∀ x s, P x (P x s) = P x s)
    (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x)) {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hCr : 8 * C ≤ r)
    (hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r * (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
        ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set μ := riemannianVolume I M
  have hB := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero
    o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ
    hP₁ hP₂ hR hη hD hC hr hCr
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section (hP.clm_bundle_apply hσ)
  -- `|∂bar_a α|² ≤ |∇'β|²` pointwise, from the projected Dirac equation.
  have hZβ := integral_mono hDi
    (((contMDiff_innerCovariantDerivative _ hβ hβ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun x ↦ norm_sq_le_innerCovariantDerivative_of_diracOperator_eq_zero hQ he₀ he₂ hρ
      ((hJs x).mdifferentiableAt (by simp)) (hJp x) ((hu x).mdifferentiableAt (by simp)) (hu₁ x)
      (hcan x) (τ x) (κ x) (hκc x) (hκJ x) (hτJ x) (hu₀ x) (hphase x) (hD₀ x) hPu
      ((hP x).mdifferentiableAt (by simp)) θ ((hσ x).mdifferentiableAt (by simp)) (hD x) (hL x)
      (hDL x)
  have h16 : 0 ≤ r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ := by
    have := integral_nonneg (μ := μ) (f := fun x ↦ ‖σ x - P x (σ x)‖ ^ 2) fun x ↦ by positivity
    positivity
  linarith

/-- *Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions.* On a compact manifold without
boundary, let $`\chi` solve the Dirac equation of $`\nabla' = \nabla + \theta \otimes J` and the
large-parameter curvature equation, as in
{name}`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, where the reference
connection $`\nabla` is adapted to a smooth unit section {lean}`u` of the canonical line,
$`D_\nabla u = 0`, and {lean}`P` is the projection onto $`\mathbb{C} u`. Write
$`\alpha = \langle u, \chi \rangle + i \langle J u, \chi \rangle`, let
$`L = d\alpha + i \theta \alpha` be its covariant derivative and {lean}`D` the complex-antilinear
part of {lean}`L`, so that $`D = \bar\partial_a \alpha` and $`L - D = \partial_a \alpha`. If
$`\partial_a \alpha` is square integrable, $`C \ge 2 n c_1 + c_2 + K + (\sqrt{2} / 2) K_{\eta}`,
$`0 < r` and $`1024 C^2 + 8 C \le r`, then

$`\int |\bar\partial_a \alpha|^2 \le (1024 C^2 / r) \left(\int |\partial_a \alpha|^2 + (c_1^2 + 1) \operatorname{Vol}(M)\right)`

for the Riemannian volume, with operator norms. -/
theorem integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M ≤
      1024 * C ^ 2 / r * (∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M +
        (c₁ ^ 2 + 1) * riemannianTotalVolume I M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr' : C ^ 2 + 8 * C ≤ r := by nlinarith
  -- If `|∂bar_a α|²` is not integrable, its integral vanishes.
  by_cases hDi : Integrable (fun x ↦ ‖D x‖ ^ 2) μ; swap
  · rw [integral_undef hDi]
    have := riemannianTotalVolume_nonneg (I := I) (M := M)
    positivity
  -- `P` is a symmetric projection commuting with `J`.
  have hJ (x : M) := inner_apply_eq_neg_inner_apply_of_isometry (κ x) (hκJ x)
  have hJJ (x : M) := apply_apply_eq_neg_of_isometry (κ x) (hκJ x)
  have hPadj (x : M) := inner_apply_eq_inner_apply_of_apply_eq_inner_smul_add (hPu x)
  have hPP (x : M) :=
    apply_apply_eq_apply_of_apply_eq_inner_smul_add (hJ x) (hPu x) (hJJ x) (hu₁ x)
  have hPJ (x : M) := comp_eq_comp_of_apply_eq_inner_smul_add (hJ x) (hPu x) (hJJ x)
  -- `|P χ|² ≤ |χ|² ≤ 2`.
  have hPσ := norm_apply_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr'
  -- `∫ |∂bar_a α|² ≤ (8 C² / r) (∫ |∇'φ|² + ∫ |φ|²)`, and `∫ |∇'φ|²` is bounded through `L`.
  have hZ := integral_norm_sq_le_div_mul_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl
    hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD he₀ he₂ hτJ hu hu₁ hcan hu₀
    hphase hD₀ hPu hL hDL hPadj hPP hPJ hC hr (by nlinarith) hDi
  have hφ :=
    integral_innerCovariantDerivative_le_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero o
      hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη
      hD hu hu₁ hphase hPu hL hPadj hPP hPJ hC hr hCr' hint hDi
  have hφv : ∫ x, ‖P x (σ x)‖ ^ 2 ∂μ ≤ 2 * riemannianTotalVolume I M :=
    integral_le_mul_riemannianTotalVolume (fun _ ↦ by positivity) hPσ
  -- Absorb the multiple of `∫ |∂bar_a α|²` on the right.
  refine le_div_mul_add_of_le_div_mul hr (by nlinarith) (integral_nonneg fun _ ↦ by positivity)
    riemannianTotalVolume_nonneg (hZ.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- *Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions, in norm form.* Under the
hypotheses of TauCeti.SeibergWitten.
{name}`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero`,

$`\|\bar\partial_a \alpha\|_2 \le (32 C / \sqrt{r}) \left(\|\partial_a \alpha\|_2 + \sqrt{(c_1^2 + 1) \operatorname{Vol}(M)}\right)`,

with $`L^2` norms written $`\sqrt{\int |f|^2}`. This is Taubes's estimate
$`\|\bar\partial_a \alpha\|_2 \le C' r^{-1/2} (\|\partial_a \alpha\|_2 + 1)` with
$`C' = 32 C \max\left(1, \sqrt{(c_1^2 + 1) \operatorname{Vol}(M)}\right)`. -/
theorem sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_diracOperator_eq_zero {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - D x‖ ^ 2) (riemannianVolume I M)) :
    √(∫ x, ‖D x‖ ^ 2 ∂riemannianVolume I M) ≤
      32 * C / √r * (√(∫ x, ‖L x - D x‖ ^ 2 ∂riemannianVolume I M) +
        √((c₁ ^ 2 + 1) * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have h := integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_diracOperator_eq_zero o hQ hkl
    hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPκ hP₁ hP₂ hR hη hD he₀ he₂
    hτJ hu hu₁ hcan hu₀ hphase hD₀ hPu hL hDL hC hr hCr hint
  exact Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) (h.trans_eq (by ring))

end Global

/-! ### The bound in terms of $`\nabla''\varphi`, for the adapted connection twisted by a one-form
-/

section UnitSectionConnection

variable [FiniteDimensional ℂ W] [IsContMDiffRiemannianBundle I ∞ F V]
  [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDBarBound :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  (hcov : cov.IsMetricCompatible) (θ : SmoothForm I M ℝ 1)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
  (hJp : ∀ x, cov.hom cov J x = 0)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → MDiff (T% (fun y ↦ c y (v y) (s y))))
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
    CMDiff ∞ (T% s) → ∀ x w, cov (fun y ↦ c y (v y) (s y)) x w =
      c x (leviCivitaConnection I M v x w) (s x) + c x (v x) (cov s x w))
  (τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : Π x : M, V x ≃ₗᵢ[ℝ] W)
  (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s) {G : M → ⋀[ℝ]^2 U}
  (hG : ∀ x u v, ⟪G x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x v]⟫ = mextDeriv θ.val x ![u, v])
  {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
  {χ₀ : M → positiveHalfSpinors o ρ} (hχ₀ : ∀ x, κ x (σ x) = χ₀ x) {r : ℝ}
  {Ω η : M → ⋀[ℝ]^2 U}
  (hF : ∀ x, G x + o.hodgeStar hkl (G x) =
    r • (quadraticTwoForm o ρ hkl (χ₀ x) : ⋀[ℝ]^2 U) - (r / 4) • Ω x + η x)
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫ = ⟪u, P x v⟫) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  (hPκ : ∀ x, κ x (P x (σ x)) = cliffordProjection o ρ (Ω x) (χ₀ x))
  {c₁ c₂ K Kη : ℝ} (hP₁ : ∀ x, ‖cov.hom cov P x‖ ≤ c₁)
  (hP₂ : ∀ x, ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) P x‖ ≤ c₂)
  (hR : ∀ x (s : V x), ‖(2 : ℝ)⁻¹ • ∑ i, ∑ j,
    c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (c x (stdOrthonormalBasis ℝ (TangentSpace I x) j)
        (cov.curvatureTensor x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) s))‖ ≤ K * ‖s‖)
  (hη : ∀ x, ‖η x‖ ≤ Kη)
  (hD : ∀ x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ x = 0)
  {e : OrthonormalBasis (Fin 4) ℝ U} {J₀ : AlmostComplexStructure U}
  (he₀ : J₀ (e 0) = e 1) (he₂ : J₀ (e 2) = e 3)
  {cov₀ : _root_.CovariantDerivative I F V} (hJ₀ : ∀ x, cov₀.hom cov₀ J x = 0)
  {JT : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {u : Π y : M, V y} (hu : MDiff (T% u)) (hu₁ : ∀ x, ‖u x‖ = 1)
  (hcan : ∀ x v, c x (JT x v) (u x) = J x (c x v (u x)))
  (hτJ : ∀ x a, τ x (JT x a) = J₀ (τ x a)) (hu₀ : ∀ x, κ x (u x) ∈ positiveHalfSpinors o ρ)
  (hDu : ∀ x, (cov₀.unitSectionConnection J u).diracOperator c u x = 0)
  {b : Π x : M, TangentSpace I x →L[ℝ] ℝ}
  (hb : ∀ (s : Π y : M, V y) x w, cov.addOneForm (smulRightOneForm θ J) s x w =
    cov₀.unitSectionConnection J u s x w + b x w • J x (s x))
  {f g : M → ℝ} (hf : MDiff f) (hg : MDiff g)
  (hPσ : ∀ x, P x (σ x) = f x • u x + g x • J x (u x))
  {L Dbar : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hL : ∀ x w, L x w = ⟨mvfderiv I f x w - b x w * g x, mvfderiv I g x w + b x w * f x⟩)
  (hDbar : ∀ x w, Dbar x w = (L x w + Complex.I * L x (JT x w)) / 2)
include hQ hkl hρ h₂ hcov hJs hJp hcl hcd hJc hcomp hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
  hP₂ hR hη hD he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar

/-- *Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions, with $`\nabla''\varphi`.*
Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_sq_le_one_add_div_of_diracOperator_eq_zero`, on a compact manifold
without boundary, suppose that the twisted connection $`\nabla'' = \nabla + b' \otimes J` of the
solution is the connection adapted to a unit section $`u_0` of the canonical line, twisted by a real
one-form {lean}`b`, that $`D_{A_0} u_0 = 0` everywhere for the adapted connection, and that
$`\varphi = P \chi = f u_0 + g J u_0`. Then the complex-antilinear part $`D` of the covariant
derivative $`d\alpha + i b \alpha` of $`\alpha = f + i g` and the component $`\beta = \chi - P \chi`
satisfy, for $`0 < r` and $`8 C \le r`,

$`\int |D|^2 + (r / 16) \int |\beta|^2 \le (8 C^2 / r) \left(\int |\nabla''\varphi|^2 + \int |\varphi|^2\right)`

for the Riemannian volume, with $`|\nabla''\varphi|^2` the squared Hilbert–Schmidt norm
({name}`CovariantDerivative.innerCovariantDerivative`). -/
theorem integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r) (hCr : 8 * C ≤ r) :
    ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
      r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂riemannianVolume I M ≤
      8 * C ^ 2 / r *
        (∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M +
          ∫ x, ‖P x (σ x)‖ ^ 2 ∂riemannianVolume I M) := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  have hβ : CMDiff ∞ (T% (fun y ↦ σ y - P y (σ y))) := hσ.sub_section (hP.clm_bundle_apply hσ)
  -- Pointwise, `|D|²` is at most the squared Hilbert–Schmidt norm of `∇''β`.
  have hpt (x : M) : ‖Dbar x‖ ^ 2 ≤
      cov'.innerCovariantDerivative (fun z ↦ σ z - P z (σ z)) (fun z ↦ σ z - P z (σ z)) x := by
    have hsplit : f • u + g • (fun y ↦ J y (u y)) + (fun z ↦ σ z - P z (σ z)) = σ := by
      funext y
      simp [hPσ y]
    refine norm_sq_le_innerCovariantDerivative_of_diracOperator_add_eq_zero hQ he₀ he₂ hρ
      ((hJs x).mdifferentiableAt (by simp)) (hJ₀ x) (hu x) (hu₁ x) (hcan x) (τ x) (κ x) (hκc x)
      (hκJ x) (hτJ x) (hu₀ x) (hDu x) (fun s w ↦ hb s x w) (hf x) (hg x)
      ((hβ x).mdifferentiableAt (by simp)) ?_ (hL x) (hDbar x)
    rw [hsplit]
    exact hD x
  have hint := integral_mono_of_nonneg (μ := riemannianVolume I M)
    (.of_forall fun _ ↦ by positivity)
    ((cov'.contMDiff_innerCovariantDerivative hβ hβ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (.of_forall hpt)
  have h := integral_innerCovariantDerivative_add_mul_integral_norm_sq_le_of_diracOperator_eq_zero o
    hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁
    hP₂ hR hη hD hC hr hCr
  linarith

/-- *Taubes's $`L^2` bound on $`\bar\partial_a \alpha` for solutions, with $`\nabla''\varphi`, in
norms.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
with $`0 < r` and $`C^2 + 8 C \le r`,

$`\|D\|_2 \le (2 \sqrt{2} C / \sqrt{r}) \left(\|\nabla''\varphi\|_2 + \sqrt{2 \operatorname{Vol}(M)}\right)`,

with $`\|\nabla''\varphi\|_2` the $`L^2` norm of the Hilbert–Schmidt norm of $`\nabla''\varphi`: the
coarse bound $`|\chi|^2 \le 1 + (C^2 + 8 C) / r \le 2` bounds $`\|\varphi\|_2^2` by
$`2 \operatorname{Vol}(M)`. This is Taubes's estimate
$`\|\bar\partial_a \alpha\|_2 \le C' r^{-1/2} (\|\partial_a \alpha\|_2 + 1)` with
$`\|\nabla''\varphi\|_2` in place of $`\|\partial_a \alpha\|_2`; the comparison of the two, through
a bound on the derivative of $`u_0`, is TauCeti.SeibergWitten.
{forward}`sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection`. -/
theorem sqrt_integral_norm_sq_le_of_unitSectionConnection {C : ℝ}
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hrK : C ^ 2 + 8 * C ≤ r) :
    √(∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M) ≤
      2 * √2 * C / √r *
        (√(∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
            (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
          √(2 * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr : 8 * C ≤ r := by nlinarith [sq_nonneg C]
  -- `∫ |φ|² ≤ 2 Vol M`, from the coarse bound `|χ|² ≤ 1 + (C² + 8 C) / r ≤ 2`.
  have hφ := integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hC hr hrK
  have hZ := integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hC hr hCr
  have hβ0 : 0 ≤ r / 16 * ∫ y, ‖σ y - P y (σ y)‖ ^ 2 ∂riemannianVolume I M :=
    mul_nonneg (by positivity) (integral_nonneg fun y ↦ by positivity)
  refine Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  calc _ ≤ 8 * C ^ 2 / r * ((∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative
          (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ∂riemannianVolume I M) +
        ∫ y, ‖P y (σ y)‖ ^ 2 ∂riemannianVolume I M) := by linarith
    _ ≤ _ := by
      rw [show 2 ^ 2 * 2 * C ^ 2 = 8 * C ^ 2 by ring]
      gcongr

omit he₀ he₂ hcan hτJ hu₀ hDu hDbar in
/-- *The integrated bound on $`\nabla''\varphi`.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
let $`|\nabla'u_0| \le c_0` everywhere, in operator norm, for the connection $`\nabla'` adapted to
$`u_0`. For $`C^2 + 8 C \le r`, if $`|\partial_b \alpha|^2` and $`|\bar\partial_b \alpha|^2` are
integrable, then
$`\int |\nabla''\varphi|^2 \le 16 \int |\partial_b \alpha|^2 + 16 \int |\bar\partial_b \alpha|^2 + 16 c_0^2 \operatorname{Vol}(M)`,
from the pointwise bound $`|\nabla''\varphi|^2 \le 8 |L|^2 + 8 c_0^2 |\varphi|^2` and the coarse
bound $`|\varphi|^2 \le 2`. -/
private theorem integral_innerCovariantDerivative_le_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M))
    (hDi : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, (cov.addOneForm (smulRightOneForm θ J)).innerCovariantDerivative (fun z ↦ P z (σ z))
        (fun z ↦ P z (σ z)) x ∂riemannianVolume I M ≤
      16 * ∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M +
        16 * ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M +
        16 * c₀ ^ 2 * riemannianTotalVolume I M := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set μ := riemannianVolume I M
  have hφ : CMDiff ∞ (T% (fun y ↦ P y (σ y))) := hP.clm_bundle_apply hσ
  have hφe : (fun y ↦ P y (σ y)) = f • u + g • fun y ↦ J y (u y) := funext hPσ
  -- `|P χ|² ≤ |χ|² ≤ 2`, from the coarse bound.
  have hφ2 := norm_apply_sq_le_two_of_diracOperator_eq_zero o hQ hkl hρ h₂ hcov θ hJs hJp hcl hcd
    hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hC hr hCr
  -- Pointwise, from `∇''φ = L u₀ + α ∇'u₀` and `|L| ≤ |∂_b α| + |∂bar_b α|`.
  have hpt (x : M) : cov'.innerCovariantDerivative (fun z ↦ P z (σ z)) (fun z ↦ P z (σ z)) x ≤
      16 * ‖L x - Dbar x‖ ^ 2 + 16 * ‖Dbar x‖ ^ 2 + 16 * c₀ ^ 2 := by
    have h := innerCovariantDerivative_smul_add_smul_le ((hJs x).mdifferentiableAt (by simp))
      (hJ₀ x) (inner_apply_eq_neg_inner_apply_of_isometry (κ x) (hκJ x))
      (apply_apply_eq_neg_of_isometry (κ x) (hκJ x)) (hu x) (hu₁ x) (fun s w ↦ hb s x w)
      (hf x) (hg x) (hL x)
    rw [← hφe] at h
    have hE : (finrank ℝ E : ℝ) = 4 := mod_cast
      (τ x).toLinearEquiv.finrank_eq.trans (Fact.out : finrank ℝ U = 4)
    rw [hE] at h
    have hLD : ‖L x‖ ≤ ‖L x - Dbar x‖ + ‖Dbar x‖ := by
      simpa using norm_add_le (L x - Dbar x) (Dbar x)
    have hL2 : ‖L x‖ ^ 2 ≤ 2 * ‖L x - Dbar x‖ ^ 2 + 2 * ‖Dbar x‖ ^ 2 := by
      nlinarith [norm_nonneg (L x), sq_nonneg (‖L x - Dbar x‖ - ‖Dbar x‖)]
    have hdx : ‖cov₀.unitSectionConnection J u u x‖ ^ 2 ≤ c₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hdu x) 2
    have hdu2 := mul_le_mul hdx (hφ2 x) (sq_nonneg _) (sq_nonneg c₀)
    nlinarith
  have h₁ := integral_add ((hint.const_mul 16).add (hDi.const_mul 16))
    (integrable_const (μ := μ) (16 * c₀ ^ 2))
  have h₂ := integral_add (hint.const_mul 16) (hDi.const_mul 16)
  simp only [Pi.add_apply] at h₁ h₂
  calc _ ≤ ∫ x, (16 * ‖L x - Dbar x‖ ^ 2 + 16 * ‖Dbar x‖ ^ 2 + 16 * c₀ ^ 2) ∂μ :=
        integral_mono (((cov'.contMDiff_innerCovariantDerivative hφ hφ).continuous
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (((hint.const_mul _).add (hDi.const_mul _)).add (integrable_const _)) hpt
    _ = _ := by
      rw [h₁, h₂, integral_const_mul, integral_const_mul, integral_const_riemannianVolume]

/-- *Taubes's $`L^2` bound on $`\bar\partial_b \alpha` for the adapted connection twisted by a
one-form.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`,
let $`|\nabla'u_0| \le c_0` everywhere, in operator norm, for the connection $`\nabla'` adapted to
$`u_0`. If $`\partial_b \alpha = L - D` is square integrable, $`0 < r` and $`1024 C^2 + 8 C \le r`,
then

$`\int |\bar\partial_b \alpha|^2 \le (1024 C^2 / r) \left(\int |\partial_b \alpha|^2 + (c_0^2 + 1) \operatorname{Vol}(M)\right)`

for the Riemannian volume, with operator norms. The comparison with
{name}`TauCeti.SeibergWitten.integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection`
is $`|\nabla''\varphi|^2 \le 8 |L|^2 + 8 c_0^2 |\varphi|^2`, since
$`\nabla''\varphi = L u_0 + \alpha \nabla'u_0`
({name}`TauCeti.SeibergWitten.innerCovariantDerivative_smul_add_smul_le`), and the multiple of
$`\int |\bar\partial_b \alpha|^2` that $`L = \partial_b \alpha + \bar\partial_b \alpha` brings to
the right is absorbed for large {lean}`r`. -/
theorem integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M)) :
    ∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M ≤
      1024 * C ^ 2 / r * (∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M +
        (c₀ ^ 2 + 1) * riemannianTotalVolume I M) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  set μ := riemannianVolume I M
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have hCr' : C ^ 2 + 8 * C ≤ r := by nlinarith
  -- If `|∂bar_b α|²` is not integrable, its integral vanishes.
  by_cases hDi : Integrable (fun x ↦ ‖Dbar x‖ ^ 2) μ; swap
  · rw [integral_undef hDi]
    have := riemannianTotalVolume_nonneg (I := I) (M := M)
    positivity
  -- `∫ |∂bar_b α|² ≤ (8 C² / r) (∫ |∇''φ|² + ∫ |φ|²)`, and `∫ |∇''φ|²` is bounded through `L`.
  have hZ := integral_norm_sq_add_mul_integral_norm_sq_le_of_unitSectionConnection o hQ hkl hρ h₂
    hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD
    he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hC hr (by nlinarith)
  have hφ := integral_innerCovariantDerivative_le_of_unitSectionConnection o hQ hkl hρ h₂ hcov θ
    hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη hD hJ₀
    hu hu₁ hb hf hg hPσ hL hdu hC hr hCr' hint hDi
  have hφv := integral_norm_sq_le_two_mul_riemannianTotalVolume_of_diracOperator_eq_zero o hQ hkl hρ
    h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR hη
    hD hC hr hCr'
  have hβ0 : 0 ≤ r / 16 * ∫ x, ‖σ x - P x (σ x)‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hT : 0 ≤ ∫ x, ‖L x - Dbar x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hZ0 : 0 ≤ ∫ x, ‖Dbar x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  have hV := riemannianTotalVolume_nonneg (I := I) (M := M)
  -- Absorb the multiple of `∫ |∂bar_b α|²` on the right.
  refine le_div_mul_add_of_le_div_mul hr (by nlinarith) hZ0 hV ((le_of_add_le_of_nonneg_left
    hZ hβ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  nlinarith [mul_nonneg (sq_nonneg c₀) hV]

/-- *Taubes's $`L^2` bound on $`\bar\partial_b \alpha` for the adapted connection twisted by a
one-form, in norm form.* Under the hypotheses of TauCeti.SeibergWitten.
{name}`integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection`,

$`\|\bar\partial_b \alpha\|_2 \le (32 C / \sqrt{r}) \left(\|\partial_b \alpha\|_2 + \sqrt{(c_0^2 + 1) \operatorname{Vol}(M)}\right)`,

with $`L^2` norms written $`\sqrt{\int |f|^2}`. This is Taubes's estimate
$`\|\bar\partial_a \alpha\|_2 \le C' r^{-1/2} (\|\partial_a \alpha\|_2 + 1)` with
$`C' = 32 C \max\left(1, \sqrt{(c_0^2 + 1) \operatorname{Vol}(M)}\right)`. -/
theorem sqrt_integral_norm_sq_le_div_mul_sqrt_add_sqrt_of_unitSectionConnection {C c₀ : ℝ}
    (hdu : ∀ x, ‖cov₀.unitSectionConnection J u u x‖ ≤ c₀)
    (hC : 2 * finrank ℝ E * c₁ + c₂ + (K + √2 / 2 * Kη) ≤ C) (hr : 0 < r)
    (hCr : 1024 * C ^ 2 + 8 * C ≤ r)
    (hint : Integrable (fun x ↦ ‖L x - Dbar x‖ ^ 2) (riemannianVolume I M)) :
    √(∫ x, ‖Dbar x‖ ^ 2 ∂riemannianVolume I M) ≤
      32 * C / √r * (√(∫ x, ‖L x - Dbar x‖ ^ 2 ∂riemannianVolume I M) +
        √((c₀ ^ 2 + 1) * riemannianTotalVolume I M)) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hC0 : 0 ≤ C := nonneg_of_two_mul_finrank_mul_add_add_le o h₂ κ hP₁ hP₂ hR hη x₀ hC
  have h := integral_norm_sq_le_div_mul_integral_norm_sub_sq_add_of_unitSectionConnection o hQ hkl
    hρ h₂ hcov θ hJs hJp hcl hcd hJc hcomp τ κ hκc hκJ hG hσ hχ₀ hF hP hPadj hPP hPJ hPκ hP₁ hP₂ hR
    hη hD he₀ he₂ hJ₀ hu hu₁ hcan hτJ hu₀ hDu hb hf hg hPσ hL hDbar hdu hC hr hCr hint
  exact Real.sqrt_le_div_sqrt_mul_add_sqrt hr.le (by positivity) (h.trans_eq (by ring))

end UnitSectionConnection

end TauCeti.SeibergWitten
