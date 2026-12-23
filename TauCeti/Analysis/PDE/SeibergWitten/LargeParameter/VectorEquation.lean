/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.ScalarOneForm
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Weitzenbock
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.OrthonormalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's vector equation for the large-parameter equations on a manifold

On a symplectic four-manifold Taubes writes a solution of the Seiberg–Witten equations perturbed by
$`r \omega` through its normalized spinor $`\chi = \varphi + \beta`, $`\varphi = P_{\alpha} \chi` on
the canonical line and $`\beta = P_{\beta} \chi` on its complement. His coarse pointwise bounds rest
on a second-order equation of Ginzburg–Landau type for the whole spinor,

$`\nabla^* \nabla \chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \mathfrak{r} = 0`,
$`|\mathfrak{r}| \le K |\chi|`,

the hypothesis heq of the projected Weitzenböck inequalities
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Weitzenbock")}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_canonical`,
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Weitzenbock")}`TauCeti.SeibergWitten.neg_laplaceBeltrami_norm_sq_div_two_add_le_complement`).
In a flat chart this equation is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock")}`TauCeti.SeibergWitten.sum_covariantDeriv_eq_of_add_hodgeStar_eq`.
This file derives it on a Riemannian manifold, from the Dirac equation and the curvature equation.

*Setting.* $`V` is a Riemannian vector bundle over $`M` with Clifford multiplication $`c`, a field
$`J` of complex structures commuting with $`c` (multiplication by $`i`), and a reference connection
$`\nabla` compatible with $`c` and the Levi-Civita connection, such as the spin connection of the
canonical connection $`A_0`. A connection $`A_0 + 2 i b` on the determinant line gives the spinor
connection $`\nabla' = \nabla + b \otimes J` ({name}`CovariantDerivative.smulRightOneForm`), whose
Dirac operator $`D'` satisfies the twisted Weitzenböck formula ({name}`CovariantDerivative`
{name (full := CovariantDerivative.roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero)}`roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero`):
a solution of $`D' \chi = 0` has

$`\nabla'^* \nabla' \chi + (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \chi + (1 / 2) \sum_i \sum_j db(e_i, e_j) c(e_i) c(e_j) J \chi = 0`.

The curvature $`R^{\nabla}` of the reference connection enters as a term of order zero, bounded
independently of $`r`.

*The Clifford frame.* The curvature equation is a statement about the model Clifford module: at the
point $`x` the tangent space is identified with an oriented Euclidean four-space $`U` by a linear
isometry $`\tau`, and the fibre $`V(x)` with a Hermitian Clifford module $`W` by a real linear
isometry $`\kappa` carrying $`c` to the model Clifford multiplication and $`J` to multiplication by
$`i`. For the spinor bundle of a $`\operatorname{Spin}^c` structure such a frame is the reading of
the fibre in a frame of the principal bundle. Through it, $`db` at $`x` is a two-vector $`G` of
$`U`, characterized by $`\langle G, \tau(u) \wedge \tau(v) \rangle = db(u, v)`, and $`\chi(x)` is a
positive half-spinor $`\chi_0`. Then the twisting term is the model Clifford action $`C(iG) \chi_0`
({name}`CliffordAlgebra.sum_sum_inner_smul_ι_apply_ι_apply`), and under the curvature equation
$`G + \star G = r q(\chi_0) - (r / 4) \Omega + \eta`, for any two-vector $`\Omega`, it is
$`(r / 4) (|\chi_0|^2 - 1) \chi_0 + (r / 2) P_{\beta} \chi_0 + (1 / 2) C(i\eta) \chi_0` with
$`P_{\beta} = P(-\Omega)`
({name}`TauCeti.SeibergWitten.cliffordRestriction_apply_of_add_hodgeStar_eq`). When $`\Omega` is
self-dual with $`|\Omega|^2 = 2`, such as the model two-vector of the normalized symplectic form,
$`P_{\beta}` is the orthogonal projection onto the complement of the canonical line
({name}`TauCeti.SeibergWitten.isStarProjection_cliffordProjection`). With imaginary forms indexed by
real forms as elsewhere, this curvature equation is Taubes's
$`F_A^+ = q(\Psi) + F_{A_0}^+ - i r \omega / 4 + \eta` for $`A = A_0 + 2 i b` and
$`\Psi = \sqrt{r} \chi`, since $`F_A - F_{A_0} = 2 i db` and $`2 (db)^+ = G + \star G`.

## Main results

* {forward}`TauCeti.SeibergWitten.map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply`: in a
  Clifford frame, the twisting term of the Weitzenböck formula is the model Clifford action of the
  curvature.
* {forward}`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`:
  Taubes's vector equation at a point, with the remainder
  $`\mathfrak{r} = (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \chi + \kappa^{-1}((1 / 2) C(i\eta) \chi_0)`.
* {forward}`TauCeti.SeibergWitten.norm_add_symm_cliffordRestriction_le`: the bound
  $`|\mathfrak{r}| \le (K + (\sqrt{2} / 2) |\eta|) |\chi|` on that remainder, given
  $`|(1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \chi| \le K |\chi|`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Topology

namespace TauCeti.SeibergWitten

attribute [local instance] finiteDimensional_of_finrank_four

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

/-! ### Clifford frames -/

section Frame

variable {T S : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- *The twisting term in a Clifford frame.* Let $`\tau : T \simeq U` and $`\kappa : S \simeq W`
identify a Euclidean space {lean}`T`, such as the tangent space at a point, and a space {lean}`S`
with a Clifford multiplication {lean}`c` and an endomorphism {lean}`J`, such as the fibre of a
Clifford module bundle, with a model Clifford module, carrying {lean}`c` to the model Clifford
multiplication and {lean}`J` to multiplication by $`i`. Let {lean}`G` be the two-vector of {lean}`U`
reading the two-form {lean}`F` of {lean}`T`, $`\langle G, \tau(u) \wedge \tau(v) \rangle = F(u, v)`.
Then for a positive half-spinor {lean}`χ₀ = κ s`,

$`\kappa((1 / 2) \sum_i \sum_j F(e_i, e_j) c(e_i) c(e_j) J s) = C(iG) \chi_0`

for every orthonormal basis $`e_i` of {lean}`T`: the twisting term of the Weitzenböck formula of a
Dirac operator twisted by a one-form with differential {lean}`F` is the Clifford action of
{lean}`F`. -/
theorem map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    {c : T →L[ℝ] S →L[ℝ] S} {J : S →L[ℝ] S} (τ : T ≃ₗᵢ[ℝ] U) (κ : S ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c v s) = ρ (ι Q (τ v)) (κ s)) (hκJ : ∀ s, κ (J s) = Complex.I • κ s)
    (F : T [⋀^Fin 2]→L[ℝ] ℝ) {G : ⋀[ℝ]^2 U}
    (hG : ∀ u v, ⟪G, exteriorPower.ιMulti ℝ 2 ![τ u, τ v]⟫ = F ![u, v])
    {s : S} {χ₀ : positiveHalfSpinors o ρ} (hs : κ s = χ₀)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ T) :
    κ ((2 : ℝ)⁻¹ • ∑ i, ∑ j, F ![b i, b j] • c (b i) (c (b j) (J s))) =
      (cliffordRestriction o ρ G χ₀ : W) := by
  have h := sum_sum_inner_smul_ι_apply_ι_apply ρ hQ (b.map τ) G (Complex.I • (χ₀ : W))
  simp only [OrthonormalBasis.map_apply, hG] at h
  simp only [LinearIsometryEquiv.map_smul, map_sum, hκc, hκJ, hs]
  rw [h, coe_cliffordRestriction_apply, map_smul, smul_smul,
    inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul]

/-- *The remainder of Taubes's vector equation is bounded by the spinor.* In the setting of
{forward}`TauCeti.SeibergWitten.roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero`,
if the curvature term of the reference connection satisfies
$`|(1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) s| \le K |s|`, then the remainder
$`\mathfrak{r} = (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) s + \kappa^{-1}((1 / 2) C(i\eta) \chi_0)`
satisfies $`|\mathfrak{r}| \le (K + (\sqrt{2} / 2) |\eta|) |s|`, with a constant independent of the
parameter $`r`. -/
theorem norm_add_symm_cliffordRestriction_le (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (κ : S ≃ₗᵢ[ℝ] W) {s A : S}
    {χ₀ : positiveHalfSpinors o ρ} (hχ₀ : κ s = χ₀) {K : ℝ} (hA : ‖A‖ ≤ K * ‖s‖)
    (η : ⋀[ℝ]^2 U) :
    ‖A + κ.symm ((2 : ℝ)⁻¹ • (cliffordRestriction o ρ η χ₀ : W))‖ ≤
      (K + √2 / 2 * ‖η‖) * ‖s‖ := by
  have hn : ‖s‖ = ‖χ₀‖ := by rw [← κ.norm_map, hχ₀, Submodule.norm_coe]
  have hC := norm_cliffordRestriction_apply_le o hQ hρ η χ₀
  calc _ ≤ ‖A‖ + ‖(2 : ℝ)⁻¹ • (cliffordRestriction o ρ η χ₀ : W)‖ := by
        rw [← LinearIsometryEquiv.norm_map κ.symm]
        exact norm_add_le _ _
    _ ≤ K * ‖s‖ + 2⁻¹ * (√2 * ‖η‖ * ‖χ₀‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), Submodule.norm_coe]
        gcongr
    _ = (K + √2 / 2 * ‖η‖) * ‖s‖ := by rw [hn]; ring

end Frame

/-! ### The vector equation on a manifold -/

section Weitzenbock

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

/-- *Taubes's vector equation on a manifold.* Let $`\nabla` be a smooth connection on {lean}`V`
compatible with the Clifford multiplication {lean}`c` (with $`c(v)^2 = -\langle v, v \rangle` at
{lean}`x`) and with a metric connection $`\nabla^T` on the tangent bundle whose torsion vanishes at
{lean}`x`, let {lean}`J` be a smooth field of endomorphisms commuting with {lean}`c` at {lean}`x`
and parallel along $`\chi` at {lean}`x`, and let {lean}`b` be a smooth real one-form. Suppose that
the Dirac operator of $`\nabla' = \nabla + b \otimes J` annihilates the smooth section $`\chi` near
{lean}`x`. Read {lean}`x` in a Clifford frame $`(\tau, \kappa)` of a model Clifford module, in which
$`\chi(x)` is the positive half-spinor {lean}`χ₀` and $`db` at {lean}`x` is the two-vector
{lean}`G`, and suppose that {lean}`G` satisfies the large-parameter curvature equation
$`G + \star G = r q(\chi_0) - (r / 4) \Omega + \eta` for some two-vector {lean}`Ω`. Then at
{lean}`x`

$`\nabla'^* \nabla' \chi + (r / 4) (|\chi|^2 - 1) \chi + (r / 2) \beta + \mathfrak{r} = 0`,

where $`\beta = \kappa^{-1}(P_{\beta} \chi_0)` with $`P_{\beta} = P(-\Omega)`, and
$`\mathfrak{r} = (1 / 2) \sum_i \sum_j c(e_i) c(e_j) R^{\nabla}(e_i, e_j) \chi + \kappa^{-1}((1 / 2) C(i\eta) \chi_0)`
collects the curvature of the reference connection and the forcing, for every orthonormal basis
$`e_i` of $`T_x M`. No normalization of {lean}`Ω` is needed. When {lean}`Ω` is self-dual with
$`\|\Omega\|^2 = 2`, as for the model two-vector of the normalized symplectic form, $`P_{\beta}` is
the orthogonal projection onto the complement of the canonical line
({name}`TauCeti.SeibergWitten.isStarProjection_cliffordProjection`), so $`\beta` is the component of
$`\chi` along that complement. -/
theorem roughLaplacian_add_smul_add_smul_add_eq_zero_of_diracOperator_eq_zero
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (θ : SmoothForm I M ℝ 1)
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) {x : M}
    (hcl : ∀ (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
    (hcd : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → MDiffAt (T% (fun y ↦ c y (v y) (s y))) x)
    (hJc : ∀ (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v))
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcovT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT)
    (htor : covT.torsion x = 0)
    (hcomp : ∀ {v : Π y : M, TangentSpace I y} {s : Π y : M, V y}, CMDiff ∞ (T% v) →
      CMDiff ∞ (T% s) → ∀ w, cov (fun y ↦ c y (v y) (s y)) x w =
        c x (covT v x w) (s x) + c x (v x) (cov s x w))
    (τ : TangentSpace I x ≃ₗᵢ[ℝ] U) (κ : V x ≃ₗᵢ[ℝ] W)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {G : ⋀[ℝ]^2 U}
    (hG : ∀ u v, ⟪G, exteriorPower.ιMulti ℝ 2 ![τ u, τ v]⟫ = mextDeriv θ.val x ![u, v])
    {χ₀ : positiveHalfSpinors o ρ} (hχ₀ : κ (σ x) = χ₀) {r : ℝ} {Ω η : ⋀[ℝ]^2 U}
    (hF : G + o.hodgeStar hkl G =
      r • (quadraticTwoForm o ρ hkl χ₀ : ⋀[ℝ]^2 U) - (r / 4) • Ω + η)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hD : ∀ᶠ y in 𝓝 x, (cov.addOneForm (smulRightOneForm θ J)).diracOperator c σ y = 0) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).roughLaplacian covT σ x +
        (r / 4 * (‖σ x‖ ^ 2 - 1)) • σ x +
          (r / 2) • κ.symm (cliffordProjection o ρ (-Ω) χ₀ : W) +
        ((2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x))) +
          κ.symm ((2 : ℝ)⁻¹ • (cliffordRestriction o ρ η χ₀ : W))) = 0 := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  -- The twisted Weitzenböck formula at `x`.
  have h := roughLaplacian_addOneForm_smulRightOneForm_add_add_eq_zero_of_diracOperator_eq_zero
    cov θ hJs hσ hcl hcd hJc hJ covT hcovT htor hcomp b hD
  -- Its twisting term, read in the frame, is `C(iG) χ₀`, which the curvature equation computes.
  have hB := map_inv_two_smul_sum_sum_eq_cliffordRestriction_apply o hQ τ κ hκc hκJ
    (mextDeriv θ.val x) hG hχ₀ b
  rw [cliffordRestriction_apply_of_add_hodgeStar_eq o hQ hkl hρ h₂ χ₀ hF] at hB
  rw [← LinearIsometryEquiv.eq_symm_apply] at hB
  rw [hB] at h
  have hσx : σ x = κ.symm χ₀ := by rw [← hχ₀, LinearIsometryEquiv.symm_apply_apply]
  have hn : ‖σ x‖ = ‖χ₀‖ := by rw [← κ.norm_map, hχ₀, Submodule.norm_coe]
  set A := (2 : ℝ)⁻¹ • ∑ i, ∑ j, c x (b i) (c x (b j) (cov.curvatureTensor x (b i) (b j) (σ x)))
  rw [hn, hσx]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add,
    LinearIsometryEquiv.map_smul] at h ⊢
  linear_combination (norm := module) h

end Weitzenbock

end TauCeti.SeibergWitten
