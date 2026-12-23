/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
public import TauCeti.Analysis.ODE.BoundaryValue.SpectralFlow
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential weights on the trivial strip over a chord

Let $`X` be a finite-dimensional real inner product space with an invertible skew-adjoint operator
$`J`, such as $`\mathbb{C}^n` with multiplication by $`i`, and let $`F_0` and $`F_1` be subspaces of
$`X` isotropic for $`\omega(u, v) = \langle J u, v \rangle`, with $`\dim F_0 + \dim F_1 = \dim X`,
such as two Lagrangian subspaces. For a $`J`-symmetric coefficient $`A` represented by a continuous
path $`S`, the operator

$`B = J (d/dt - A) : H_1 F_0 F_1 \to L^2((0, 1], X)`

is the asymptotic operator of the stationary Floer strip over a chord from $`F_0` to $`F_1`,
symmetric through the compact value map $`\iota : H_1 F_0 F_1 \to L^2`
({module}`TauCeti.Analysis.ODE.BoundaryValue.SpectralFlow`). Giving an end of the strip the
exponential weight $`e^{\delta s}` replaces $`B` by the shift $`B - \delta \iota`, which is again
the asymptotic operator of a chord: $`B - \delta \iota = J (d/dt - (A + \delta J^{-1}))`, the
negative of {name}`TauCeti.PathSobolev.smul_valueL_sub_compLpL_comp_boundaryValueOperator` for
$`K = J^{-1}`. Let $`\Psi_{\delta}`, the propagator {name}`TauCeti.dysonSeriesLeft` of
$`S + \delta J^{-1}` be its propagator. When $`J^2 = -1`, as for a complex structure, $`J^{-1} = -J`
and $`\Psi_{\delta}` is the propagator of $`w' = (S_t - \delta J) w`, as for the weighted asymptotic
operators of a cylinder.

This file is the chord counterpart of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow`, where the
eigenvalue multiplicities of the asymptotic operator of a loop are the dimensions of the fixed
spaces of its weighted return maps. For a chord they are dimensions of intersections of Lagrangian
subspaces. The declarations named below are in the namespace TauCeti.PathSobolev.

* *Multiplicities are intersection dimensions.* The multiplicity of $`\delta` as an eigenvalue of
  the pencil $`B x = \delta \iota x`, the dimension of the kernel of $`B - \delta \iota`, is
  $`\dim (\Psi_{\delta}(1) F_0 \cap F_1)`
  ({forward (full := TauCeti.PathSobolev.finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf)}`finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf`):
  a kernel element is a solution of $`w' = (S + \delta J^{-1}) w` starting in $`F_0` and ending in
  $`F_1`. In particular $`B - \delta \iota` is invertible exactly when $`\Psi_{\delta}(1) F_0` and
  $`F_1` are transverse
  ({forward (full := TauCeti.PathSobolev.isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff)}`isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff`).
* *Spectral flow.* For weights $`\delta_0 \le \delta_1` at which these pairs are transverse, the
  spectral flow of $`\delta \mapsto B - \delta \iota` from $`\delta_0` to $`\delta_1` is minus the
  sum of $`\dim (\Psi_{\delta}(1) F_0 \cap F_1)` over $`\delta \in (\delta_0, \delta_1)`
  ({forward (full := TauCeti.PathSobolev.domainSpectralFlow_compLpL_comp_boundaryValueOperator_sub_smul_eq_neg_finsum)}`domainSpectralFlow_compLpL_comp_boundaryValueOperator_sub_smul_eq_neg_finsum`).
* *The weighted trivial strip.* Let $`\lambda` be a continuous slope with limits $`c_-` at
  $`-\infty` and $`c_+` at $`\infty`, at which the pairs are transverse. The trajectory operator
  $`u \mapsto (\iota \circ u)' + (B - \lambda(s) \iota) u` from
  $`L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2)` to $`L^2(\mathbb{R}, L^2)`, which is
  the linearized Floer operator along the stationary strip over the chord after conjugation by a
  weight of slope $`\lambda`, is Fredholm
  ({forward (full := TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul)}`isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`)
  of index the sum of $`\dim (\Psi_c(1) F_0 \cap F_1)` over $`c \in (c_+, c_-)` minus the sum over
  $`c \in (c_-, c_+)`
  ({forward (full := TauCeti.PathSobolev.index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum`).
  So raising the weight at an end through an exceptional value lowers the index by the dimension of
  the crossed intersection.
* *Small weights at a degenerate chord.* At a degenerate chord, with $`\Psi(1) F_0 \cap F_1 \ne 0`
  for the propagator $`\Psi` of $`S`, the asymptotic operator $`B` is not invertible, so the
  unweighted trivial strip is not covered by the Fredholm theory. The exceptional weights are
  isolated
  ({forward (full := TauCeti.PathSobolev.exists_pos_forall_disjoint_map_dysonSeriesLeft)}`exists_pos_forall_disjoint_map_dysonSeriesLeft`).
  The weights $`e^{\delta |s|}`, with slopes $`-\delta` at $`-\infty` and $`\delta` at $`\infty`,
  make the trivial strip Fredholm of index $`-\dim (\Psi(1) F_0 \cap F_1)` as soon as $`\delta > 0`
  lies below every nonzero exceptional weight, since the only one crossed between $`-\delta` and
  $`\delta` is then $`0`
  ({forward (full := TauCeti.PathSobolev.index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank)}`index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank`),
  so for all small $`\delta > 0`:
  {forward (full := TauCeti.PathSobolev.exists_pos_isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul_and_index_eq_neg_finrank)}`exists_pos_isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul_and_index_eq_neg_finrank`.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, §4 and §5 (spectral flow and the operators $`J (d/dt) + S(t)` with
  Lagrangian boundary conditions).
* R. B. Lockhart and R. C. McOwen, _Elliptic differential operators on noncompact manifolds_,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) *12* (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic eigenspace).
-/

public section

noncomputable section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {J : X →L[ℝ] X} {F₀ F₁ : Submodule ℝ X} {A : Lp (X →L[ℝ] X) ∞ μ₁} {S : ℝ → X →L[ℝ] X}

/-! ### The shifted chord -/

omit [FiniteDimensional ℝ X] in
/-- The shifted coefficient $`A + \delta J^{-1}` of a {lean}`J`-symmetric coefficient is
{lean}`J`-symmetric. -/
private theorem ae_inner_add_smul_const_inverse_comm (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJinv : J.IsInvertible) (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫) (δ : ℝ) :
    ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪(A + δ • Lp.const ∞ μ₁ J.inverse) t u, J v⟫ =
      ⟪J u, (A + δ • Lp.const ∞ μ₁ J.inverse) t v⟫ := by
  filter_upwards [hSymm, Lp.coeFn_add_smul_const A δ J.inverse] with t ht h u v
  have h' : (A + δ • Lp.const ∞ μ₁ J.inverse) t = A t + δ • J.inverse := h
  simp only [h', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ht,
    inner_apply_apply_comm_of_skew_of_rightInverse hJ hJinv.self_apply_inverse]

/-! ### Multiplicities and transversality -/

variable (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
  (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
  (hdim : finrank ℝ F₀ + finrank ℝ F₁ = finrank ℝ X)
  (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
  (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)
include hJ hJinv hF₀ hF₁ hdim hA hS hSymm

/-- *Eigenvalue multiplicities of the asymptotic operator of a chord are intersection dimensions.*
Let $`B = J (d/dt - A)` be the asymptotic operator of a chord from {lean}`F₀` to {lean}`F₁` and
$`\iota : H_1 F_0 F_1 \to L^2` the value map. For every weight {lean}`δ`, the multiplicity of
{lean}`δ` as an eigenvalue of the pencil $`B x = \delta \iota x`, the dimension of the kernel of
$`B - \delta \iota`, is the dimension of $`\Psi_{\delta}(1) F_0 \cap F_1`, for the propagator
$`\Psi_{\delta}` of $`w' = (S + \delta J^{-1}) w`. -/
theorem finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf (δ : ℝ) :
    finrank ℝ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) -
        δ • valueL F₀ F₁).ker =
      finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ⊓
        F₁) := by
  have hS' : Continuous fun t ↦ S t + δ • J.inverse := hS.add continuous_const
  -- `B - δ ι = -(δ ι - B)` is the operator `J (d/dt - (A + δ J⁻¹))` of the shifted chord.
  have hshift : (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁ =
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A + δ • Lp.const ∞ μ₁ J.inverse)) := by
    refine (neg_sub (δ • valueL F₀ F₁)
      ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))).symm.trans ?_
    rw [smul_valueL_sub_compLpL_comp_boundaryValueOperator hJinv.self_apply_inverse]
    exact neg_neg (G := H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) _
  rw [hshift, ← (kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim
      (Lp.coeFn_add_smul_const_of_ae_eq hA δ J.inverse) hS'
      (ae_inner_add_smul_const_inverse_comm hJ hJinv hSymm δ)).finrank_eq]
  -- The initial values in `F₀` ending in `F₁` are carried onto `Ψ_δ(1) F₀ ∩ F₁` by the
  -- injective map `Ψ_δ(1)`.
  have hinj : Injective ((↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ∘ₗ
      F₀.subtype) :=
    (ContinuousLinearMap.isInvertible_iff_isUnit.2 (isUnit_dysonSeriesLeft hS' 1)).injective.comp
      F₀.injective_subtype
  rw [(Submodule.equivMapOfInjective _ hinj _).finrank_eq, Submodule.map_comap_eq,
    LinearMap.range_comp, Submodule.range_subtype, inf_comm]

omit hJ hF₀ hF₁ hSymm in
/-- *A weight is exceptional exactly when the weighted chord is degenerate.* The shift
$`B - \delta \iota` of the asymptotic operator $`B = J (d/dt - A)` of a chord is invertible from
{lean}`H1 F₀ F₁` onto $`L^2` exactly when $`\Psi_{\delta}(1) F_0` and {lean}`F₁` are transverse, for
the propagator $`\Psi_{\delta}` of $`w' = (S + \delta J^{-1}) w`. -/
theorem isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff (δ : ℝ) :
    ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁).IsInvertible ↔
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X)) F₁ := by
  rw [ContinuousLinearMap.isInvertible_sub_comm,
    isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator_iff hJinv
      hJinv.self_apply_inverse,
    isInvertible_boundaryValueOperator_iff (Lp.coeFn_add_smul_const_of_ae_eq hA δ J.inverse)
      (hS.add continuous_const) hdim]

/-! ### Spectral flow and the weighted trivial strip -/

/-- *The spectral flow of the weighted asymptotic operators of a chord.* Let $`B = J (d/dt - A)` be
the asymptotic operator of a chord, and let $`\delta_0 \le \delta_1` be weights at which
$`\Psi_{\delta_i}(1) F_0` and {lean}`F₁` are transverse, for the propagators $`\Psi_{\delta}` of
$`w' = (S + \delta J^{-1}) w`. Then the spectral flow of $`\delta \mapsto B - \delta \iota` from
{lean}`δ₀` to {lean}`δ₁` is minus the sum of the dimensions of $`\Psi_{\delta}(1) F_0 \cap F_1` over
$`\delta \in (\delta_0, \delta_1)`. -/
theorem domainSpectralFlow_compLpL_comp_boundaryValueOperator_sub_smul_eq_neg_finsum
    {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ₀ • J.inverse) 1) : X →ₗ[ℝ] X))
      F₁)
    (h₁ : Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + δ₁ • J.inverse) 1) : X →ₗ[ℝ] X))
      F₁) :
    domainSpectralFlow (valueL F₀ F₁)
        (fun δ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - δ • valueL F₀ F₁)
        δ₀ δ₁ =
      -∑ᶠ δ ∈ Ioo δ₀ δ₁, (finrank ℝ ↥(F₀.map
        (↑(dysonSeriesLeft (fun t ↦ S t + δ • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  have key := domainSpectralFlow_sub_smul_eq_neg_finsum (ι := valueL F₀ F₁)
    (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hδ
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 h₀)
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 h₁)
  rw [key]
  exact congrArg Neg.neg (finsum_mem_congr rfl fun δ _ ↦ by
    rw [finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf hJ hJinv hF₀
      hF₁ hdim hA hS hSymm])

/-- *The weighted trivial strip over a chord is Fredholm.* Let $`B = J (d/dt - A)` be the asymptotic
operator of a chord, and let $`\lambda` be a continuous slope with limits $`c_-` at $`-\infty` and
$`c_+` at $`\infty`, at which $`\Psi_c\pm(1) F_0` and {lean}`F₁` are transverse, for the propagators
$`\Psi_c` of $`w' = (S + c J^{-1}) w`. Then the trajectory operator
$`u \mapsto (\iota \circ u)' + (B - \lambda(s) \iota) u` from
$`L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2)` to $`L^2(\mathbb{R}, L^2)` is
Fredholm. -/
theorem isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + cbot • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (htop' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + ctop • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    {AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).IsFredholm :=
  WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul (ι := valueL F₀ F₁)
    (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hlam hbot htop
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 hbot')
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 htop')
    hAL

/-- *The index of the weighted trivial strip over a chord.* Let $`B = J (d/dt - A)` be the
asymptotic operator of a chord, and let $`\lambda` be a continuous slope with limits $`c_-` at
$`-\infty` and $`c_+` at $`\infty`, at which $`\Psi_c\pm(1) F_0` and {lean}`F₁` are transverse, for
the propagators $`\Psi_c` of $`w' = (S + c J^{-1}) w`. Then the trajectory operator
$`u \mapsto (\iota \circ u)' + (B - \lambda(s) \iota) u` from
$`L^2(\mathbb{R}, H_1 F_0 F_1) \cap W^{1,2}(\mathbb{R}, L^2)` to $`L^2(\mathbb{R}, L^2)` has index
the sum of the dimensions of $`\Psi_c(1) F_0 \cap F_1` over $`c \in (c_+, c_-)` minus their sum over
$`c \in (c_-, c_+)`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + cbot • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (htop' : Disjoint
      (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + ctop • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    (AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (finrank ℝ ↥(F₀.map
          (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  have key := WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (ι := valueL F₀ F₁) (B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
    (isCompactOperator_valueL (F₀ := F₀) (F₁ := F₁))
    (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ hSymm) hlam hbot htop
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 hbot')
    ((isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS _).2 htop')
    AL hAL
  have hk (c : ℝ) := finrank_ker_compLpL_comp_boundaryValueOperator_sub_smul_eq_finrank_map_inf
    hJ hJinv hF₀ hF₁ hdim hA hS hSymm c
  rw [key]
  simp only [hk]

/-- *Exceptional weights are isolated.* Let $`B = J (d/dt - A)` be the asymptotic operator of a
chord. There is $`\delta_0 > 0` such that every weight $`c` with $`0 < |c| < \delta_0` is
nonexceptional: $`\Psi_c(1) F_0` and {lean}`F₁` are transverse, for the propagator $`\Psi_c` of
$`w' = (S + c J^{-1}) w`. -/
theorem exists_pos_forall_disjoint_map_dysonSeriesLeft :
    ∃ δ₀ > 0, ∀ c : ℝ, c ≠ 0 → |c| < δ₀ →
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁ := by
  obtain ⟨c₀, hc₀⟩ := exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator hJ
    hJinv hF₀ hF₁ hdim hA hS hSymm
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 <| eventually_nhdsWithin_iff.1 <|
    ContinuousLinearMap.eventually_isInvertible_smul_sub
      (A := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)) isCompactOperator_valueL hc₀
      (0 : ℝ)
  exact ⟨δ₀, hδ₀, fun c hc0 hc ↦
    (isInvertible_compLpL_comp_boundaryValueOperator_sub_smul_iff hJinv hdim hA hS c).1 <|
      ContinuousLinearMap.isInvertible_sub_comm.1 <|
        hball (by rwa [Real.dist_eq, sub_zero]) hc0⟩

/-- *Weights below the spectral gap at a degenerate chord.* Let $`B = J (d/dt - A)` be the
asymptotic operator of a chord with propagator $`\Psi` of $`w' = S w`, and let $`\delta > 0` be such
that every weight $`c \ne 0` with $`|c| \le \delta` is nonexceptional. For every continuous slope
$`\lambda` with limits $`-\delta` at $`-\infty` and {lean}`δ` at $`\infty`, such as the slope of the
weight $`e^{\delta |s|}` smoothed near $`0`, the trajectory operator
$`u \mapsto (\iota \circ u)' + (B - \lambda(s) \iota) u` of the weighted trivial strip has index
$`-\dim (\Psi(1) F_0 \cap F_1)`: the only exceptional weight crossed between $`-\delta` and
{lean}`δ` is $`0`. It is Fredholm by
{name}`TauCeti.PathSobolev.isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul`. -/
theorem index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ c ∈ Icc (-δ) δ, c ≠ 0 →
      Disjoint (F₀.map (↑(dysonSeriesLeft (fun t ↦ S t + c • J.inverse) 1) : X →ₗ[ℝ] X)) F₁)
    {lam : ℝ → ℝ} (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 (-δ)))
    (htop : Tendsto lam atTop (𝓝 δ)) (AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦
      (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
      -(finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  rw [index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_finsum_sub_finsum hJ hJinv hF₀ hF₁
      hdim hA hS hSymm hlam hbot htop
      (hgap _ (left_mem_Icc.2 (neg_le_self hδ.le)) (neg_ne_zero.2 hδ.ne'))
      (hgap _ (right_mem_Icc.2 (neg_le_self hδ.le)) hδ.ne') AL hAL,
    Ioo_eq_empty_of_le (neg_le_self hδ.le), finsum_mem_empty, zero_sub,
    finsum_mem_inter_support_eq' _ _ {0} fun c hc ↦ ⟨fun hcI ↦ ?_, fun h ↦ ?_⟩,
    finsum_mem_singleton]
  · have h0 : (fun t ↦ S t + (0 : ℝ) • J.inverse) = S := funext fun t ↦ by simp
    rw [h0]
  · -- The other weights in `(-δ, δ)` contribute nothing.
    by_contra hc0
    rw [Function.mem_support, (hgap c (Ioo_subset_Icc_self hcI) hc0).eq_bot, finrank_bot,
      Nat.cast_zero] at hc
    exact hc rfl
  · rw [mem_singleton_iff.1 h]
    exact ⟨neg_lt_zero.2 hδ, hδ⟩

/-- *Small weights at a degenerate chord.* Let $`B = J (d/dt - A)` be the asymptotic operator of a
chord with propagator $`\Psi` of $`w' = S w`. There is $`\delta_0 > 0` such that for every
$`0 < \delta < \delta_0` and every continuous slope $`\lambda` with limits $`-\delta` at $`-\infty`
and $`\delta` at $`\infty`, such as the slope of the weight $`e^{\delta |s|}` smoothed near $`0`,
the trajectory operator $`u \mapsto (\iota \circ u)' + (B - \lambda(s) \iota) u` of the weighted
trivial strip is Fredholm of index $`-\dim (\Psi(1) F_0 \cap F_1)`. -/
theorem
    exists_pos_isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul_and_index_eq_neg_finrank :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ lam : ℝ → ℝ, Continuous lam → Tendsto lam atBot (𝓝 (-δ)) →
      Tendsto lam atTop (𝓝 δ) → ∀ AL : Lp (H1 F₀ F₁ →L[ℝ] Lp X 2 μ₁) ∞ μ₀,
        AL =ᵐ[μ₀] (fun s ↦
          (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) - lam s • valueL F₀ F₁) →
        (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).IsFredholm ∧
          (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) (valueL F₀ F₁) AL).index =
            -(finrank ℝ ↥(F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ⊓ F₁) : ℤ) := by
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_pos_forall_disjoint_map_dysonSeriesLeft hJ hJinv hF₀ hF₁ hdim
    hA hS hSymm
  refine ⟨δ₀, hδ₀, fun δ hδ lam hlam hbot htop AL hAL ↦ ?_⟩
  -- Every weight in `[-δ, δ]` other than `0` is nonexceptional.
  have hgap' (c : ℝ) (hc : c ∈ Icc (-δ) δ) (hc0 : c ≠ 0) :=
    hgap c hc0 ((abs_le.2 hc).trans_lt hδ.2)
  exact ⟨isFredholm_familyDomainTrajectoryOperator_valueL_sub_smul hJ hJinv hF₀ hF₁ hdim hA hS
    hSymm hlam hbot htop (hgap' _ (left_mem_Icc.2 (neg_le_self hδ.1.le)) (neg_ne_zero.2 hδ.1.ne'))
    (hgap' _ (right_mem_Icc.2 (neg_le_self hδ.1.le)) hδ.1.ne') hAL,
    index_familyDomainTrajectoryOperator_valueL_sub_smul_eq_neg_finrank hJ hJinv hF₀ hF₁ hdim hA hS
      hSymm hδ.1 hgap' hlam hbot htop AL hAL⟩

end PathSobolev

end TauCeti
