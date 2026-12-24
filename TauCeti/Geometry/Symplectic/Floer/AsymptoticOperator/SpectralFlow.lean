/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ConleyZehnder
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral flow of the weighted asymptotic operators is a Conley–Zehnder difference

Let $`F` be a finite-dimensional complex inner product space, such as $`\mathbb{C}^n`, with its
symplectic form $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`
({name}`TauCeti.imInnerSymplecticForm`) and its complex structure $`J_0 = i`
({name}`TauCeti.AlmostComplexStructure.ofComplexModule`), and let $`S` be a loop of period one of
infinitesimally symplectic real-linear maps of $`F`. The asymptotic operator of $`S` is

$`A = J_0 (d/dt - S_t) : H^1(S^1, F) \to H^0(S^1, F)`,

the operator {name (full := Complex.I)}`I` • {name}`TauCeti.CircleSobolev.loopOperator` $`1` $`S`
(with {name}`TauCeti.CircleSobolev.loopOperator` written CircleSobolev.loopOperator in the source),
symmetric through the inclusion $`\iota : H^1 \to H^0`
({name}`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`), which is compact by Rellich's
theorem. Giving an end of a Floer cylinder the exponential weight $`e^{\delta s}` replaces $`A` by
the shift $`A - \delta \iota`, the asymptotic operator of the field $`S_t - \delta J_0`
({name}`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`). Let $`\Psi_{\delta} = `
{name}`TauCeti.dysonSeriesLeft` of $`S - \delta J_0` be its propagator, a path of linear symplectic
maps on $`[0, 1]`.

Two invariants are attached to the weights. On the operator side, the eigenvalues of the pencil
$`A x = \delta \iota x` with their multiplicities count the spectral flow of the path of shifts
$`\delta \mapsto A - \delta \iota` ({name}`TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`) and
the index of the trajectory operator of a path of shifts
({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`).
On the symplectic side, the dimensions of the fixed spaces of the return maps $`\Psi_{\delta}(1)`
count the change of the Conley–Zehnder index of $`\Psi_{\delta}` with $`\delta`
({name}`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank`). This file
identifies the two counts and so expresses both operator invariants as Conley–Zehnder differences.

* *Multiplicities are fixed-space dimensions.* The multiplicity of $`\delta` as an eigenvalue of the
  pencil, the dimension of the kernel of $`A - \delta \iota`, is the dimension of the space of fixed
  vectors of $`\Psi_{\delta}(1)`
  ({forward}`TauCeti.Floer.finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace`): a
  kernel element is a periodic solution of $`\zeta' = (S_t - \delta J_0) \zeta`, determined by its
  fixed initial value ({name}`TauCeti.CircleSobolev.kerLoopOperatorEquiv`). In particular
  $`A - \delta \iota` is invertible exactly when $`\Psi_{\delta}(1)` has no nonzero fixed vector
  ({forward}`TauCeti.Floer.isInvertible_I_smul_loopOperator_sub_smul_iff`). These two statements
  hold for a loop of any period $`T` in any finite-dimensional complex normed space, with return map
  $`\Psi_{\delta}(T)`; only the Conley–Zehnder statements below use period one and the inner
  product.
* *Spectral flow.* For weights $`\delta_0 \le \delta_1` at which $`A - \delta_i \iota` is
  invertible, the spectral flow of $`\delta \mapsto A - \delta \iota` from $`\delta_0` to
  $`\delta_1` is $`\operatorname{CZ}(\Psi_{\delta_1}) - \operatorname{CZ}(\Psi_{\delta_0})`
  ({forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`).
  Both sides are minus the number of eigenvalues in $`(\delta_0, \delta_1)`, counted with
  multiplicity.
* *The weighted trivial cylinder.* Let $`\lambda` be a continuous slope with limits $`c_-` at
  $`-\infty` and $`c_+` at $`\infty`, at which the shifts are invertible. The trajectory operator
  $`u \mapsto (\iota \circ u)' + (A - \lambda(s) \iota) u` from
  $`L^2(\mathbb{R}, H^1) \cap W^{1,2}(\mathbb{R}, H^0)` to $`L^2(\mathbb{R}, H^0)`, which in a
  unitary trivialization is the linearized Floer operator along the stationary cylinder over an
  orbit after conjugation by a weight of slope $`\lambda`, has index
  $`\operatorname{CZ}(\Psi_{c_+}) - \operatorname{CZ}(\Psi_{c_-})`
  ({forward}`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`),
  in either order of $`c_-` and $`c_+`. Raising the weight at $`\infty` through an eigenvalue lowers
  the index by its multiplicity, and the index is the difference of the Conley–Zehnder indices of
  the two shifted asymptotic operators at the ends.

## Weights near an eigenvalue

At a degenerate orbit the asymptotic operator $`A` has a kernel, so $`0` is an eigenvalue: the
unweighted trivial cylinder is not Fredholm, and the statements above, which need invertible shifts
at the weights they compare, do not apply at the weight $`0`. The pencil $`A x = c \iota x` is
symmetric through the compact injective inclusion $`\iota`, so it has only countably many
eigenvalues and some shift is invertible
({name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint")}`TauCeti.CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator`).
Hence its eigenvalues are isolated: around every weight $`c` there is a spectral gap $`\delta_0 > 0`
such that $`A - c' \iota` is invertible for $`0 < |c' - c| < \delta_0`
({name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint")}`TauCeti.CircleSobolev.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`).
Inside a gap the index read at a weight does not depend on the weight
({forward}`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`), and
across the single eigenvalue $`c` it jumps by its multiplicity:

$`\operatorname{CZ}(\Psi_{\delta_1}) - \operatorname{CZ}(\Psi_{\delta_0}) = -\dim \operatorname{Fix} \Psi_c(1)`
for $`\delta_0 < c < \delta_1` in the gap

({forward}`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`). For
$`c = 0` and $`\delta_1 = -\delta_0 = \varepsilon`, writing $`\operatorname{CZ}(A - \delta)` for
$`\operatorname{CZ}(\Psi_{\delta})`, this is the scalar crossing
$`\operatorname{CZ}(A - \varepsilon) - \operatorname{CZ}(A + \varepsilon) = -\dim \ker A` between
the indices read just above and just below the degenerate weight $`0`. Correspondingly the weighted
trivial cylinder whose slope has limits in the gap on either side of $`c` has index
$`-\dim \operatorname{Fix} \Psi_c(1)`
({forward}`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace`);
for $`c = 0` these are the decay weights $`e^{\delta |s|}` with $`\delta` inside the gap.

## Main results

* {forward}`TauCeti.Floer.finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace`: the
  multiplicity of an eigenvalue of the asymptotic operator is the dimension of the fixed space of
  the weighted return map.
* {forward}`TauCeti.Floer.isInvertible_I_smul_loopOperator_sub_smul_iff`: a shift of the asymptotic
  operator is invertible exactly when the weighted return map has no nonzero fixed vector.
* {forward}`TauCeti.Floer.isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue`: the asymptotic
  operator is invertible exactly when the return map does not have $`1` as an eigenvalue.
* {forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`:
  the spectral flow of the weighted asymptotic operators is the Conley–Zehnder difference.
* {forward}`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`:
  the index of the weighted trivial cylinder is the Conley–Zehnder difference of its ends.
* {forward}`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`: the
  index is constant on an interval of weights free of eigenvalues.
* {forward}`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`: the
  scalar crossing, the jump of the index across a single eigenvalue.
* {forward}`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace`:
  the index of the weighted trivial cylinder whose slope encloses a single eigenvalue.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, §4 (spectral flow and the Maslov index of the return maps).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7* (1999), 143–229, Lecture 2 (the index of the linearized operator as a
  Conley–Zehnder difference, and exponential weights at the ends).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.Floer

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

private local instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

section Period

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {T : ℝ} [Fact (0 < T)] {S : C(AddCircle T, F →L[ℝ] F)}

omit [Fact (0 < T)] in
/-- The loop $`S - \delta J_0` read on the real line is the field $`S_t - \delta J_0` of the
propagators. -/
theorem coe_sub_smul_const_I (δ : ℝ) :
    (fun t : ℝ ↦ (S - δ • ContinuousMap.const (AddCircle T) (I • ContinuousLinearMap.id ℝ F) :
        C(AddCircle T, F →L[ℝ] F)) t) =
      fun r : ℝ ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap := by
  funext r
  ext v
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- *Eigenvalue multiplicities of the asymptotic operator are fixed-space dimensions.* Let
$`A = J_0 (d/dt - S_t)` be the asymptotic operator of a loop {lean}`S` of period {lean}`T` and
$`\iota : H^1 \to H^0` the inclusion. For every weight {lean}`δ`, the multiplicity of {lean}`δ` as
an eigenvalue of the pencil $`A x = \delta \iota x`, the dimension of the kernel of
$`A - \delta \iota`, is the dimension of the space of fixed vectors of the return map
$`\Psi_{\delta}(T)` of the propagator of $`\zeta' = (S_t - \delta J_0) \zeta`. -/
theorem finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace (δ : ℝ) :
    finrank ℝ (I • CircleSobolev.loopOperator T S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).ker =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          T : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I, ContinuousLinearMap.ker_I_smul,
    ← coe_sub_smul_const_I, ← End.ker_one_sub_eq_eigenspace_one]
  exact (CircleSobolev.kerLoopOperatorEquiv T _).finrank_eq

/-- *A shifted asymptotic operator is invertible exactly when the shifted return map is
nondegenerate.* The shift $`A - \delta \iota` of the asymptotic operator $`A = J_0 (d/dt - S_t)` of
a loop {lean}`S` of period {lean}`T` is invertible from $`H^1` onto $`H^0` exactly when
$`\det (1 - \Psi_{\delta}(T)) \ne 0` for the return map $`\Psi_{\delta}(T)` of the propagator of
$`\zeta' = (S_t - \delta J_0) \zeta`. -/
theorem isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero (δ : ℝ) :
    (I • CircleSobolev.loopOperator T S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible ↔
      LinearMap.det ((1 - dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          T : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I,
    ContinuousLinearMap.isInvertible_I_smul_iff,
    CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero, ← coe_sub_smul_const_I,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one]

/-- *A weight is an eigenvalue exactly when the weighted return map has fixed vectors.* The shift
$`A - \delta \iota` of the asymptotic operator $`A = J_0 (d/dt - S_t)` of a loop {lean}`S` of period
{lean}`T` is invertible from $`H^1` onto $`H^0` exactly when the return map $`\Psi_{\delta}(T)` of
the propagator of $`\zeta' = (S_t - \delta J_0) \zeta` has no nonzero fixed vector. -/
theorem isInvertible_I_smul_loopOperator_sub_smul_iff (δ : ℝ) :
    (I • CircleSobolev.loopOperator T S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible ↔
      End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          T : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 = ⊥ := by
  rw [isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one, Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, End.ker_one_sub_eq_eigenspace_one]

/-- *The asymptotic operator is invertible exactly when the return map has no fixed vector.* The
asymptotic operator $`A = J_0 (d/dt - S_t)` of a loop {lean}`S` of period {lean}`T` is invertible
from $`H^1` onto $`H^0` exactly when the return map $`\Psi(T)` of the propagator of
$`\zeta' = S_t \zeta` does not have $`1` as an eigenvalue. -/
theorem isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue :
    (I • CircleSobolev.loopOperator T S).IsInvertible ↔
      ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S r) T : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 := by
  simpa [End.hasEigenvalue_iff] using isInvertible_I_smul_loopOperator_sub_smul_iff (S := S) 0

end Period

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The multiplicity of an eigenvalue of the asymptotic operator at a weight where its shift is
invertible is zero, so the return map there has no nonzero fixed vector. -/
private theorem finrank_eigenspace_eq_zero_of_isInvertible {δ : ℝ}
    (h : (I • CircleSobolev.loopOperator 1 S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible) :
    finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) = 0 := by
  rw [(isInvertible_I_smul_loopOperator_sub_smul_iff δ).1 h, finrank_bot]

/-- *The Conley–Zehnder difference counts the eigenvalues crossed.* For weights
$`\delta_0 \le \delta_1` at which the shifts of the asymptotic operator are invertible,
$`\operatorname{CZ}(\Psi_{\delta_1}) - \operatorname{CZ}(\Psi_{\delta_0})` is minus the number of
eigenvalues of the pencil $`A x = \delta \iota x` in $`(\delta_0, \delta_1)`, counted with
multiplicity. -/
private theorem conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : (I • CircleSobolev.loopOperator 1 S -
        δ₀ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (h₁ : (I • CircleSobolev.loopOperator 1 S -
        δ₁ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ =
      -(((∑ᶠ c ∈ Ioo δ₀ δ₁, (finrank ℝ (I • CircleSobolev.loopOperator 1 S -
        c • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ :
          CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F).ker : ℤ)) : ℤ) : ℝ) := by
  rcases hδ.lt_or_eq with hlt | rfl
  · rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank
      (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (AddCircle.continuous_comp_coe S) continuous_const
      (fun _ ↦ imInnerSymplecticForm_compatible) (fun r u w ↦ by simpa using hS r u w) hlt
      Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f,
      finrank_eigenspace_eq_zero_of_isInvertible h₀, finrank_eigenspace_eq_zero_of_isInvertible h₁,
      finsum_mem_congr rfl fun c _ ↦ by
        rw [← finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace c]]
    simp
  · -- At equal weights the two paths agree, and no eigenvalue lies in the empty interval.
    rw [(imInnerSymplecticForm F).conleyZehnderIndex_congr Ψ₀ Ψ₁ hΨ₀ fun t ↦ by
      rw [hΨ₀f, hΨ₁f]]
    simp

/-- *The spectral flow of the weighted asymptotic operators is the Conley–Zehnder difference.* Let
{lean}`S` be a loop of period one of infinitesimally symplectic maps for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, with asymptotic operator
$`A = J_0 (d/dt - S_t)`, and let $`\delta_0 \le \delta_1` be weights at which the shifts
$`A - \delta_i \iota` are invertible. Then the spectral flow of $`\delta \mapsto A - \delta \iota`
from {lean}`δ₀` to {lean}`δ₁` is
$`\operatorname{CZ}(\Psi_{\delta_1}) - \operatorname{CZ}(\Psi_{\delta_0})`, where $`\Psi_{\delta}`
is the propagator of $`\zeta' = (S_t - \delta J_0) \zeta` on $`[0, 1]`. -/
theorem domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : (I • CircleSobolev.loopOperator 1 S -
        δ₀ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (h₁ : (I • CircleSobolev.loopOperator 1 S -
        δ₁ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun δ ↦ I • CircleSobolev.loopOperator 1 S -
          δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) δ₀ δ₁ : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hδ h₀ h₁ Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f,
    domainSpectralFlow_sub_smul_eq_neg_finsum
      (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hδ h₀ h₁, Int.cast_neg]

/-- *The index of the weighted trivial cylinder is the Conley–Zehnder difference of its ends.* Let
{lean}`S` be a loop of period one of infinitesimally symplectic maps for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, with asymptotic operator
$`A = J_0 (d/dt - S_t)`, and let $`\lambda` be a continuous slope with limits $`c_-` at $`-\infty`
and $`c_+` at $`\infty`, at which the shifts $`A - c_- \iota` and $`A - c_+ \iota` are invertible.
Then the trajectory operator $`u \mapsto (\iota \circ u)' + (A - \lambda(s) \iota) u` from
$`L^2(\mathbb{R}, H^1) \cap W^{1,2}(\mathbb{R}, H^0)` to $`L^2(\mathbb{R}, H^0)` has index
$`\operatorname{CZ}(\Psi_{c_+}) - \operatorname{CZ}(\Psi_{c_-})`, where $`\Psi_{\delta}` is the
propagator of $`\zeta' = (S_t - \delta J_0) \zeta` on $`[0, 1]`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
    {Bbot Btop : F →L[ℝ] F} (Ψbot : Path 1 Bbot) (Ψtop : Path 1 Btop)
    (hΨbot : ∀ t u v, imInnerSymplecticForm F (Ψbot t u) (Ψbot t v) = imInnerSymplecticForm F u v)
    (hΨtop : ∀ t u v, imInnerSymplecticForm F (Ψtop t u) (Ψtop t v) = imInnerSymplecticForm F u v)
    (hΨbotf : ∀ t : unitInterval, Ψbot t = dysonSeriesLeft (fun r ↦ S r - cbot •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨtopf : ∀ t : unitInterval, Ψtop t = dysonSeriesLeft (fun r ↦ S r - ctop •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψtop hΨtop -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψbot hΨbot := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hbot' htop' AL hAL]
  -- Only the interval between the two limits, in their order, carries eigenvalues.
  rcases le_total cbot ctop with h | h
  · have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS h hbot' htop' Ψbot
      Ψtop hΨbot hΨtop hΨbotf hΨtopf
    rw [Ioo_eq_empty_of_le h, finsum_mem_empty, Int.cast_sub, Int.cast_zero]
    linarith
  · have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS h htop' hbot' Ψtop
      Ψbot hΨtop hΨbot hΨtopf hΨbotf
    rw [Ioo_eq_empty_of_le h, finsum_mem_empty, Int.cast_sub, Int.cast_zero]
    linarith

/-! ### Weights near an eigenvalue -/

/-- *The index is constant between eigenvalues.* Let {lean}`S` be a loop of period one of
infinitesimally symplectic maps for $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`,
with asymptotic operator $`A = J_0 (d/dt - S_t)`. If every shift $`A - c \iota` with
$`c \in [\delta_0, \delta_1]` is invertible, then
$`\operatorname{CZ}(\Psi_{\delta_1}) = \operatorname{CZ}(\Psi_{\delta_0})`, where $`\Psi_{\delta}`
is the propagator of $`\zeta' = (S_t - \delta J_0) \zeta` on $`[0, 1]`. So the index read at a
weight inside a spectral gap on one side of an eigenvalue does not depend on the weight. -/
theorem conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h : ∀ c ∈ Icc δ₀ δ₁, (I • CircleSobolev.loopOperator 1 S -
      c • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hδ
    (h δ₀ (left_mem_Icc.2 hδ)) (h δ₁ (right_mem_Icc.2 hδ)) Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f
  rw [ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
    LinearMap.ker_eq_bot.2 (h c (Ioo_subset_Icc_self hc)).injective] at key
  simpa [sub_eq_zero] using key

/-- *The scalar crossing.* Let {lean}`S` be a loop of period one of infinitesimally symplectic maps
for $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, with asymptotic operator
$`A = J_0 (d/dt - S_t)`, and let $`\delta_0 < c < \delta_1` be weights such that every shift
$`A - c' \iota` with $`c' \in [\delta_0, \delta_1]` other than {lean}`c` is invertible. Then
$`\operatorname{CZ}(\Psi_{\delta_1}) - \operatorname{CZ}(\Psi_{\delta_0})` is minus the dimension of
the space of fixed vectors of the return map $`\Psi_c(1)`, where $`\Psi_{\delta}` is the propagator
of $`\zeta' = (S_t - \delta J_0) \zeta` on $`[0, 1]`. At a degenerate orbit, with $`c = 0` and
$`\delta_1 = -\delta_0 = \varepsilon` inside the spectral gap, and writing
$`\operatorname{CZ}(A - \delta)` for the index $`\operatorname{CZ}(\Psi_{\delta})` of the shifted
asymptotic operator, this reads
$`\operatorname{CZ}(A - \varepsilon) - \operatorname{CZ}(A + \varepsilon) = -\dim \ker A`. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ c δ₁ : ℝ}
    (hc : c ∈ Ioo δ₀ δ₁)
    (hgap : ∀ c' ∈ Icc δ₀ δ₁, c' ≠ c → (I • CircleSobolev.loopOperator 1 S -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ =
      -(finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - c •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : ℝ) := by
  have hle : δ₀ ≤ δ₁ := (hc.1.trans hc.2).le
  rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hle
      (hgap δ₀ (left_mem_Icc.2 hle) hc.1.ne) (hgap δ₁ (right_mem_Icc.2 hle) hc.2.ne') Ψ₀ Ψ₁ hΨ₀
      hΨ₁ hΨ₀f hΨ₁f,
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hc fun c' hc' hne ↦
      LinearMap.ker_eq_bot.2 (hgap c' (Ioo_subset_Icc_self hc') hne).injective,
    finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace, Int.cast_natCast]

/-- *The weighted trivial cylinder at an eigenvalue.* Let {lean}`S` be a loop of period one of
infinitesimally symplectic maps for $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`,
with asymptotic operator $`A = J_0 (d/dt - S_t)`, and let $`\lambda` be a continuous slope with
limits $`c_-` at $`-\infty` and $`c_+` at $`\infty` enclosing a weight {lean}`c`, such that every
shift $`A - c' \iota` with $`c' \in [c_-, c_+]` other than {lean}`c` is invertible. Then the
trajectory operator $`u \mapsto (\iota \circ u)' + (A - \lambda(s) \iota) u` has index minus the
dimension of the space of fixed vectors of the return map $`\Psi_c(1)` of
$`\zeta' = (S_t - c J_0) \zeta`. At a degenerate orbit, with $`c = 0`, these are the decay weights
$`e^{\delta |s|}` with $`\delta` inside the spectral gap, and the index is $`-\dim \ker A`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot c ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hc : c ∈ Ioo cbot ctop)
    (hgap : ∀ c' ∈ Icc cbot ctop, c' ≠ c → (I • CircleSobolev.loopOperator 1 S -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index =
      -(finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - c •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : ℤ) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank
      (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hc hgap AL hAL,
    finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace]

end TauCeti.Floer
