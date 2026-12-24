/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar averages of operators over a group of diffeomorphisms

Let $`\rho`, a monoid homomorphism from $`G` to the group of diffeomorphisms of $`M`, be an action
of a group $`G` on a manifold $`M` by diffeomorphisms, and let $`\nu` be a measure on $`G`, such as
a Haar measure. The *Haar average* of an operator $`P` on the complex-valued $`C^n` functions on
$`M` is the operator

$`\operatorname{avg}(P) u (x) = \int ((\rho g)_* P) u (x) \, d\nu(g)`,

where $`(\rho g)_* P : u \mapsto P (u \circ \rho g) \circ (\rho g)^{-1}` is the pushforward
({name}`Diffeomorph.pushforwardOperator`). It is the analogue for infinite groups of the finite
average $`|G|^{-1} \sum_g (\rho g)_* P` of
{module}`TauCeti.Geometry.Diffeomorphism.PushforwardOperator`. This file proves its basic
properties:

* {forward}`TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`: for a left-invariant
  measure $`\nu`, the Haar average of any operator commutes with the action,
  $`(\rho h)_* \operatorname{avg}(P) = \operatorname{avg}(P)`.
* {forward}`TauCeti.integral_pushforwardOperator_apply_of_forall_eq`: for a probability measure
  $`\nu`, the Haar average of an invariant operator is the operator itself; in particular, for the
  trivial action, averaging does nothing.
* {forward}`TauCeti.integral_pushforwardOperator_apply_eq_integral`: on a compact manifold $`M` with
  a finite measure $`\mu` preserved by the action of a compact space $`G`, the Haar average of the
  integral operator with a continuous kernel $`K` is the integral operator with the averaged kernel
  $`K_\nu(x, y) = \int K((\rho g)^{-1} x, (\rho g)^{-1} y) \, d\nu(g)`; its integrand is integrable
  ({forward}`TauCeti.integrable_pushforwardOperator_apply`). Each $`(\rho g)_* P` is the integral
  operator with kernel $`K((\rho g)^{-1} x, (\rho g)^{-1} y)`
  ({forward}`Diffeomorph.pushforwardOperator_apply_eq_integral_of_measurePreserving`).
* {forward}`TauCeti.contMDiff_integral_symm_symm`: if $`G` is a compact manifold whose inverse
  action $`(g, x) \mapsto (\rho g)^{-1} x` is $`C^m`, the averaged kernel of a $`C^m` kernel is
  $`C^m`.

The invariance is the left invariance of $`\nu`, through $`(\rho h)_* (\rho g)_* = (\rho (h g))_*`.
The kernel formula changes variables along the measure-preserving $`\rho g` and applies Fubini's
theorem on the compact space $`G \times M`; the smoothness of the averaged kernel is differentiation
under the integral over the compact parameter manifold $`G` ({name}`ContMDiff.parametric_integral`).

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging operators over a compact group).
-/

public section

noncomputable section

open MeasureTheory Function Diffeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [MeasurableSpace G] {ν : Measure G} {ρ : G →* (M ≃ₘ^n⟮I, I⟯ M)}
  {P Q : Module.End ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- *The Haar average is invariant.* If {lean}`ν` is left-invariant and {lean}`Q` is the Haar
average of {lean}`P`, that is $`Q u (x) = \int ((\rho g)_* P) u (x) \, d\nu(g)` for all $`u` and
$`x`, then {lean}`Q` commutes with the action: $`(\rho h)_* Q = Q` for every $`h \in G`. -/
theorem pushforwardOperator_eq_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant]
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (h : G) :
    (ρ h).pushforwardOperator Q = Q := by
  ext u x
  rw [pushforwardOperator_apply_apply, hQ, hQ]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun g ↦ (ρ g).pushforwardOperator P u x) h)
  congr 1
  ext g
  have hmul : (ρ h * ρ g).pushforwardOperator P =
      (ρ h).pushforwardOperator ((ρ g).pushforwardOperator P) := by
    simpa using DFunLike.congr_fun (map_mul (pushforwardOperatorHom I M n) (ρ h) (ρ g)) P
  rw [map_mul, hmul, pushforwardOperator_apply_apply (ρ h)]

/-- *Averaging fixes invariant operators.* For a probability measure {lean}`ν`, the Haar average
$`u \mapsto \int ((\rho g)_* P) u \, d\nu(g)` of an operator {lean}`P` with $`(\rho g)_* P = P` for
every $`g` is {lean}`P`. In particular averaging over the trivial action does nothing. -/
theorem integral_pushforwardOperator_apply_of_forall_eq [IsProbabilityMeasure ν]
    (hP : ∀ g, (ρ g).pushforwardOperator P = P) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν = P u x := by
  simp [hP]

section Kernel

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]
  (ν) [IsFiniteMeasure ν] {K : M × M → ℂ}

/-- *The averaged kernel is smooth.* If {lean}`K` is a $`C^m` function on $`M \times M` and the
inverse action $`(g, x) \mapsto (\rho g)^{-1} x` of a compact manifold {lean}`G` on {lean}`M` is
$`C^m`, then the average $`(x, y) \mapsto \int K((\rho g)^{-1} x, (\rho g)^{-1} y) \, d\nu(g)` is
$`C^m`, for every finite measure {lean}`ν` on {lean}`G`. -/
theorem contMDiff_integral_symm_symm {m : ℕ∞} [IsManifold I m M] [ChartedSpace H' G]
    [IsManifold J m G] [T2Space G] (hK : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) m K)
    (hρ : ContMDiff (J.prod I) I m fun p : G × M ↦ (ρ p.1).symm p.2) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℂ) m
      fun p : M × M ↦ ∫ g, K ((ρ g).symm p.1, (ρ g).symm p.2) ∂ν :=
  ContMDiff.parametric_integral (f := fun (p : M × M) (g : G) ↦
      K ((ρ g).symm p.1, (ρ g).symm p.2))
    (hK.comp ((hρ.comp (contMDiff_snd.prodMk (contMDiff_fst.comp contMDiff_fst))).prodMk
      (hρ.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))))

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- *The kernel of a pushforward.* If the diffeomorphism {lean}`Φ` preserves {lean}`μ`, the
pushforward $`\Phi_* P` of the integral operator $`P u (x) = \int K(x, y) u(y) \, d\mu(y)` is the
integral operator with kernel $`K(\Phi^{-1} x, \Phi^{-1} y)`. -/
theorem _root_.Diffeomorph.pushforwardOperator_apply_eq_integral_of_measurePreserving
    (Φ : M ≃ₘ^n⟮I, I⟯ M) (hΦ : MeasurePreserving Φ μ μ)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Φ.pushforwardOperator P u x = ∫ y, K (Φ.symm x, Φ.symm y) * u y ∂μ := by
  rw [pushforwardOperator_apply_apply, hP]
  simpa using hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding
    fun y ↦ K (Φ.symm x, Φ.symm y) * u y

/-- The integrand $`(g, y) \mapsto K((\rho g)^{-1} x, (\rho g)^{-1} y) u(y)` of the Haar average of
an integral operator is continuous on the compact space $`G \times M`, hence integrable. -/
private theorem integrable_kernel_symm_symm_mul [CompactSpace M] [SecondCountableTopology M]
    [IsFiniteMeasure μ] (hK : Continuous K) (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Integrable (fun q : G × M ↦ K ((ρ q.1).symm x, (ρ q.1).symm q.2) * u q.2) (ν.prod μ) :=
  ((hK.comp ((hρ.comp (continuous_fst.prodMk continuous_const)).prodMk hρ)).mul
    (u.contMDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- *The Haar average of an integral operator is well defined.* Under the hypotheses of
{forward}`TauCeti.integral_pushforwardOperator_apply_eq_integral`, the integrand
$`g \mapsto ((\rho g)_* P) u (x)` of the Haar average of the integral operator {lean}`P` with a
continuous kernel is integrable for the finite measure {lean}`ν`. -/
theorem integrable_pushforwardOperator_apply [CompactSpace M] [SecondCountableTopology M]
    [IsFiniteMeasure μ] (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ) (hK : Continuous K)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν :=
  (integrable_kernel_symm_symm_mul ν hK hρ u x).integral_prod_left.congr
    (.of_forall fun g ↦
      ((ρ g).pushforwardOperator_apply_eq_integral_of_measurePreserving (hμρ g) hP u x).symm)

/-- *The kernel of the Haar average.* Let $`P u (x) = \int K(x, y) u(y) \, d\mu(y)` be an integral
operator with a continuous kernel on a compact second-countable manifold {lean}`M` with a finite
measure {lean}`μ`. Let a compact space {lean}`G` act on {lean}`M` by diffeomorphisms $`\rho g`
preserving {lean}`μ`, with continuous inverse action $`(g, x) \mapsto (\rho g)^{-1} x` on
$`G \times M`, and let {lean}`ν` be a finite measure on {lean}`G`. Then the Haar average of
{lean}`P` is the integral operator with the averaged kernel:

$`\int ((\rho g)_* P) u (x) \, d\nu(g) = \int \left(\int K((\rho g)^{-1} x, (\rho g)^{-1} y) \, d\nu(g)\right) u(y) \, d\mu(y)`.
-/
theorem integral_pushforwardOperator_apply_eq_integral [CompactSpace M]
    [SecondCountableTopology M] [IsFiniteMeasure μ]
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ) (hK : Continuous K)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν =
      ∫ y, (∫ g, K ((ρ g).symm x, (ρ g).symm y) ∂ν) * u y ∂μ := by
  simp_rw [fun g ↦ (ρ g).pushforwardOperator_apply_eq_integral_of_measurePreserving (hμρ g) hP,
    ← integral_mul_const]
  -- Fubini's theorem on the compact space `G × M`.
  exact integral_integral_swap (integrable_kernel_symm_symm_mul ν hK hρ u x)

end Kernel

end TauCeti
