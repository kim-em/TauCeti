/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder.Crossing
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Crossing
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Algebra.Order.Group.Pointwise.Interval
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Family
import TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular-crossing formula for the asymptotic operators of periodic orbits

Let $`F` be a finite-dimensional complex inner product space, such as $`\mathbb{C}^n`, with its
symplectic form $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`
({name}`TauCeti.imInnerSymplecticForm`) and complex structure $`J_0 = i`, and let $`S \mu` be a
$`C^1` family of loops of period one of infinitesimally symplectic real-linear maps of $`F`,
depending on a real parameter $`\mu`. The asymptotic operators

$`A_{\mu} = J_0 (d/dt - S \mu t) : H^1(S^1, F) \to H^0(S^1, F)`,

the operators $`I \cdot \operatorname{loopOperator}(1, S \mu)`
({name}`TauCeti.CircleSobolev.loopOperator`), are symmetric through the compact inclusion
$`\iota : H^1 \to H^0` ({name}`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`). They are
the asymptotic operators of the linearized Floer equation at the ends of a cylinder, read in a
unitary trivialization, and their spectral flow $`\operatorname{domainSpectralFlow}(\iota, A, a, b)`
({name}`TauCeti.domainSpectralFlow`) is what the index of a Floer cylinder between nondegenerate
orbits is computed from. Let $`\Psi_{\mu} = \operatorname{dysonSeriesLeft}(S \mu)`
({name}`TauCeti.dysonSeriesLeft`) be the propagator of $`\zeta' = S \mu t \zeta`, a path of linear
symplectic maps from the identity, with return map $`\Psi_{\mu}(1)`.

This file proves Robbin and Salamon's regular-crossing formula for these operators, and identifies
their spectral flow with the Conley–Zehnder index of the path of return maps, for $`C^1` families
whose crossings are regular. The difference $`\operatorname{CZ}(\Psi_b) - \operatorname{CZ}(\Psi_a)`
of the propagators, for every continuous family, is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath`.

* *Crossings are fixed vectors of the return maps.* The kernel of $`A_{\mu}` is the space of
  periodic solutions of $`\zeta' = S \mu t \zeta`, identified with the fixed vectors of
  $`\Psi_{\mu}(1)` by evaluation at $`0` ({name}`TauCeti.CircleSobolev.kerLoopOperatorEquiv`, and
  {name}`TauCeti.CircleSobolev.ker_I_smul_loopOperator_eq_bot_iff`), and every $`A_{\mu}` has an
  invertible real shift $`c \iota - A_{\mu}`
  ({name}`TauCeti.CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator`).
* *The two crossing forms agree up to sign.* The parameter derivative of $`A_{\mu}` is
  $`-J_0 \partial_{\mu} S \mu` ({name}`TauCeti.CircleSobolev.hasDerivAt_loopOperator`), so the
  spectral crossing form $`x \mapsto \langle \partial_{\mu} A_{\mu} x, \iota x \rangle` at a kernel
  loop $`\zeta = \Psi_{\mu}(\cdot) v` is
  $`\int_0^1 \omega_0(\zeta, \partial_{\mu} S \mu t \zeta) \, dt = \omega_0(v, \partial_{\mu} \Psi_{\mu}(1) v)`
  ({name}`TauCeti.Floer.apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm`). This is
  minus the Conley–Zehnder crossing form $`v \mapsto \omega_0(\partial_{\mu} \Psi_{\mu}(1) v, v)` of
  the return maps ({name}`TauCeti.SymplecticForm.crossingForm`), so the two forms are equivalent
  after a sign
  ({forward}`TauCeti.Floer.equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm`).
* *The regular-crossing formula.* If $`\Psi_a(1)` and $`\Psi_b(1)` have no fixed vector and every
  crossing in $`(a, b)` is regular, the spectral flow of $`A` from $`a` to $`b` is the sum over the
  crossings of $`\operatorname{sigNeg}(\Gamma_{\mu}) - \operatorname{sigPos}(\Gamma_{\mu})`, for the
  Conley–Zehnder crossing forms $`\Gamma_{\mu}` of the return maps
  ({forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`). This is the
  regular-crossing formula on a common domain
  ({name}`TauCeti.domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm`) together with
  the comparison of crossing forms.
* *Spectral flow is the index of the return maps.* By the crossing form formula for the
  Conley–Zehnder index
  ({name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`) the same sum is
  the Conley–Zehnder index of the path of return maps $`s \mapsto \Psi_{a + s (b - a)}(1)`
  ({forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex`). For every
  continuous family of loops, without any regularity of the crossings, the spectral flow is the
  difference $`\operatorname{CZ}(\Psi_b) - \operatorname{CZ}(\Psi_a)`
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath")}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex_sub`,
  in {module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath`).

For the weight shifts $`S \mu = S - \mu J_0`, whose asymptotic operators are $`A - \mu \iota`, the
crossing forms of the return maps are positive definite
({name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ConleyZehnder")}`TauCeti.Floer.posDef_crossingForm_dysonSeriesLeft_sub_smul`),
so every crossing is regular and both sides count the eigenvalues of $`A` crossed. The formula here
applies to every $`C^1` path of loops with regular crossings.

## Main results

* {forward}`TauCeti.Floer.equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm`: the
  spectral crossing form of the asymptotic operators is minus the Conley–Zehnder crossing form of
  the return maps.
* {forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`: the regular-crossing
  formula.
* {forward}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex`: the
  spectral flow is the Conley–Zehnder index of the path of return maps.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, Section 4 (the regular-crossing formula, and the spectral flow of the
  operators $`J_0 \partial_t + S` as the Maslov index of their fundamental solutions).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7* (1999), 143–229, Lecture 2 (the index of the linearized operator as a
  Conley–Zehnder difference).
-/

public section

noncomputable section

open Complex Function Module Set
open scoped InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- *The crossing form of the asymptotic operators as an integral.* For a loop {lean}`S'` and
$`a \in H^1`, with continuous representative $`\zeta`, the real $`H^0` inner product of $`-J_0 S' a`
with {lean}`a` is $`\int_0^1 \omega_0(\zeta, S' t \zeta) \, dt`, for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`. -/
private theorem real_inner_neg_I_smul_mulLoop_inclusion
    (S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)) (μ : ℝ) (a : CircleSobolev 1 F) :
    ⟪(-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ))) a,
      ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) a⟫_ℝ =
        ∫ r in (0 : ℝ)..1, imInnerSymplecticForm F
          (CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a r)
          (S' μ r (CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a r)) := by
  -- The real `H⁰` inner product of continuous loops is an integral over one period.
  have hparseval (f g : C(AddCircle (1 : ℝ), F)) :
      ⟪CircleSobolev.ofContinuousMap 1 f, CircleSobolev.ofContinuousMap 1 g⟫_ℝ =
        ∫ r in (0 : ℝ)..1, (⟪f r, g r⟫_ℂ).re := by
    rw [CircleSobolev.real_inner_ofContinuousMap, UnitAddCircle.haarAddCircle_eq_volume,
      ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  rw [neg_apply, smul_apply, CircleSobolev.mulLoop_apply, ContinuousLinearMap.coe_restrictScalars',
    ← CircleSobolev.ofContinuousMap_toContinuousMap 1 (by norm_num) a, ← map_smul, ← map_neg,
    hparseval]
  -- Pointwise, `Re ⟪-i w, z⟫ = -ω₀(w, z) = ω₀(z, w)`.
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [neg_apply, smul_apply,
    ContinuousMap.applyContinuousLinearMap_apply, inner_neg_left, neg_re]
  rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, ← imInnerSymplecticForm_apply_eq_real_inner]
  exact (imInnerSymplecticForm F).isAlt.neg_eq _ _

/-- *The crossing forms of the asymptotic operators and of their return maps.* Let {lean}`S` be a
family of loops of period one with continuous derivative {lean}`S'` in the uniform norm, with
{lean}`S μ` infinitesimally symplectic for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let $`\Psi_{\nu}(1)` be the return
map of the propagator of $`\zeta' = S \nu t \zeta`. Then the crossing form
$`x \mapsto \langle \partial_{\mu} A_{\mu} x, \iota x \rangle` of the asymptotic operators
$`A_{\nu} = J_0 (d/dt - S \nu)` on the kernel of $`A_{\mu}` is equivalent to minus the
Conley–Zehnder crossing form $`v \mapsto \omega_0(\partial_{\mu} \Psi_{\mu}(1) v, v)` of the return
maps on the fixed vectors of $`\Psi_{\mu}(1)`, through evaluation of kernel loops at $`0`: at a
kernel loop $`\zeta = \Psi_{\mu}(\cdot) v` both are
$`\int_0^1 \omega_0(\zeta, S' \mu t \zeta) \, dt = \omega_0(v, \partial_{\mu} \Psi_{\mu}(1) v)`. -/
theorem equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hd : ∀ μ, HasDerivAt S (S' μ) μ)
    (hS' : Continuous S') {μ : ℝ}
    (hS : ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0) :
    (((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).domainCrossingForm
        (I • CircleSobolev.loopOperator 1 (S μ))
        (-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ)))).Equivalent
      (-(imInnerSymplecticForm F).crossingForm
        ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
        ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
          F →ₗ[ℝ] F)) := by
  set ω := imInnerSymplecticForm F
  set Ψ : F →L[ℝ] F := dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1
  set Ψ' : F →L[ℝ] F := deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ
  set L := CircleSobolev.loopOperator 1 (S μ)
  -- The kernel of `A_μ` is the space of fixed vectors of the return map.
  let e : (I • L).ker ≃ₗ[ℝ] End.eigenspace (Ψ : F →ₗ[ℝ] F) 1 :=
    ((LinearEquiv.ofEq _ _ (ContinuousLinearMap.ker_I_smul L)).trans
      (CircleSobolev.kerLoopOperatorEquiv 1 (S μ))).trans
      (LinearEquiv.ofEq _ _ (End.ker_one_sub_eq_eigenspace_one _))
  refine ⟨⟨e, fun x ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := x
  have hLa : a ∈ L.ker := by rwa [← ContinuousLinearMap.ker_I_smul L]
  set ζ := CircleSobolev.toContinuousMap 1 (s := 1) (by norm_num) a
  have he : (e ⟨a, ha⟩ : F) = ζ 0 := CircleSobolev.coe_kerLoopOperatorEquiv_apply 1 (S μ) _
  set v := ζ 0
  -- The kernel loop is `ζ r = Ψ_μ(r) v`, and `v` is fixed by the return map.
  have hζ (r : ℝ) : ζ r = dysonSeriesLeft (fun r : ℝ ↦ S μ r) r v := by
    have h := CircleSobolev.toContinuousMap_kerLoopOperatorEquiv_symm_apply 1 (S μ)
      (CircleSobolev.kerLoopOperatorEquiv 1 (S μ) ⟨a, hLa⟩) r
    rwa [LinearEquiv.symm_apply_apply, CircleSobolev.coe_kerLoopOperatorEquiv_apply] at h
  have hv : dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 v = v := by
    rw [← hζ 1, AddCircle.coe_period]
  -- The crossing form of the return maps at `v`, as an integral along the kernel loop.
  have hskew (r : ℝ) (u w : F) : ω (S μ r u) w + ω u (S μ r w) = 0 := by
    simpa [ω, imInnerSymplecticForm_apply] using hS r u w
  have key := apply_deriv_dysonSeriesLeft_apply_eq_integral_symplecticForm (ω := ω)
    (S := fun ν r ↦ S ν r) (S' := fun ν r ↦ S' ν r)
    (AddCircle.continuous_uncurry_apply_coe
      (ContinuousMap.continuous_of_forall_hasDerivAt hd))
    (AddCircle.continuous_uncurry_apply_coe hS')
    (fun ν r ↦ ContinuousMap.hasDerivAt_apply (hd ν) (r : AddCircle (1 : ℝ))) hskew hv
  -- The crossing form of the operators at `a`, by Parseval's identity.
  have hinner := real_inner_neg_I_smul_mulLoop_inclusion S' μ a
  -- The isometry field states the comparison through `e.toFun`; `LinearEquiv.toFun_eq_coe` turns
  -- it into the coercion of `e`, which `he` evaluates.
  rw [ContinuousLinearMap.domainCrossingForm_apply, hinner, LinearEquiv.toFun_eq_coe]
  calc _ = ω v (Ψ' v) := by
        simp only [neg_apply, SymplecticForm.crossingForm_apply, he]
        exact ω.isAlt.neg_eq _ _
    _ = _ := by
        refine key.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
        rw [hζ]

/-- *The regular-crossing formula for the asymptotic operators of periodic orbits* (Robbin–Salamon).
Let {lean}`S` be a family of loops of period one of infinitesimally symplectic maps for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, with continuous derivative {lean}`S'`
in the uniform norm, and let $`\Psi_{\mu}(1)` be the return map of the propagator of
$`\zeta' = S \mu t \zeta`. Suppose that $`\Psi_a(1)` and $`\Psi_b(1)` have no fixed vector, so that
the asymptotic operators $`A_a`, $`A_b` are invertible, and that every crossing $`\mu \in (a, b)`, a
parameter at which $`\Psi_{\mu}(1)` has a fixed vector, is regular: the Conley–Zehnder crossing form
$`\Gamma_{\mu} : v \mapsto \omega_0(\partial_{\mu} \Psi_{\mu}(1) v, v)` on the fixed vectors of
$`\Psi_{\mu}(1)` is nondegenerate. Then the spectral flow of the asymptotic operators
$`A_{\mu} = J_0 (d/dt - S \mu)` from {lean}`a` to {lean}`b` is the sum over the crossings of
$`\operatorname{sigNeg}(\Gamma_{\mu}) - \operatorname{sigPos}(\Gamma_{\mu})`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_finsum
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (hab : a ≤ b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hreg : ∀ μ ∈ Ioo a b,
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 →
        ((imInnerSymplecticForm F).crossingForm
          ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
          ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
            F →ₗ[ℝ] F)).Nondegenerate) :
    domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b =
      ∑ᶠ μ ∈ Ioo a b,
        ((sigNeg ((imInnerSymplecticForm F).crossingForm
            ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
            ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
              F →ₗ[ℝ] F)) : ℤ) -
          sigPos ((imInnerSymplecticForm F).crossingForm
            ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
            ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
              F →ₗ[ℝ] F))) := by
  have hderiv (μ : ℝ) : HasDerivAt (fun ν ↦ I • CircleSobolev.loopOperator 1 (S ν))
      (-(I • CircleSobolev.mulLoop 1 (by norm_num) (S' μ))) μ := by
    have h := (CircleSobolev.hasDerivAt_loopOperator 1 (hd μ)).const_smul I
    rw [smul_neg] at h
    exact h
  have hequiv (μ : ℝ) (hμ : μ ∈ Ioo a b) :=
    equivalent_domainCrossingForm_I_smul_loopOperator_neg_crossingForm hd hS'
      (hS μ (Ioo_subset_Icc_self hμ))
  rw [domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one) hab
    (continuous_iff_continuousAt.2 fun μ ↦ (hderiv μ).continuousAt).continuousOn
    (fun μ hμ ↦ CircleSobolev.real_inner_I_smul_loopOperator_comm 1 (S μ) (hS μ hμ))
    (fun μ hμ ↦
      CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator 1 (hS μ hμ))
    ((CircleSobolev.ker_I_smul_loopOperator_eq_bot_iff 1 _).2 ha)
    ((CircleSobolev.ker_I_smul_loopOperator_eq_bot_iff 1 _).2 hb)
    (fun μ _ _ ↦ hderiv μ) fun μ hμ hk ↦ ?_]
  · -- The spectral crossing form is minus the Conley–Zehnder crossing form.
    refine finsum_mem_congr rfl fun μ hμ ↦ ?_
    rw [(hequiv μ hμ).sigPos_eq, (hequiv μ hμ).sigNeg_eq, sigPos_neg, sigNeg_neg]
  · obtain ⟨e⟩ := hequiv μ hμ
    refine e.nondegenerate_iff.2 ((QuadraticMap.nondegenerate_neg _).2 (hreg μ hμ ?_))
    by_contra h
    exact hk ((CircleSobolev.ker_I_smul_loopOperator_eq_bot_iff 1 _).2 h)

/-- The return maps of a $`C^1` family of loops are differentiable in the parameter. -/
private theorem hasDerivAt_dysonSeriesLeft_one {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (μ : ℝ) :
    HasDerivAt (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1)
      (deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ) μ :=
  (hasDerivAt_dysonSeriesLeft_parameter (p := fun ν r ↦ S ν r) (p' := fun ν r ↦ S' ν r)
    (AddCircle.continuous_uncurry_apply_coe
      (ContinuousMap.continuous_of_forall_hasDerivAt hd))
    (AddCircle.continuous_uncurry_apply_coe hS')
    (fun ν r ↦ ContinuousMap.hasDerivAt_apply (hd ν) (r : AddCircle (1 : ℝ))) μ
    1).differentiableAt.hasDerivAt

/-- *The spectral flow of the asymptotic operators is the Conley–Zehnder index of the return maps.*
Under the hypotheses of {name}`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_eq_finsum`, with
$`a < b`, let {lean}`R` be a path of linear symplectic maps following the return maps
$`\Psi_{a + s (b - a)}(1)`, $`s \in [0, 1]`. Then the spectral flow of the asymptotic operators
$`A_{\mu} = J_0 (d/dt - S \mu)` from {lean}`a` to {lean}`b` is the Conley–Zehnder index of
{lean}`R`. -/
theorem domainSpectralFlow_I_smul_loopOperator_eq_conleyZehnderIndex
    {S S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {a b : ℝ}
    (hS : ∀ μ ∈ Icc a b, ∀ t v w, (⟪S μ t v, w⟫_ℂ).im + (⟪v, S μ t w⟫_ℂ).im = 0)
    (hd : ∀ μ, HasDerivAt S (S' μ) μ) (hS' : Continuous S') (hab : a < b)
    (ha : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S a r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hb : ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S b r) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) 1)
    (hreg : ∀ μ ∈ Ioo a b,
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 →
        ((imInnerSymplecticForm F).crossingForm
          ((dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F)
          ((deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1) μ : F →L[ℝ] F) :
            F →ₗ[ℝ] F)).Nondegenerate)
    {B₀ B₁ : F →L[ℝ] F} (R : Path B₀ B₁)
    (hR : ∀ s u v, imInnerSymplecticForm F (R s u) (R s v) = imInnerSymplecticForm F u v)
    (hRf : ∀ s : unitInterval, R s = dysonSeriesLeft (fun r : ℝ ↦ S (a + s * (b - a)) r) 1) :
    (domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun μ ↦ I • CircleSobolev.loopOperator 1 (S μ)) a b : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex R hR := by
  have hd' : 0 < b - a := sub_pos.2 hab
  -- The return maps, their parameter derivatives, and the signature of their crossing form.
  let X : ℝ → F →ₗ[ℝ] F := fun μ ↦ (dysonSeriesLeft (fun r : ℝ ↦ S μ r) 1 : F →L[ℝ] F)
  let X' : ℝ → F →L[ℝ] F := deriv fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1
  let Γ : ℝ → ℤ := fun μ ↦ (sigPos ((imInnerSymplecticForm F).crossingForm (X μ) (X' μ)) : ℤ) -
    sigNeg ((imInnerSymplecticForm F).crossingForm (X μ) (X' μ))
  have hsum : ∑ᶠ s ∈ Ioo (0 : ℝ) 1, Γ (a + s * (b - a)) = ∑ᶠ μ ∈ Ioo a b, Γ μ :=
    finsum_mem_eq_of_bijOn _ (bijOn_add_mul_sub_Ioo hab) fun _ _ ↦ rfl
  rw [(imInnerSymplecticForm F).conleyZehnderIndex_eq_neg_crossingForm_add_finsum R hR
      (f := fun s ↦ dysonSeriesLeft (fun r : ℝ ↦ S (a + s * (b - a)) r) 1)
      (f' := fun s ↦ (b - a) • deriv (fun ν ↦ dysonSeriesLeft (fun r : ℝ ↦ S ν r) 1)
        (a + s * (b - a))) hRf
      (fun s _ _ ↦ ((hasDerivAt_dysonSeriesLeft_one hd hS' _).scomp s
        ((hasDerivAt_mul_const (b - a)).const_add a)).hasDerivWithinAt)
      fun s hs hE ↦ ?_,
    domainSpectralFlow_I_smul_loopOperator_eq_finsum hS hd hS' hab.le ha hb hreg]
  · -- Along the segment the derivative of the return maps is scaled by `b - a`, keeping signatures.
    simp only [ContinuousLinearMap.toLinearMap_smul,
      SymplecticForm.sigPos_crossingForm_smul_of_pos _ _ _ hd',
      SymplecticForm.sigNeg_crossingForm_smul_of_pos _ _ _ hd']
    -- `rw` rather than `simp`: the crossing form's type depends on the return map.
    rw [zero_mul, add_zero, one_mul, add_sub_cancel,
      SymplecticForm.sigPos_sub_sigNeg_crossingForm_eq_zero _ ha,
      SymplecticForm.sigPos_sub_sigNeg_crossingForm_eq_zero _ hb, hsum, add_zero, Int.cast_zero,
      zero_div, zero_add, ← Int.cast_neg]
    simp_rw [← finsum_neg_distrib]
    exact congrArg _ (finsum_congr fun μ ↦ finsum_congr fun _ ↦ by simp only [Γ, X, X']; ring)
  · -- Every crossing is interior and regular.
    rw [ContinuousLinearMap.toLinearMap_smul, SymplecticForm.crossingForm_smul,
      QuadraticMap.nondegenerate_smul_iff (IsUnit.mk0 _ hd'.ne')]
    rcases hs.1.eq_or_lt with rfl | hs₀
    · exact absurd (by simpa using hE) ha
    rcases hs.2.eq_or_lt with rfl | hs₁
    · exact absurd (by simpa using hE) hb
    exact hreg _ ((bijOn_add_mul_sub_Ioo hab).mapsTo ⟨hs₀, hs₁⟩) hE

end TauCeti.Floer
