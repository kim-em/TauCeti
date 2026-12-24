/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.Limit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of the input-exchange family at cap classes of its asymptotic orbits

Graded commutativity of the pair-of-pants product is proved with the input-exchange family $`K_c`,
given by {name}`TauCeti.Floer.exchangePerturbation` applied to $`H` and $`c`, $`0 \le c \le 1`, of
perturbation data on the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, whose output end is the
end at $`\infty` recentred at $`c`. The rigid members of the family are counted, like the pairs of
pants, by their classes relative to cap classes of their asymptotic orbits, and the coefficients of
the commutativity homotopy are supported when the classes contributing between given capped orbits
have area bounded below. This file proves the energy identity of a member of the family at cap
classes, and the action bound and the energy cutoff it gives, uniformly in $`c`. They are the
cap-class forms of the identity and bounds of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CappedOrbit`, which
cap the output by the disc glued from the input caps, and the input-exchange counterparts of those
of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass` for the pair of pants.

Let $`u` be a member of the family, a smooth map of $`S` into a closed manifold $`M` with a closed
nondegenerate two-form $`\omega`, whose loops along the input ends $`0`, $`1` and the recentred
output end converge, in $`C^1` through charts, to loops $`\gamma_0`, $`\gamma_1` and $`\gamma`. The
member $`c` of the family is the pullback of the pair-of-pants datum along the diffeomorphism
$`\Phi_c` of the plane ({name}`TauCeti.Floer.exchangeMap`), which is the identity on the input ends
beyond the height $`0` ({name}`TauCeti.Floer.exchangeMap_endChart`) and the translation by $`c` on
the output end beyond the height $`1` ({name}`TauCeti.Floer.exchangeMap_endChart_inf`). So
$`u \circ \Phi_c` is a map of $`S` with the same asymptotic loops along the unrecentred ends
({name}`TauCeti.Floer.tendsto_comp_exchangeMap_comp_endChart`,
{name}`TauCeti.Floer.tendsto_comp_exchangeMap_comp_endChart_inf`), and the class of $`u` relative to
cap classes $`\kappa_0`, $`\kappa_1`, $`\kappa` of the three loops is the class of
$`u \circ \Phi_c`: the difference between $`\kappa` and the cap class $`\kappa_0 \sqcup_u \kappa_1`
glued from $`\kappa_0` and $`\kappa_1` along the seamed pair of pants of $`u \circ \Phi_c`
({name}`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`).

* *The energy identity.* If the energy density of $`u` for $`K_c` and its symplectic area density
  are integrable over $`S`, then
  $`E(u) = A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + \omega(A) - \int_S R_{K_c}(u)`
  for the class $`A = (\kappa_0 \sqcup_u \kappa_1) \mathbin{-_v} \kappa` (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action)}`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action`).
  It is the cap-class identity of the pair of pants for $`u \circ \Phi_c`, whose energy and
  integrated curvature for the pair-of-pants datum are those of $`u` for $`K_c` by the change of
  variables along $`\Phi_c`.
* *The action bound and the energy cutoff.* Let $`u` solve the Floer equation for $`K_c` with almost
  complex structures tamed by $`\omega`, with $`|H_q| \le B_q`. Its energy is then integrable and
  nonnegative, and its integrated curvature is at most $`B_0 + B_1 + B_{\infty}` in absolute value,
  so:
  - $`-(B_0 + B_1 + B_{\infty}) \le A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + \omega(A)`
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation)}`neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation`),
    the lower bound on the area of the classes counted by the commutativity homotopy between given
    capped orbits behind the support of its coefficients;
  - $`E(u) \le A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + \omega(A) + B_0 + B_1 + B_{\infty}`
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add)}`integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add`),
    the energy cutoff behind the compactness of the moduli spaces of the family contributing to a
    class of bounded area.

  Both constants are those of the pair of pants and do not depend on $`c`.

The Floer equation for $`K_c` is not the Floer equation of the pair-of-pants datum along
$`u \circ \Phi_c`, since $`\Phi_c` is not holomorphic, so the bounds are not those of the pair of
pants for $`u \circ \Phi_c`: they come from the nonnegativity of the energy density of $`u` itself.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes and energies of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G V V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {u : ℝ × ℝ → M} {c : ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- *Finite energy along the input-exchange family from converging end loops.* A Floer solution
{lean}`u` of the member {lean}`c` of the input-exchange family, for almost complex structures tamed
by {lean}`ω`, with integrable symplectic area density and whose loops converge along the input ends
and the recentred output end, jointly in the height and the angle, has integrable energy density.
None of the further hypotheses on the ends of the energy identity at cap classes is needed, so the
bounds on the energy with cylindrical ends derive finite energy from this rather than assuming it.
-/
theorem integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  -- The Hamiltonian terms along the circles of the ends of `u ∘ Φ_c` converge, and they are
  -- eventually those of `u` along the circles of the input ends and of the recentred output end.
  have hh := tendsto_intervalIntegral_endChart_puncture_rec
    (continuousOn_comp_exchangeMap hc hu.continuousOn) (fun q ↦ (hHs q).continuous)
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
  refine hω.integrableOn_floerEnergyDensity_exchangePerturbation hH hHs hc₀ hc₁ hu hJ hfloer ?_
    (fun q hq ↦ (hh q).congr' ?_) ((hh inf).congr' ?_)
  · simpa only [eval₂_mfderiv_stdComplexLine ω] using hA
  · exact (eventually_exchangeMap_endChart c hq).mono fun R hR ↦ by simp only [comp_apply, hR]
  · exact (eventually_exchangeMap_endChart_inf c).mono fun R hR ↦ by simp only [comp_apply, hR]

variable {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}

/-- *The energy identity of the input-exchange family at cap classes of its asymptotic orbits.* Let
{lean}`ω` be a closed nondegenerate two-form on a compact manifold {lean}`M`, and {lean}`a` a
homomorphism on $`H_2(M; \mathbb{Z})` which is the integral of {lean}`ω` on spherical classes based
at the base points of the loops {lean}`γ₀`, {lean}`γ₁` and {lean}`γ` below. Let $`K_c` be the member
$`c \in [0, 1]` of the input-exchange family of $`C^1` period-one Hamiltonians $`H_q`, and let
{lean}`u` be a smooth map of $`S` whose energy density for $`K_c` and symplectic area density are
integrable over $`S`, and whose loops along the input ends $`0`, $`1` and along the output end
recentred at {lean}`c` converge, in $`C^1` through charts as for a Floer solution at nondegenerate
orbits, to loops {lean}`γ₀`, {lean}`γ₁` and {lean}`γ`. Then for cap classes {lean}`κ₀`, {lean}`κ₁`,
{lean}`κ` of these loops

$`\int_S E = A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + a((\kappa_0 \sqcup_u \kappa_1) \mathbin{-_v} \kappa) - \int_S R_{K_c}(u)`,

where $`\kappa_0 \sqcup_u \kappa_1` is the cap class of {lean}`γ` glued from {lean}`κ₀` and
{lean}`κ₁` along the seamed pair of pants of $`u \circ \Phi_c`, whose loops along the unrecentred
ends are those of {lean}`u`. The smooth based caps {lean}`h₀₁`, {lean}`h₀`, {lean}`h₁` of the loops
of $`u \circ \Phi_c` at height $`0`, which are the loops of {lean}`u` there, enter the gluing, and
{lean}`hc₀'`, {lean}`hc₁'`, {lean}`hc'` those of the asymptotic loops define their actions. -/
theorem integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hc : |c| ≤ 1 := (abs_of_nonneg hc₀).trans_le hc₁
  have hK := contMDiffAt_exchangePerturbation_apply hH hHs c
  have hp := perturbationPullback_exchangeMap_exchangePerturbation (H := H) hc₀ hc₁
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by simp)
  -- Transport everything along `Φ_c`, which maps `S` onto itself, to the map `u ∘ Φ_c` and the
  -- pair-of-pants datum.
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u ∘ exchangeMap c)
      thricePuncturedSphereReal :=
    hu.comp (contDiff_exchangeMap c).contMDiff.contMDiffOn
      fun w hw ↦ (exchangeMap_mem_thricePuncturedSphereReal_iff hc w).2 hw
  have hs := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  rw [← himage] at hE
  have hEv := integrableOn_of_integrableOn_image_exchangeMap hc hs hE
    fun w hw ↦ ω.floerEnergyDensity_comp_exchangeMap hK hp hc hu₁ hw
  -- The area density of `u ∘ Φ_c` is integrable, by the change of variables along `Φ_c`.
  have hAv := ω.integrableOn_area_comp_exchangeMap hc hu₁ hA
  have hRv := integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hv.continuousOn
  have key := hω.integral_floerEnergyDensity_eq_action_add_action_sub_action
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun w x ↦ contMDiffAt_pairOfPantsPerturbation hH hHs w x)
    (fun q w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH
    (fun q ↦ (hHs q).continuous) hv hEv hAv hRv
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
    (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))
    hξ₀ hξp₀ hξΦ₀
    (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₀)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₀ (hconv₀ ε hε))
    hξ₁ hξp₁ hξΦ₁ (eventually_forall_comp_exchangeMap_endChart_mem (by decide) hsrc₁)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_le (by decide) Φ₁ (hconv₁ ε hε))
    hξ hξp hξΦ (eventually_forall_comp_exchangeMap_endChart_inf_mem hsrc)
    (fun ε hε ↦ eventually_forall_comp_exchangeMap_endChart_inf_le Φ (hconv ε hε))
    ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hEeq := ω.integral_floerEnergyDensity_image_exchangeMap hK hp hc hu₁ hs subset_rfl
  have hReq := ω.integral_hamiltonianCurvature_image_exchangeMap hK hp hc u hs subset_rfl
  rw [himage] at hEeq hReq
  rw [hEeq, hReq]
  exact key

/-- *The capped actions along the input-exchange family are bounded below.* Under the hypotheses of
{name}`integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action`, without
integrability of the energy density, let {lean}`u` solve the Floer equation
$`(du - X_{K_c})^{0,1} = 0` on $`S` for almost complex structures $`J(z)` on the tangent spaces
$`T_{u(z)} M` tamed by {lean}`ω`, with $`|H_q| \le B_q`. Since the energy is nonnegative and the
integrated curvature is at most $`B_0 + B_1 + B_{\infty}` in absolute value,

$`-(B_0 + B_1 + B_{\infty}) \le A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + a((\kappa_0 \sqcup_u \kappa_1) \mathbin{-_v} \kappa)`,

uniformly in {lean}`c`. This is the lower bound on the area of the classes of the members of the
family between given capped orbits behind the support of the coefficients of the commutativity
homotopy. -/
theorem neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -∑ q, B q ≤ SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) := by
  have hE := integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hω hH hHs hc₀ hc₁
    (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  have hid := integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action hω
    hH hHs hc₀ hc₁ hu hE hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp
    hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB
    hc₀ hc₁ u thricePuncturedSphereReal)).1
  have hpos := setIntegral_nonneg (μ := volume) isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith

/-- *The energy cutoff along the input-exchange family at cap classes.* Under the hypotheses of
{name}`neg_sum_le_action_add_action_sub_action_of_isComplexLinearMap_exchangePerturbation`, the
energy of the Floer solution {lean}`u` is at most

$`A_{H_0}(\gamma_0, \kappa_0) + A_{H_1}(\gamma_1, \kappa_1) - A_{H_{\infty}}(\gamma, \kappa) + a((\kappa_0 \sqcup_u \kappa_1) \mathbin{-_v} \kappa) + B_0 + B_1 + B_{\infty}`,

uniformly in {lean}`c`: bounding the actions and the area of the class of {lean}`u` bounds its
energy. -/
theorem integral_floerEnergyDensity_exchangePerturbation_le_action_add_action_sub_action_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (fun z ↦ u (endChart .inf z + (c, 0)))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target)
    (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (endChart .zero (s, t)) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (endChart .zero (s, t))) - ξ₀ t‖ +
      ‖fderiv ℝ (Φ₀ ∘ u ∘ endChart .zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart .one (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart .one (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart .one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart .inf (-s, t) + (c, 0)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart .inf (-s, t) + (c, 0))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart .inf (-z.1, z.2) + (c, 0)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀' : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁' : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
      (q := .one) (by decide)) v)
    (hc' : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a ch γ₀)
    (κ₁ : SphericalCapClass a ch γ₁) (κ : SphericalCapClass a ch γ)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀' κ₀ +
        SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁' κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) hc' κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t)))
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₀ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam
            (continuousOn_comp_exchangeMap ((abs_of_nonneg hc₀).trans_le hc₁) hu.continuousOn)
            (by decide) (fun t ↦ tendsto_comp_exchangeMap_comp_endChart (by decide) (hγ₁ t))
            (fun t ↦ tendsto_comp_exchangeMap_comp_endChart_inf (hγ t))) κ₁)
          -ᵥ κ) + ∑ q, B q := by
  have hE := integrableOn_floerEnergyDensity_exchangePerturbation_of_tendsto hω hH hHs hc₀ hc₁
    (hu.of_le (by simp)) hA hγ₀ hγ₁ hγ hJ hfloer
  have hid := integral_floerEnergyDensity_exchangePerturbation_eq_action_add_action_sub_action hω
    hH hHs hc₀ hc₁ hu hE hA hγ₀ hγ₁ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp
    hξΦ hsrc hconv ha₀ ha₁ ha hc₀' hc₁' h₀₁ h₀ h₁ hc' κ₀ κ₁ κ
  have hR := (abs_le.1 (abs_setIntegral_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB
    hc₀ hc₁ u thricePuncturedSphereReal)).1
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
