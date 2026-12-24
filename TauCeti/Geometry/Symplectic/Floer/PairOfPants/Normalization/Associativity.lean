/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Normalization.Continuation
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.Instances.Real.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalizing the Hamiltonians of the associativity family

A Hamiltonian is determined by its Hamiltonian vector field only up to a function of time:
$`H(t, x)` and $`H(t, x) + k(t)` generate the same flow, have the same one-periodic orbits and give
the same Floer equation. This file shows how the energy identity of the associativity family,

$`\int E = \int u^*\omega + \left(\sum_i \int_0^1 H_i(t, x_i(t))\,dt - \int_0^1 \operatorname{Hout}(t, \operatorname{xout}(t))\,dt\right) - \int R_{K_{\tau}}(u)`

({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`),
absorbs a change of normalization of all four kinds of Hamiltonians of the family: the input
Hamiltonians $`H(i)`, the output Hamiltonian $`\operatorname{Hout}`, and the neck Hamiltonians $`G`
and $`G'` of the two broken compositions $`(x_1 x_2) x_3` and $`x_1 (x_2 x_3)`, for a manifold
target with a two-form $`\omega`, such as a closed symplectic manifold. The integrated curvature of
the family enters the support bounds and energy cutoffs of the associativity homotopy, so this is
the bookkeeping of those bounds under the changes of normalization of the Hamiltonians.

The family
$`K_{\tau} = \operatorname{associativityPerturbation}(H, \operatorname{Hout}, G, G', L, \tau)` is
additive in the Hamiltonians, so normalizing $`H(i)` by $`k(i)`, $`\operatorname{Hout}` by
$`\operatorname{kout}`, $`G` by $`\operatorname{kG}` and $`G'` by $`\operatorname{kG}'` adds to it
the member $`\kappa_{\tau}` of the family of the target-independent Hamiltonians $`k(i)`,
$`\operatorname{kout}`, $`\operatorname{kG}` and $`\operatorname{kG}'`
({forward}`TauCeti.Floer.associativityPerturbation_add_const`), which has no Hamiltonian vector
field and does not depend on the target at all
({forward}`TauCeti.Floer.associativityPerturbation_const_target`). Consequently:

* the perturbed derivative $`du - X_K`, hence the Floer equation, and the Floer energy density are
  unchanged ({forward}`TauCeti.SmoothTwoForm.perturbedMFDeriv_associativityPerturbation_add_const`,
  {forward}`TauCeti.SmoothTwoForm.floerEnergyDensity_associativityPerturbation_add_const`);
* off the input punctures of the configuration at $`\tau`, the curvature changes by the curvature of
  $`\kappa_{\tau}`, which does not depend on the target point
  ({forward}`TauCeti.SmoothTwoForm.hamiltonianCurvature_associativityPerturbation_add_const`,
  {forward}`TauCeti.SmoothTwoForm.hamiltonianCurvature_associativityPerturbation_const_target`);
* for a neck length $`L > 4` and period-one $`C^1` functions $`k(i)`, $`\operatorname{kout}`,
  $`\operatorname{kG}` and $`\operatorname{kG}'`, the curvature of $`\kappa_{\tau}` integrates over
  the sphere minus its punctures to $`\sum_i \int_0^1 k(i) - \int_0^1 \operatorname{kout}`, at every
  $`\tau`
  ({forward}`TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_associativityPerturbation_const`).
  The normalizations $`\operatorname{kG}` and $`\operatorname{kG}'` of the necks contribute nothing:
  a neck is glued between an output end and an input end carrying the same Hamiltonian, so its two
  boundary terms cancel.

So, for period-one $`C^1` Hamiltonians and normalizations, along every map whose curvature for $`H`,
$`\operatorname{Hout}`, $`G` and $`G'` is integrable, the integrated curvature changes by
$`\sum_i \int_0^1 k(i) - \int_0^1 \operatorname{kout}`
({forward}`TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_associativityPerturbation_add_const`),
which is exactly the change of the Hamiltonian terms at the asymptotic loops. The two changes cancel
in the energy identity, as they must, since the energy itself is unchanged.

The curvature of $`\kappa_{\tau}` is the exterior derivative
$`\partial_s \kappa_t - \partial_t \kappa_s` of a one-form on the domain, the same for every target.
Its integral is computed once, on $`\mathbb{C}` with its standard symplectic form, by the energy
identity along the constant map $`0`, whose energy and area vanish, as for the sphere with moving
input ends in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Normalization.MovingEnds`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  curvature of Hamiltonian perturbations and the energy identity.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Topology

namespace TauCeti

namespace Floer

variable {M : Type*}

/-- *Normalizing the Hamiltonians of the associativity family.* Adding functions $`k(i)`,
{lean}`kout`, {lean}`kG` and {lean}`kG'` of time to the input, output and neck Hamiltonians adds the
member of the family of the target-independent Hamiltonians $`k(i)`, {lean}`kout`, {lean}`kG` and
{lean}`kG'`. -/
theorem associativityPerturbation_add_const (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ)
    (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (w : ℂ) (x : M) :
    associativityPerturbation (fun i t y ↦ H i t y + k i t) (fun t y ↦ Hout t y + kout t)
        (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ w x =
      associativityPerturbation H Hout G G' L τ w x +
        associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ w x := by
  -- A neck Hamiltonian placed at a puncture is a family of Hamiltonians indexed by the punctures.
  have hs (q : Puncture) (F : ℝ → M → ℝ) (c : ℝ → ℝ) :
      (Pi.single q (fun t y ↦ F t y + c t) : Puncture → ℝ → M → ℝ) =
        fun r t y ↦ (Pi.single q F : Puncture → ℝ → M → ℝ) r t y +
          (Pi.single q c : Puncture → ℝ → ℝ) r t :=
    funext fun r ↦ (Pi.apply_single₂ (fun _ (F : ℝ → M → ℝ) (c : ℝ → ℝ) t y ↦ F t y + c t)
      (fun _ ↦ by funext t y; simp) q F c r).symm
  simp only [associativityPerturbation_def, puncturedSpherePerturbation_add_const, hs,
    plumbedPerturbation_add_const, pi_single_const_target, smul_add]
  abel

/-- *The associativity family of target-independent Hamiltonians does not depend on the
target*: its values at points of {lean}`M` and of {lean}`N` agree. -/
theorem associativityPerturbation_const_target {N : Type*} (k : Fin 3 → ℝ → ℝ)
    (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (w : ℂ) (x : M) (y : N) :
    associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ w x =
      associativityPerturbation (fun i t (_ : N) ↦ k i t) (fun t (_ : N) ↦ kout t)
        (fun t (_ : N) ↦ kG t) (fun t (_ : N) ↦ kG' t) L τ w y := by
  simp only [associativityPerturbation_def, pi_single_const_target (M := M),
    pi_single_const_target (M := N), plumbedPerturbation_const_target _ _ _ L w x y]
  congr 2
  ext v
  simp only [puncturedSpherePerturbation_def, add_apply, sum_apply, inputEndPerturbation_apply,
    positivePlanePerturbation_def, negativePlanePerturbation_def]

/-- The components of the family of target-independent Hamiltonians, as functions of the domain
point alone: their values at any target point {lean}`y`. -/
private theorem associativityPerturbation_const_target_fun (k : Fin 3 → ℝ → ℝ)
    (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (y : M) (v : ℂ) :
    (fun z (x : M) ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t)
        (fun t (_ : M) ↦ kout t) (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ
        (Complex.equivRealProdCLM.symm z) x v) =
      fun z _ ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) y
        v := by
  funext z x
  rw [associativityPerturbation_const_target k kout kG kG' L τ _ x y]

/-- The components of the normalized family are the components of the original one plus those of
the family of the normalizing functions, evaluated at any target point {lean}`y`. -/
private theorem associativityPerturbation_add_const_fun (H : Fin 3 → ℝ → M → ℝ)
    (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (y : M) (v : ℂ) :
    (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
        (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
        (Complex.equivRealProdCLM.symm z) x v) =
      fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x v +
        associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) y
          v := by
  funext z x
  rw [associativityPerturbation_add_const, add_apply,
    associativityPerturbation_const_target k kout kG kG' L τ _ x y]

end Floer

namespace SmoothTwoForm

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace E']
  {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {k : Fin 3 → ℝ → ℝ} {kout kG kG' : ℝ → ℝ}
  {L : ℝ}

/-- *Normalizing the Hamiltonians does not change the Floer equation along the associativity
family.* The perturbed derivative $`du - X_K` of any map into {lean}`M` is the same for the
Hamiltonians $`H(i)`, {lean}`Hout`, {lean}`G`, {lean}`G'` and for $`H(i) + k(i)`,
$`\operatorname{Hout} + \operatorname{kout}`, $`G + \operatorname{kG}`, $`G' + \operatorname{kG}'`.
-/
@[simp]
theorem perturbedMFDeriv_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ)
    (L τ : ℝ) (u : ℝ × ℝ → M) :
    ω.perturbedMFDeriv
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) u =
      ω.perturbedMFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u := by
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    perturbedMFDeriv_add_const]

/-- *Normalizing the Hamiltonians does not change the energy density along the associativity
family.* -/
@[simp]
theorem floerEnergyDensity_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ)
    (L τ : ℝ) (u : ℝ × ℝ → M) :
    ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) u =
      ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u := by
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    floerEnergyDensity_add_const]

/-- The curvature of the associativity family of target-independent Hamiltonians does not depend
on the target point. -/
theorem hamiltonianCurvature_associativityPerturbation_const_target (ω : SmoothTwoForm I M)
    (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (z : ℝ × ℝ) (x y : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z x =
      ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z y := by
  rw [associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x, hamiltonianCurvature_const,
    hamiltonianCurvature_const]

/-- Period-one continuous normalizations of the four kinds of Hamiltonian of the associativity
family are bounded. -/
private theorem exists_abs_le_associativity_const (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') :
    ∃ (B : Fin 3 → ℝ) (Bout BG BG' : ℝ), (∀ i t, |k i t| ≤ B i) ∧ (∀ t, |kout t| ≤ Bout) ∧
      (∀ t, |kG t| ≤ BG) ∧ ∀ t, |kG' t| ≤ BG' := by
  choose B hB using fun i ↦ (hk i).exists_forall_norm_le one_ne_zero (hks i).continuous
  obtain ⟨Bout, hBout⟩ := hkout.exists_forall_norm_le one_ne_zero hkouts.continuous
  obtain ⟨BG, hBG⟩ := hkG.exists_forall_norm_le one_ne_zero hkGs.continuous
  obtain ⟨BG', hBG'⟩ := hkG'.exists_forall_norm_le one_ne_zero hkG's.continuous
  exact ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩

/-- *The curvature of the normalized associativity family.* Off the input punctures of the
configuration at {lean}`τ`, for a neck length $`L > 4`, the curvature of the family of the
Hamiltonians $`H(i) + k(i)`, $`\operatorname{Hout} + \operatorname{kout}`, $`G + \operatorname{kG}`
and $`G' + \operatorname{kG}'` is the curvature for $`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'`
plus the curvature of the family of the target-independent Hamiltonians $`k(i)`, {lean}`kout`,
{lean}`kG` and {lean}`kG'`. -/
theorem hamiltonianCurvature_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) {τ : ℝ} {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) z x =
      ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z x +
        ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
            (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
            (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z x := by
  have hdk (v : ℂ) := differentiableAt_associativityPerturbation_domain (I := I)
    (H := fun i t (_ : M) ↦ k i t) (Hout := fun t _ ↦ kout t) (G := fun t _ ↦ kG t)
    (G' := fun t _ ↦ kG' t) (fun i ↦ (hk i).comp (Function.const _))
    (fun i ↦ (hks i).contMDiff.comp contMDiff_fst) (hkout.comp (Function.const _))
    (hkouts.contMDiff.comp contMDiff_fst) (hkG.comp (Function.const _))
    (hkGs.contMDiff.comp contMDiff_fst) (hkG'.comp (Function.const _))
    (hkG's.contMDiff.comp contMDiff_fst) hL hz x v
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ x,
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ x,
    hamiltonianCurvature_add_const ω
      (differentiableAt_associativityPerturbation_domain hH hHs hHout hHouts hG hGs hG' hG's hL
        hz x 1)
      (differentiableAt_associativityPerturbation_domain hH hHs hHout hHouts hG hGs hG' hG's hL
        hz x Complex.I)
      (hdk 1) (hdk Complex.I),
    associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x]

/-- The curvature of the associativity family of target-independent Hamiltonians is the exterior
derivative of a one-form on the domain, whatever the target, so it is the curvature computed on
$`\mathbb{C}` with its standard symplectic form, at $`0`. -/
private theorem hamiltonianCurvature_associativityPerturbation_const_eq_complex
    (ω : SmoothTwoForm I M) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (z : ℝ × ℝ)
    (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z x =
      stdComplexSymplecticForm.constSmooth.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
          (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
          (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z 0 := by
  rw [associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x, hamiltonianCurvature_const,
    associativityPerturbation_const_target_fun k kout kG kG' L τ (0 : ℂ),
    associativityPerturbation_const_target_fun k kout kG kG' L τ (0 : ℂ),
    hamiltonianCurvature_const]
  -- Both sides are the same exterior derivative of a one-form on the domain.
  simp only [associativityPerturbation_const_target k kout kG kG' L τ _ x (0 : ℂ)]

/-- *The integrated curvature of a normalization of the associativity family.* For a neck length
$`L > 4` and period-one $`C^1` functions $`k(i)`, {lean}`kout`, {lean}`kG` and {lean}`kG'` of time,
the curvature of the member at {lean}`τ` of the associativity family of the target-independent
Hamiltonians $`k(i)`, {lean}`kout`, {lean}`kG` and {lean}`kG'` on {lean}`M` integrates over the
sphere minus the input punctures of the configuration at {lean}`τ` to
$`\sum_i \int_0^1 k(i) - \int_0^1 \operatorname{kout}`, along any map {lean}`u` and at every
{lean}`τ`. The normalizations of the necks contribute nothing. -/
theorem setIntegral_hamiltonianCurvature_associativityPerturbation_const (ω : SmoothTwoForm I M)
    (hk : ∀ i, Periodic (k i) 1) (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1)
    (hkouts : ContDiff ℝ 1 kout) (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG)
    (hkG' : Periodic kG' 1) (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) (τ : ℝ) (u : ℝ × ℝ → M) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z) =
      (∑ i, ∫ t in (0 : ℝ)..1, k i t) - ∫ t in (0 : ℝ)..1, kout t := by
  rw [integral_congr_ae (Eventually.of_forall fun z ↦
    hamiltonianCurvature_associativityPerturbation_const_eq_complex ω k kout kG kG' L τ z (u z))]
  obtain ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩ :=
    exists_abs_le_associativity_const hk hks hkout hkouts hkG hkGs hkG' hkG's
  -- Along the constant map `0`, the energy density and the area density vanish.
  have hE : stdComplexSymplecticForm.constSmooth.floerEnergyDensity
      (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
        (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
        (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I)
      (fun _ ↦ (0 : ℂ)) = 0 := by
    funext z
    rw [SymplecticForm.floerEnergyDensity_constSmooth,
      associativityPerturbation_const_target_fun k kout kG kG' L τ 0,
      associativityPerturbation_const_target_fun k kout kG kG' L τ 0,
      SymplecticForm.floerEnergyDensity_def, SymplecticForm.perturbedFDeriv_const]
    simp
  have hA : (fun z : ℝ × ℝ ↦ (SmoothBundleForm.eval₂ stdComplexSymplecticForm.constSmooth
      ((fun _ ↦ (0 : ℂ)) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun _ ↦ (0 : ℂ)) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun _ ↦ (0 : ℂ)) z stdComplexLineImag) : ℝ)) = 0 := by
    funext z
    rw [SymplecticForm.eval₂_constSmooth_mfderiv_stdComplexLine _ (fun _ ↦ (0 : ℂ)) z]
    simp
  -- The energy identity for the constant map `0` leaves only the curvature and the end terms.
  have hid := IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation
    (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm)
    (H := fun i t (_ : ℂ) ↦ k i t) (Hout := fun t _ ↦ kout t) (G := fun t _ ↦ kG t)
    (G' := fun t _ ↦ kG' t) (fun i ↦ (hk i).comp (Function.const _))
    (fun i ↦ (hks i).contMDiff.comp contMDiff_fst) (hkout.comp (Function.const _))
    (hkouts.contMDiff.comp contMDiff_fst) (hkG.comp (Function.const _))
    (hkGs.contMDiff.comp contMDiff_fst) (hkG'.comp (Function.const _))
    (hkG's.contMDiff.comp contMDiff_fst) hL τ (B := B) (fun i t _ ↦ hB i t)
    (fun t _ ↦ hBout t) (fun t _ ↦ hBG t) (fun t _ ↦ hBG' t) (u := fun _ ↦ (0 : ℂ))
    contMDiffOn_const (x := fun _ _ ↦ 0) (xout := fun _ ↦ 0) (fun _ _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_const_nhds) (by rw [hE]; exact integrableOn_zero)
    (by rw [hA]; exact integrableOn_zero)
  rw [hE, hA] at hid
  simp only [integral_zero', zero_add] at hid
  linarith

/-- *Normalizing the Hamiltonians shifts the integrated curvature of the associativity family.* For
a neck length $`L > 4`, along a map whose curvature for $`H(i)`, {lean}`Hout`, {lean}`G` and
{lean}`G'` is integrable over the sphere minus the input punctures of the configuration at
{lean}`τ`, the integrated curvature of the family of the Hamiltonians $`H(i) + k(i)`,
$`\operatorname{Hout} + \operatorname{kout}`, $`G + \operatorname{kG}` and
$`G' + \operatorname{kG}'` is the integrated curvature for $`H(i)`, {lean}`Hout`, {lean}`G` and
{lean}`G'` plus $`\sum_i \int_0^1 k(i) - \int_0^1 \operatorname{kout}`. This is also the change of
the Hamiltonian terms
$`\sum_i \int_0^1 H_i(t, x_i(t))\,dt - \int_0^1 \operatorname{Hout}(t, \operatorname{xout}(t))\,dt`
of the energy identity
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, so the
two changes cancel and the energy identity for the normalized Hamiltonians is the one for $`H(i)`,
{lean}`Hout`, {lean}`G` and {lean}`G'`. -/
theorem setIntegral_hamiltonianCurvature_associativityPerturbation_add_const
    (ω : SmoothTwoForm I M) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) (τ : ℝ) {u : ℝ × ℝ → M}
    (hu : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, k i t) - ∫ t in (0 : ℝ)..1, kout t) := by
  obtain ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩ :=
    exists_abs_le_associativity_const hk hks hkout hkouts hkG hkGs hkG' hkG's
  have hS : IsOpen {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
    isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  -- The curvature of the normalization is the exterior derivative of a one-form on the domain, so
  -- it is measurable, and its integrated absolute value is bounded uniformly in `τ`.
  have hκ : Integrable (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) := by
    refine ⟨?_, (ω.lintegral_enorm_hamiltonianCurvature_associativityPerturbation_le
      (fun i ↦ (hk i).comp (Function.const _))
      (fun i ↦ (hks i).contMDiff.comp contMDiff_fst) (hkout.comp (Function.const _))
      (hkouts.contMDiff.comp contMDiff_fst) (hkG.comp (Function.const _))
      (hkGs.contMDiff.comp contMDiff_fst) (hkG'.comp (Function.const _))
      (hkG's.contMDiff.comp contMDiff_fst) hL τ (B := B) (fun i t _ ↦ hB i t)
      (fun t _ ↦ hBout t) (fun t _ ↦ hBG t) (fun t _ ↦ hBG' t) u).trans_lt
      (by simp [ENNReal.mul_lt_top, ENNReal.add_lt_top, ENNReal.sum_lt_top])⟩
    simp_rw [associativityPerturbation_const_target_fun k kout kG kG' L τ (u 0),
      hamiltonianCurvature_const]
    fun_prop
  rw [← ω.setIntegral_hamiltonianCurvature_associativityPerturbation_const hk hks hkout hkouts hkG
    hkGs hkG' hkG's hL τ u, ← integral_add hu hκ.integrableOn]
  exact setIntegral_congr_fun hS.measurableSet fun z hz ↦
    ω.hamiltonianCurvature_associativityPerturbation_add_const hH hHs hHout hHouts hG hGs hG'
      hG's hk hks hkout hkouts hkG hkGs hkG' hkG's hL hz (u z)

end SmoothTwoForm

end TauCeti
