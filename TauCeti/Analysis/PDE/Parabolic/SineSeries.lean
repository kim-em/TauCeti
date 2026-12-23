/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Semigroup
public import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat equation on an interval in the sine basis

Let $`u : \mathbb{R} \to H^1_0(a, b)` be a weak solution of the heat equation
$`\partial_t u - \Delta u = 0` in $`(t_0, t_1) \times (a, b)` with zero boundary values: the image
of $`u` in $`H^{-1}(a, b)` has a weak time derivative $`u'` with
$`u'(t)(v) + \int_a^b \partial_x u(t) \, \partial_x v = 0` for every $`v \in H^1_0(a, b)` and almost
every $`t`, and $`t \mapsto u(t) \in L^2(a, b)` has a representative $`w` continuous on
$`[t_0, t_1]`. These are hypotheses of the results below, and $`u` need only be integrable in time,
not square integrable. The weak solutions of
{name (scope := "TauCeti.Analysis.PDE.Parabolic.DirichletProblem")}`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`
(in {module -checked}`TauCeti.Analysis.PDE.Parabolic.DirichletProblem`), which lie in
$`L^2(t_0, t_1; H^1_0(a, b))`, satisfy them.

In the sine basis $`e_k = \sqrt{2 / (b - a)} \sin((k + 1) \pi (x - a) / (b - a))` of $`L^2(a, b)`
({name}`TauCeti.PDE.sineHilbertBasis`), made of Dirichlet eigenfunctions with eigenvalues
$`\kappa_k = ((k + 1) \pi / (b - a))^2`, the heat flow is Fourier's separation of variables:

* each coefficient of the continuous representative decays at the rate of its eigenvalue,
  $`\langle e_k, w(t) \rangle = e^{-\kappa_k (t - t_0)} \langle e_k, w(t_0) \rangle` for
  $`t \in [t_0, t_1]`
  ({forward}`TauCeti.PDE.inner_sineHilbertBasis_eq_exp_mul_of_hasWeakLineDerivOn_gelfandDual`),
  since by Duhamel's formula $`w(t)` is the Dirichlet semigroup applied to $`w t_0`, and the
  semigroup is the eigenfunction expansion ({name}`TauCeti.PDE.hasSum_dirichletSemigroup_apply`);
* for almost every $`t`, the Dirichlet energy of $`u` is
  $`\int_a^b |\partial_x u(t)|^2 = \sum_k \kappa_k e^{-2 \kappa_k (t - t_0)} \langle e_k, w(t_0) \rangle^2`
  ({forward}`TauCeti.PDE.ae_hasSum_energyFormH1_of_hasWeakLineDerivOn_gelfandDual`), by Parseval's
  identity for the Dirichlet energy ({name}`TauCeti.PDE.hasSum_energyFormH1_self_intervalDomain`).

The initial value $`w t_0` lies in $`H^1_0(a, b)` exactly when
$`\sum_k \kappa_k \langle e_k, w(t_0) \rangle^2 < \infty`
({name}`TauCeti.PDE.exists_value_eq_iff_summable_intervalDomain`), the value at $`t = t_0` of the
series for the energy. The example $`\sum_k \sin(k x) / k` on $`(0, \pi)`, whose energy blows up as
$`t \downarrow 0`, is in {module -checked}`TauCeti.Examples.Analysis.PDE.Parabolic.SineSeries`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.9.2 (the embedding of the energy space
  into $`C([0, T]; L^2)`) and §7.1 (weak solutions of second-order parabolic equations).
* G. B. Folland, _Fourier Analysis and its Applications_, §4.2 (the heat equation on an interval
  by sine series).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Real InnerProductSpace

variable {a b : ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup

section Heat

variable {t₀ t₁ : ℝ}

/-- *The heat equation on an interval in sine coefficients.* Let {lean}`u` be a weak solution of
$`\partial_t u - \Delta u = 0` in $`(t_0, t_1) \times (a, b)` with zero boundary values, and
{lean}`w` the continuous $`L^2(a, b)`-valued representative of {lean}`u`. Then for
$`t \in [t_0, t_1]` each sine coefficient of {lean}`w t` decays at the rate of its eigenvalue:
$`\langle e_k, w(t) \rangle = \exp(-((k + 1) \pi / (b - a))^2 (t - t_0)) \langle e_k, w(t_0) \rangle`,
with $`(e_k)` the sine basis {name}`TauCeti.PDE.sineHilbertBasis`. Of {lean}`u` itself only
integrability in time is assumed. -/
theorem inner_sineHilbertBasis_eq_exp_mul_of_hasWeakLineDerivOn_gelfandDual (hab : a < b)
    {u : ℝ → W1p0 volume (intervalDomain a b) 2}
    {u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : IntegrableOn u (Ioo t₀ t₁))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
      u' t v + energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (k : ℕ) :
    ⟪sineHilbertBasis hab k, w t⟫_ℝ =
      Real.exp (-((((k : ℝ) + 1) * π / (b - a)) ^ 2 * (t - t₀))) *
        ⟪sineHilbertBasis hab k, w t₀⟫_ℝ := by
  obtain ⟨hcoeff, hcoercive⟩ := exists_isCoercive_laplacian_of_isBounded (n := 0)
    (isBounded_intervalDomain (a := a) (b := b))
  choose v hv using exists_value_eq_sineHilbertBasis hab
  exact inner_eq_exp_mul_of_hasWeakLineDerivOn_gelfandDual hcoeff hcoercive (sineHilbertBasis hab)
    (fun i => (hv i).1) (fun i => (hv i).2) hd hu heq hw hae ht k

/-- *The Dirichlet energy of the heat flow on an interval.* Let {lean}`u` be a weak solution of
$`\partial_t u - \Delta u = 0` in $`(t_0, t_1) \times (a, b)` with zero boundary values, {lean}`w`
its continuous $`L^2(a, b)`-valued representative and $`c_k = \langle e_k, w(t_0) \rangle` the sine
coefficients of its initial value. Then for almost every $`t \in (t_0, t_1)`, with
$`\kappa_k = ((k + 1) \pi / (b - a))^2`,

$`\int_a^b |\partial_x u(t)|^2 = \sum_k \kappa_k \exp(-2 \kappa_k (t - t_0)) c_k^2`.

Of {lean}`u` itself only integrability in time is assumed. -/
theorem ae_hasSum_energyFormH1_of_hasWeakLineDerivOn_gelfandDual (hab : a < b)
    {u : ℝ → W1p0 volume (intervalDomain a b) 2}
    {u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : IntegrableOn u (Ioo t₀ t₁))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
      u' t v + energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      HasSum (fun k : ℕ => (((k : ℝ) + 1) * π / (b - a)) ^ 2 *
          Real.exp (-(2 * (((k : ℝ) + 1) * π / (b - a)) ^ 2 * (t - t₀))) *
            ⟪sineHilbertBasis hab k, w t₀⟫_ℝ ^ 2)
        (energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
          (u t : W1p volume (intervalDomain a b) 2)) := by
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t h₁ h₂
  convert hasSum_energyFormH1_self_intervalDomain hab (u t) using 2 with k
  rw [← W1p0.valueL_apply, h₁, inner_sineHilbertBasis_eq_exp_mul_of_hasWeakLineDerivOn_gelfandDual
    hab hd hu heq hw hae (Ioo_subset_Icc_self h₂) k, mul_pow, sq (Real.exp _), ← Real.exp_add]
  ring_nf

end Heat

end PDE

end TauCeti
