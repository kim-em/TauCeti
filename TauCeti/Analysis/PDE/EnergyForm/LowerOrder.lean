/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower-order terms of the divergence-form energy form on $`H^1(\Omega)`

With bounded drift $`b` and mass $`c`, or more generally whenever the drift and mass pairings are
integrable, the energy form

$`a(u, v) = \int_\Omega a^{ij} \partial_j u \, \partial_i v + b^i \partial_i u \, v + c u v`

of {module}`TauCeti.Analysis.PDE.EnergyForm.Sobolev` splits into its principal part and the pairing
of $`\langle b, \nabla u \rangle + c u` with $`v`. This file records that split and moves the
lower-order terms between the two sides of a weak equation.

## Main results

* {forward}`TauCeti.PDE.energyFormH1_eq_principal_add_setIntegral_of_integrable`: the energy form is
  that of its principal part plus the pairing of $`\langle b, \nabla u \rangle + c u` with $`v`, as
  soon as the drift and mass pairings are integrable;
  {forward}`TauCeti.PDE.energyFormH1_eq_principal_add_setIntegral` is the case of bounded
  lower-order coefficients; {forward}`TauCeti.PDE.memLp_inner_gradient` and
  {forward}`TauCeti.PDE.memLp_lowerOrder`: $`\langle b, \nabla u \rangle \in L^2(\Omega)` and
  $`\langle b, \nabla u \rangle + c u \in L^2(\Omega)`.
* {forward}`TauCeti.PDE.energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner_of_integrable`: with
  bounded principal and mass coefficients the energy form is that of the operator without drift plus
  the pairing $`\int_\Omega \langle b, \nabla u \rangle v`, as soon as this pairing is integrable;
  {forward}`TauCeti.PDE.energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner` is the case of a
  bounded drift.
* {forward}`TauCeti.PDE.integrable_inner_gradient_mul_value`: the pairing is integrable for a
  measurable drift $`\|b\| \le \beta + |d|` with $`d \in L^p(\Omega)` and a test
  $`v \in H^1(\Omega) \cap L^q(\Omega)`, $`1/p + 1/q = 1/2`, by the Hölder bound
  {name}`TauCeti.integrable_const_add_norm_mul_norm_mul_norm`.
* {forward}`TauCeti.PDE.lowerOrderL`: the lower-order part
  $`u \mapsto \langle b, \nabla u \rangle + c u` as a bounded operator
  $`H^1(\Omega) \to L^2(\Omega)`, with norm at most $`(\|b\|_{\infty} + \|c\|_{\infty}) \|J\|` for
  the jet map $`J` ({forward}`TauCeti.PDE.norm_lowerOrderL_le_eLpNorm`), and at most
  $`|\beta| + |\gamma|` for bounds $`\|b\| \le \beta`, $`|c| \le \gamma`
  ({forward}`TauCeti.PDE.norm_lowerOrderL_le`), and
  {forward}`TauCeti.PDE.energyFormH1_eq_principal_add_inner_lowerOrderL`: tested against
  $`H^1_0(\Omega)`, the energy form is that of its principal part plus the $`L^2` pairing of
  {forward}`TauCeti.PDE.lowerOrderL` with the value.
* {forward}`TauCeti.PDE.energyFormH1_principal_eq_setIntegral_sub` and
  {forward}`TauCeti.PDE.exists_forcing_energyFormH1_principal_eq`: a weak equation with bounded
  lower-order coefficients gives a weak equation for its principal part with the $`L^2` forcing
  $`f - \langle b, \nabla u \rangle - c u`;
  {forward}`TauCeti.PDE.energyFormH1_eq_setIntegral_of_principal_eq_sub` is the converse.
* {forward}`TauCeti.PDE.eLpNorm_sub_inner_gradient_sub_mul_value_le`: the bound
  $`\|f - \langle b, \nabla u \rangle - c u\|_2 \le \|f\|_2 + \|b\|_\infty \|\nabla u\|_2 + \|c\|_\infty \|u\|_2`
  on that forcing.

## References

L. C. Evans, _Partial Differential Equations_, Section 6.2; D. Gilbarg and N. Trudinger,
_Elliptic Partial Differential Equations of Second Order_, Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

/-- A bounded drift paired with the gradient of an $`H^1` function is square integrable. -/
theorem memLp_inner_gradient {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (u : W1p mu Omega 2) :
    MemLp (fun x => ⟪b x, W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega) :=
  MemLp.of_bilin (inner ℝ) 1 hb (Lp.memLp _) continuous_inner
    (.of_forall fun x => by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient u x))

/-- With bounded lower-order coefficients, $`\langle b, \nabla u \rangle + c u` is square
integrable. -/
theorem memLp_lowerOrder {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u : W1p mu Omega 2) :
    MemLp (fun x => ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) 2 (mu.restrict Omega) :=
  (memLp_inner_gradient hb u).add (hc.fun_mul (Lp.memLp _))

/-- With bounded lower-order coefficients, the forcing $`f - \langle b, \nabla u \rangle - c u` of
the principal equation is square integrable. -/
private theorem memLp_forcing_principal {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2) :
    MemLp (fun x => f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) 2
      (mu.restrict Omega) :=
  ((Lp.memLp f).sub (memLp_lowerOrder hb hc u)).ae_eq
    (.of_forall fun _ => sub_add_eq_sub_sub _ _ _)

/-- *Splitting off the lower-order terms.* With an essentially bounded principal energy density, the
energy form of $`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u` is that of
its principal part plus the pairing of $`\langle b, \nabla u \rangle + c u` with {lean}`v`, as soon
as the drift pairing $`\langle b, \nabla u \rangle v` and the mass pairing $`c u v` are integrable:

$`a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle + \int_\Omega (\langle b, \nabla u \rangle + c u) v`.

Neither {lean}`b` nor {lean}`c` need be bounded. -/
theorem energyFormH1_eq_principal_add_setIntegral_of_integrable
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) {u v : W1p mu Omega 2}
    (hBv : Integrable (fun x => ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x) (mu.restrict Omega))
    (hCv : Integrable (fun x => c x * W1p.value u x * W1p.value v x) (mu.restrict Omega)) :
    energyFormH1 a b c u v = energyFormH1 a 0 0 u v +
      ∫ x in Omega, (⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) * W1p.value v x ∂mu := by
  -- The drift and mass densities are integrable, so the energy form splits into its pieces.
  have hdrift : Integrable (fun x => energyIntegrand 0 (b x) 0 (jetField u x) (jetField v x))
      (mu.restrict Omega) := by
    simpa [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply] using hBv
  have hmass : Integrable (fun x => energyIntegrand 0 0 (c x) (jetField u x) (jetField v x))
      (mu.restrict Omega) := by
    simpa [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply] using hCv
  have hdrift_eq : energyFormIntegral (mu.restrict Omega) (fun _ => 0) b (fun _ => 0)
      (jetField u) (jetField v) =
        ∫ x in Omega, ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x ∂mu := by
    rw [energyFormIntegral_def]
    simp [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply]
  have hmass_eq : energyFormIntegral (mu.restrict Omega) (fun _ => 0) (fun _ => 0) c
      (jetField u) (jetField v) = ∫ x in Omega, c x * W1p.value u x * W1p.value v x ∂mu := by
    rw [energyFormIntegral_def]
    simp [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply]
  -- Both forms are read as `energyFormIntegral`. The split lemma writes the vanishing lower-order
  -- coefficients as `fun _ => 0`, so the goal's `0` is put in that form by `Pi.zero_def`.
  rw [energyFormH1_def, ← energyFormIntegral_def, energyFormIntegral_principal_drift_mass _ _ _ _
    _ _ (integrable_energyIntegrand_jetField ha u _) hdrift hmass, hdrift_eq, hmass_eq,
    energyFormH1_def, ← energyFormIntegral_def, Pi.zero_def, Pi.zero_def, add_assoc,
    ← integral_add hBv hCv]
  simp only [add_mul]

/-- *Splitting off the lower-order terms.* With an essentially bounded principal energy density and
bounded lower-order coefficients, the energy form of
$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u` is that of its principal
part plus the $`L^2` pairing of $`\langle b, \nabla u \rangle + c u` with {lean}`v`:

$`a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle + \int_\Omega (\langle b, \nabla u \rangle + c u) v`.
-/
theorem energyFormH1_eq_principal_add_setIntegral {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v = energyFormH1 a 0 0 u v +
      ∫ x in Omega, (⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) * W1p.value v x ∂mu :=
  -- The drift and mass pairings are products of two `L²` functions.
  energyFormH1_eq_principal_add_setIntegral_of_integrable ha
    ((memLp_inner_gradient hb u).integrable_mul (Lp.memLp _))
    ((hc.fun_mul (Lp.memLp _) : MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega)
      ).integrable_mul (Lp.memLp _))

/-- *Splitting off the drift.* With an essentially bounded principal energy density and a bounded
mass coefficient, the energy form of $`-\partial_i(a^{ij} \partial_j \cdot) + b^i \partial_i + c` is
that of $`-\partial_i(a^{ij} \partial_j \cdot) + c` plus the drift pairing, whenever the drift
pairing is integrable:

$`a_{b,c}(u, v) = a_{0,c}(u, v) + \int_\Omega \langle b, \nabla u \rangle v`.

The drift {lean}`b` itself need not be bounded. -/
theorem energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner_of_integrable
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) {u v : W1p mu Omega 2}
    (hb : Integrable (fun x => ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x) (mu.restrict Omega)) :
    energyFormH1 a b c u v = energyFormH1 a 0 c u v +
      ∫ x in Omega, ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x ∂mu := by
  have hCv : Integrable (fun x => c x * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    (hc.fun_mul (Lp.memLp (W1p.value u)) :
      MemLp (fun x => c x * W1p.value u x) 2 (mu.restrict Omega)).integrable_mul (Lp.memLp _)
  have h0 : Integrable (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x) (jetField u x) (jetField v x))
      (mu.restrict Omega) :=
    ((integrable_energyIntegrand_jetField ha u v).add hCv).congr (.of_forall fun x => by
      simp [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply])
  rw [energyFormH1_def, energyFormH1_def, ← integral_add h0 hb]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul]
  ring

/-- *The drift pairing for a drift in $`L^p`.* Let {lean}`b` be almost everywhere strongly
measurable on $`\Omega` with $`\|b\| \le \beta + |d|` there, for a constant $`\beta` and
$`d \in L^p(\Omega)`. If $`u \in H^1(\Omega)` and $`\varphi \in H^1(\Omega) \cap L^q(\Omega)` with
$`1/p + 1/q = 1/2`, then the drift term $`\langle b, \nabla u \rangle \varphi` of the weak form is
integrable. -/
theorem integrable_inner_gradient_mul_value {d : EuclideanSpace ℝ ι → ℝ} {beta : ℝ}
    {p q : ENNReal} (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hd : MemLp d p (mu.restrict Omega)) (hb_bound : ∀ x ∈ Omega, ‖b x‖ ≤ beta + ‖d x‖)
    (hpq : p⁻¹ + q⁻¹ = 2⁻¹) (u : W1p mu Omega 2) {φ : W1p mu Omega 2}
    (hφ : MemLp (W1p.value φ) q (mu.restrict Omega)) :
    Integrable (fun x ↦ ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value φ x) (mu.restrict Omega) :=
  (integrable_const_add_norm_mul_norm_mul_norm beta hd hpq (Lp.memLp (W1p.gradient u))
    (Lp.memLp _) hφ).mono'
    ((hb.inner (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
    ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦
      norm_inner_mul_le_of_norm_le (hb_bound x hx) _ _)

/-- *Splitting off a bounded drift.* With an essentially bounded principal energy density and
bounded lower-order coefficients, the energy form of
$`-\partial_i(a^{ij} \partial_j \cdot) + b^i \partial_i + c` is that of
$`-\partial_i(a^{ij} \partial_j \cdot) + c` plus the drift pairing:

$`a_{b,c}(u, v) = a_{0,c}(u, v) + \int_\Omega \langle b, \nabla u \rangle v`. -/
theorem energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (u v : W1p mu Omega 2) :
    energyFormH1 a b c u v = energyFormH1 a 0 c u v +
      ∫ x in Omega, ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value v x ∂mu :=
  energyFormH1_eq_energyFormH1_zero_add_setIntegral_inner_of_integrable ha hc
    ((memLp_inner_gradient hb u).integrable_mul (Lp.memLp _))

/-- *Moving the lower-order terms to the right-hand side.* If $`u \in H^1(\Omega)` is a weak
solution of $`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in
$`\Omega`, with an essentially bounded principal energy density, bounded lower-order coefficients
and $`f \in L^2(\Omega)`, then {lean}`u` is a weak solution of the principal equation
$`-\partial_i(a^{ij} \partial_j u) = f - \langle b, \nabla u \rangle - c u`: for every
$`v \in H^1_0(\Omega)`,

$`\int_\Omega \langle \nabla v, a \nabla u \rangle = \int_\Omega (f - \langle b, \nabla u \rangle - c u) v`.

Neither ellipticity nor a boundary condition on the solution is required. The converse is
{forward}`TauCeti.PDE.energyFormH1_eq_setIntegral_of_principal_eq_sub`. -/
theorem energyFormH1_principal_eq_setIntegral_sub {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
        W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hv := Lp.memLp (W1p.value (v : W1p mu Omega 2))
  have hF : Integrable (fun x => f x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) := (Lp.memLp f).integrable_mul hv
  have hL : Integrable (fun x => (⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) *
      W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
    (memLp_lowerOrder hb hc u).integrable_mul hv
  have h := hu v
  rw [energyFormH1_eq_principal_add_setIntegral ha hb hc] at h
  rw [eq_sub_of_add_eq h, ← integral_sub hF hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- *Moving the lower-order terms to the left-hand side.* If $`u \in H^1(\Omega)` is a weak solution
of the principal equation
$`-\partial_i(a^{ij} \partial_j u) = f - \langle b, \nabla u \rangle - c u` in $`\Omega`, with an
essentially bounded principal energy density, bounded lower-order coefficients and
$`f \in L^2(\Omega)`, then {lean}`u` is a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f`: for every
$`v \in H^1_0(\Omega)`, $`B(u, v) = \int_{\Omega} f v`. This is the converse of
{name}`TauCeti.PDE.energyFormH1_principal_eq_setIntegral_sub`. -/
theorem energyFormH1_eq_setIntegral_of_principal_eq_sub {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : EuclideanSpace ℝ ι → ℝ} (hf : MemLp f 2 (mu.restrict Omega)) {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu)
    (v : W1p0 mu Omega 2) :
    energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hv := Lp.memLp (W1p.value (v : W1p mu Omega 2))
  have hF : Integrable (fun x => f x * W1p.value (v : W1p mu Omega 2) x)
      (mu.restrict Omega) := hf.integrable_mul hv
  have hL : Integrable (fun x => (⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) *
      W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
    (memLp_lowerOrder hb hc u).integrable_mul hv
  have hG : Integrable (fun x => (f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) *
      W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
    (hF.sub hL).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  rw [energyFormH1_eq_principal_add_setIntegral ha hb hc, hu v, ← integral_add hG hL]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- *The size of the forcing of the principal equation.* For $`f \in L^2(\Omega)`,
$`u \in H^1(\Omega)` and essentially bounded $`b, c`, the forcing
$`f - \langle b, \nabla u \rangle - c u` of the principal equation satisfies

$`\|f - \langle b, \nabla u \rangle - c u\|_{L^2(\Omega)} \le \|f\|_{L^2(\Omega)} + \|b\|_{L^\infty(\Omega)} \|\nabla u\|_{L^2(\Omega)} + \|c\|_{L^\infty(\Omega)} \|u\|_{L^2(\Omega)}`.
-/
theorem eLpNorm_sub_inner_gradient_sub_mul_value_le {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega)) (f : EuclideanSpace ℝ ι → ℝ)
    (u : W1p mu Omega 2) :
    eLpNorm (fun x => f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) 2
        (mu.restrict Omega) ≤ eLpNorm f 2 (mu.restrict Omega) +
      eLpNorm b ⊤ (mu.restrict Omega) * eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) +
      eLpNorm c ⊤ (mu.restrict Omega) * eLpNorm (W1p.value u) 2 (mu.restrict Omega) := by
  have h2 : eLpNorm (fun x => ⟪b x, W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega) ≤
      ((1 : NNReal) : ENNReal) * eLpNorm b ⊤ (mu.restrict Omega) *
        eLpNorm (W1p.gradient u) 2 (mu.restrict Omega) :=
    eLpNorm_le_eLpNorm_top_mul_eLpNorm 2 (fun v w => ⟪v, w⟫_ℝ) 1 continuous_inner hb
      (.of_forall fun x => by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient u x))
  have h3 : eLpNorm (fun x => c x * W1p.value u x) 2 (mu.restrict Omega) ≤
      eLpNorm c ⊤ (mu.restrict Omega) * eLpNorm (W1p.value u) 2 (mu.restrict Omega) :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hc
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ((eLpNorm_sub_le one_le_two).trans
    (add_le_add le_rfl (h2.trans_eq (by rw [ENNReal.coe_one, one_mul])))) h3)

/-- A weak equation with an essentially bounded principal energy density and bounded
lower-order coefficients admits an $`L^2` forcing $`g` for its principal part alone, with

$`\|g\|_{L^2(\Omega)} \le \|f\|_{L^2(\Omega)} + \|b\|_{L^\infty(\Omega)} \|\nabla u\|_{L^2(\Omega)} + \|c\|_{L^\infty(\Omega)} \|u\|_{L^2(\Omega)}`.

Neither ellipticity nor a boundary condition on the solution is required. The forcing is
$`f - \langle b, \nabla u \rangle - c u`
({name}`TauCeti.PDE.energyFormH1_principal_eq_setIntegral_sub`). -/
theorem exists_forcing_energyFormH1_principal_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ g : Lp ℝ 2 (mu.restrict Omega), (∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ‖g‖ ≤ ‖f‖ + (eLpNorm b ⊤ (mu.restrict Omega)).toReal * ‖W1p.gradient u‖ +
        (eLpNorm c ⊤ (mu.restrict Omega)).toReal * ‖W1p.value u‖ := by
  have hG := memLp_forcing_principal hb hc f u
  refine ⟨hG.toLp _, fun v => ?_, ?_⟩
  · rw [energyFormH1_principal_eq_setIntegral_sub ha hb hc hu v]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [hx]
  have hbfin := hb.eLpNorm_lt_top.ne
  have hcfin := hc.eLpNorm_lt_top.ne
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (by finiteness) (eLpNorm_sub_inner_gradient_sub_mul_value_le
    hb.aestronglyMeasurable hc.aestronglyMeasurable f u)).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The lower-order part $`u \mapsto \langle b, \nabla u \rangle + c u` of a divergence-form
operator with bounded coefficients, as a bounded operator $`H^1(\Omega) \to L^2(\Omega)`. Its values
are characterised by {forward}`TauCeti.PDE.lowerOrderL_apply_ae`. -/
def lowerOrderL (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    W1p mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_lowerOrder hb hc u).toLp _
      map_add' u v := by
        refine Lp.ext ?_
        filter_upwards [(memLp_lowerOrder hb hc (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_lowerOrder hb hc u).toLp _) ((memLp_lowerOrder hb hc v).toLp _),
          (memLp_lowerOrder hb hc u).coeFn_toLp, (memLp_lowerOrder hb hc v).coeFn_toLp,
          W1p.value_add_ae u v, Lp.coeFn_add (W1p.gradient u) (W1p.gradient v)]
          with x h1 h2 h3 h4 h5 h6
        rw [h1, h2, Pi.add_apply, h3, h4, h5, map_add, h6]
        simp only [Pi.add_apply, inner_add_right]
        ring
      map_smul' r u := by
        refine Lp.ext ?_
        filter_upwards [(memLp_lowerOrder hb hc (r • u)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_lowerOrder hb hc u).toLp _),
          (memLp_lowerOrder hb hc u).coeFn_toLp,
          W1p.value_smul_ae r u, Lp.coeFn_smul r (W1p.gradient u)] with x h1 h2 h3 h4 h5
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, map_smul, h5]
        simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right]
        ring }
    (((eLpNorm b ⊤ (mu.restrict Omega)).toReal + (eLpNorm c ⊤ (mu.restrict Omega)).toReal) *
      ‖(jetLpL : W1p mu Omega 2 →L[ℝ] _)‖) fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_assoc]
      refine (Lp.norm_le_mul_norm_of_ae_le_mul ?_).trans
        (mul_le_mul_of_nonneg_left (jetLpL.le_opNorm u) (by positivity))
      -- The coefficients are bounded almost everywhere by their `L^∞` norms.
      filter_upwards [(memLp_lowerOrder hb hc u).coeFn_toLp, jetLpL_apply_ae u,
        ae_le_eLpNormEssSup (f := b), ae_le_eLpNormEssSup (f := c)] with x h1 h2 hbx hcx
      rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at hbx
      rw [← eLpNorm_exponent_top hc.aestronglyMeasurable] at hcx
      rw [h1, h2, jetField_apply, Prod.norm_def, Real.norm_eq_abs]
      calc |⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x|
          ≤ ‖b x‖ * ‖W1p.gradient u x‖ + ‖c x‖ * ‖W1p.value u x‖ := by
            refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
            rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (eLpNorm b ⊤ (mu.restrict Omega)).toReal * ‖W1p.gradient u x‖ +
              (eLpNorm c ⊤ (mu.restrict Omega)).toReal * ‖W1p.value u x‖ := by
            rw [← toReal_eNorm (b x), ← toReal_eNorm (c x)]
            gcongr
            exacts [hb.eLpNorm_ne_top, hc.eLpNorm_ne_top]
        _ ≤ ((eLpNorm b ⊤ (mu.restrict Omega)).toReal +
              (eLpNorm c ⊤ (mu.restrict Omega)).toReal) *
                max ‖W1p.value u x‖ ‖W1p.gradient u x‖ := by
            rw [add_mul]
            gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _

/-- The operator norm of the lower-order operator is at most
$`(\|b\|_{\infty} + \|c\|_{\infty}) \|J\|`, where $`J` = {name}`TauCeti.PDE.jetLpL` sends an $`H^1`
function to its value-gradient jet in $`L^2`: this is the bound {name}`TauCeti.PDE.lowerOrderL` is
built with. -/
theorem norm_lowerOrderL_le_eLpNorm (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) :
    ‖lowerOrderL hb hc‖ ≤
      ((eLpNorm b ⊤ (mu.restrict Omega)).toReal + (eLpNorm c ⊤ (mu.restrict Omega)).toReal) *
        ‖(jetLpL : W1p mu Omega 2 →L[ℝ] Lp (ℝ × EuclideanSpace ℝ ι) 2 (mu.restrict Omega))‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The lower-order operator is almost everywhere $`\langle b, \nabla u \rangle + c u`. -/
theorem lowerOrderL_apply_ae (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u : W1p mu Omega 2) :
    lowerOrderL hb hc u =ᵐ[mu.restrict Omega]
      fun x => ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x :=
  (memLp_lowerOrder hb hc u).coeFn_toLp

/-- The operator norm of the lower-order operator is at most $`|\beta| + |\gamma|` when
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`: pointwise,
$`|\langle b, \nabla v \rangle + c v|` is at most $`|\beta| + |\gamma|` times the Euclidean norm of
the value-gradient jet of $`v`. -/
theorem norm_lowerOrderL_le (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) {beta gamma : ℝ}
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    ‖lowerOrderL hb hc‖ ≤ |beta| + |gamma| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (v : Sobolev1JetLp mu Omega 2)) ?_
  filter_upwards [lowerOrderL_apply_ae hb hc v, W1p.coe_ae_eq_toLp_value_gradient v, hb_bound,
    hc_bound] with x h1 h2 hbx hcx
  rw [h1, h2]
  set J := WithLp.toLp 2 (W1p.value v x, W1p.gradient v x)
  have hfst : ‖W1p.value v x‖ ≤ ‖J‖ := WithLp.norm_fst_le (x := J)
  have hsnd : ‖W1p.gradient v x‖ ≤ ‖J‖ := WithLp.norm_snd_le (x := J)
  calc ‖⟪b x, W1p.gradient v x⟫_ℝ + c x * W1p.value v x‖
      ≤ ‖b x‖ * ‖W1p.gradient v x‖ + ‖c x‖ * ‖W1p.value v x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_mul_le _ _))
    _ ≤ |beta| * ‖J‖ + |gamma| * ‖J‖ := by
        gcongr
        exacts [hbx.trans (le_abs_self _), hcx.trans (le_abs_self _)]
    _ = (|beta| + |gamma|) * ‖J‖ := by ring

/-- Paired with the value of a function in $`H^1_0(\Omega)`, the lower-order operator gives the
lower-order terms of the energy form. -/
theorem inner_lowerOrderL_valueL (hb : MemLp b ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (u : W1p mu Omega 2)
    (v : W1p0 mu Omega 2) :
    ⟪lowerOrderL hb hc u, W1p0.valueL v⟫_ℝ =
      ∫ x in Omega, (⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) *
        W1p.value (v : W1p mu Omega 2) x ∂mu := by
  rw [MeasureTheory.L2.inner_def, W1p0.valueL_apply]
  refine integral_congr_ae ?_
  filter_upwards [lowerOrderL_apply_ae hb hc u] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- *The lower-order terms as an $`L^2` pairing.* With an essentially bounded principal energy
density and bounded lower-order coefficients, the energy form is that of its principal part plus
the $`L^2` pairing of the lower-order operator {name}`TauCeti.PDE.lowerOrderL` with the value of a
function in $`H^1_0(\Omega)`:

$`a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle + \langle \langle b, \nabla u \rangle + c u, v \rangle_{L^2}`.
-/
theorem energyFormH1_eq_principal_add_inner_lowerOrderL
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (u : W1p mu Omega 2) (v : W1p0 mu Omega 2) :
    energyFormH1 a b c u (v : W1p mu Omega 2) =
      energyFormH1 a 0 0 u (v : W1p mu Omega 2) + ⟪lowerOrderL hb hc u, W1p0.valueL v⟫_ℝ := by
  rw [energyFormH1_eq_principal_add_setIntegral ha hb hc, inner_lowerOrderL_valueL hb hc]

end Domain

end PDE

end TauCeti
