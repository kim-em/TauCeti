/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.Analysis.HeisenbergModel.ThetaFunctional
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta values at real points and the entire theta function

Let $`\mathcal{S}(V)` be the space of data $`\operatorname{spaceOfData}(W, s)` of signs $`s` on
$`n`, with Heisenberg operators $`\varrho` and real vectors
$`\operatorname{realVec}(y) = (\kappa(y), 0)`, $`y \in \mathbb{C}^{\Phi \times n}`. A vector $`f` is
read through its values $`\theta(\varrho(x) f)` under a bounded linear form $`\theta`, typically a
theta functional of the rational vectors $`\Lambda_V` of a hermitian space $`V` with an adelic
frame.

* A vector whose theta values vanish at every real point vanishes: the zero set of
  $`x \mapsto \theta(\varrho(x) f)` is closed, invariant under $`\Lambda_V` by quasi-periodicity,
  and contains the real points, so it contains the dense set $`\Lambda_V + (\text{real points})`;
  and a theta functional determines the vector.
* For signs all $`+1` and $`pr_{\infty} f = f`, the function
  $`\Theta(y) = \theta(\varrho(\operatorname{realVec}(y)) f) \cdot \exp(|y|^2 / 2)` is
  $`\int \exp\left(\sum_p y_p \operatorname{conj}(w_p)\right) e(w) \theta(\varrho(\operatorname{realVec}(w)) f) \, d\mu_{\infty}(w)`,
  for the Gaussian $`e` and the measure $`\mu_{\infty}` of the Fock model: write $`f = e \otimes f`,
  move $`\varrho(\operatorname{realVec}(y))` onto the Gaussian, and expand the translated Gaussian.
  The integrand is entire in $`y`, so $`\Theta` is entire. This holds for every bounded form
  $`\theta`.
* The map $`f \mapsto \Theta_f` is linear. For a theta functional $`\theta` of $`\Lambda_V` it is
  injective by the first point, since the exponential factor does not vanish; the vacuum is nonzero,
  so $`\Theta_{\mathrm{vac}} \ne 0`.
* For every $`f` and every polynomial $`P` in the Fock coordinates $`\zeta`, the theta value of the
  real insertion of the polynomial vector $`v_P(y) = P(\zeta(y)) e(y)` is
  $`\theta(v_P \otimes f) = \int P(\zeta(y)) \Theta(y) \exp(-|y|^2) \, d\mu_{\infty}(y)`: insert
  $`\theta` into the integral of $`v_P \otimes f` and split $`e(y) = \exp(|y|^2 / 2) \exp(-|y|^2)`.

## Main definitions

* {forward}`TauCeti.WeilData.entireTheta`:
  $`\Theta(y) = \theta(\varrho(\operatorname{realVec}(y)) f) \cdot \exp(|y|^2 / 2)`.
* {forward}`TauCeti.WeilData.entireThetaHom`: the linear map $`f \mapsto \Theta_f`.

## Main results

* {forward}`TauCeti.WeilData.eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero`: if
  $`\theta(\varrho(\operatorname{realVec}(y)) f) = 0` for every $`y`, for a theta functional
  $`\theta` of $`\Lambda_V`, then $`f = 0`.
* {forward}`TauCeti.WeilData.entireTheta_zero`: $`\Theta(0) = \theta(f)`.
* {forward}`TauCeti.WeilData.entireTheta_eq_integral`: the integral formula for $`\Theta`.
* {forward}`TauCeti.WeilData.differentiable_entireTheta`: $`\Theta` is entire.
* {forward}`TauCeti.WeilData.entireThetaHom_injective`: $`f \mapsto \Theta_f` is injective for a
  theta functional.
* {forward}`TauCeti.WeilData.entireTheta_dataVacuum_ne_zero`: $`\Theta_{\mathrm{vac}} \ne 0` for a
  theta functional.
* {forward}`TauCeti.WeilData.map_realIntegrated_polyVector_eq_integral_entireTheta`: the theta value
  of the real insertion of a polynomial vector,
  $`\theta(v_P \otimes f) = \int P(\zeta(y)) \Theta(y) \exp(-|y|^2) \, d\mu_{\infty}(y)`.

## Attribution

The statements adapt the source's vanishing lemma for real theta values, the source's entire theta
function, the source's integral formula for the entire theta function, the source's holomorphy lemma
for the entire theta function and the source's formula for theta values of integrated polynomial
vectors in [grh/src/Lib/Weil/MixedModel/RealTheta.lean][RealTheta] of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the vectors are read through a fixed theta functional; here
the theta functional, or any bounded form, is a parameter, and the formula for polynomial vectors is
stated for every sign vector, with $`\zeta` in place of the conjugate coordinates. The proofs were
written independently. {forward}`TauCeti.WeilData.entireTheta_zero` and
{forward}`TauCeti.WeilData.apply_eq_prod_of_entireTheta_smul` are adapted from the source's value of
the entire theta function at $`0` and the source's product lemma for the entire theta function in
[grh/src/New/Derivatives/Vacuum/TightFrames.lean][TightFrames] at the same revision.

The statements {forward}`TauCeti.WeilData.entireThetaHom`,
{forward}`TauCeti.WeilData.entireThetaHom_injective` and
{forward}`TauCeti.WeilData.entireTheta_dataVacuum_ne_zero` adapt the source's linear map
$`f \mapsto \Theta_f`, the source's injectivity lemma for that map and the source's nonvanishing
lemma for the entire theta function of the vacuum in
[grh/src/Lib/Weil/Construction/ThetaDictionary.lean][ThetaDictionary] of grh-lean
(https://github.com/lsernau/grh-lean, revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC), with the theta functional as a parameter. There the vacuum is shown
nonzero through its norm; here through its value $`1` at $`0`.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211.

[RealTheta]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/MixedModel/RealTheta.lean
[TightFrames]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/TightFrames.lean
[ThetaDictionary]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/ThetaDictionary.lean
-/

public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory Matrix Complex
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Vanishing at the real points -/

/-- *A vector with vanishing real theta values vanishes*: for a theta functional {lean}`θ` of the
rational vectors $`\Lambda_V`, if $`\theta(\varrho(\operatorname{realVec}(y)) f) = 0` for every
$`y \in \mathbb{C}^{\Phi \times n}`, then $`f = 0`. -/
theorem eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero {s : n → ℤˣ}
    (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {f : W.spaceOfData s}
    (hf : ∀ y, θ (W.dataHeisenbergRep s (W.realVec y) f) = 0) : f = 0 := by
  rw [dataHeisenbergRep_eq] at hf
  refine hθ.injective_apply_heisenbergRep (funext fun x ↦ ?_)
  beta_reduce
  rw [map_zero, map_zero]
  obtain ⟨a, b⟩ := x
  -- The theta value vanishes at `(a, x_f⁻¹ γ) = realVec(κ⁻¹(a - x_∞⁻¹ γ)) + x⁻¹ γ`.
  refine V.denseRange_snd_rationalVectors.induction_on b
    (isClosed_eq (by fun_prop) continuous_const) fun γ ↦ ?_
  have hx : ((a, (V.rationalVectors γ).2) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) =
      W.realVec (W.realCoord.symm (a - (V.rationalVectors γ).1)) + V.rationalVectors γ :=
    Prod.ext (by simp [realVec_apply]) (by simp [realVec_apply])
  rw [hx, hθ.isLatticeInvariant.apply_heisenbergRep_add]
  exact mul_eq_zero_of_right _ (hf _)

/-! ### The entire theta function -/

variable {s : n → ℤˣ}

/-- The *entire theta function*
$`\Theta(y) = \theta(\varrho(\operatorname{realVec}(y)) f) \cdot \exp(|y|^2 / 2)` of a vector
{lean}`f` of the space of data, read through a bounded form {lean}`θ`. It is entire for signs all
$`+1` and $`pr_{\infty} f = f` ({forward}`TauCeti.WeilData.differentiable_entireTheta`). -/
def entireTheta (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) : ℂ :=
  θ (W.dataHeisenbergRep s (W.realVec y) f) * cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2)

theorem entireTheta_apply (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s)
    (y : InfinitePlace E × n → ℂ) :
    W.entireTheta θ f y =
      θ (W.dataHeisenbergRep s (W.realVec y) f) * cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) :=
  (rfl)

/-- *The theta function at $`0`* is the value of {lean}`θ`: $`\Theta_f(0) = \theta(f)`. -/
@[simp]
theorem entireTheta_zero (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s) :
    W.entireTheta θ f 0 = θ f := by
  simp [entireTheta_apply, realVec_zero, HeisenbergDatum.Representation.zero_apply]

/-- If $`\Theta_f(c z) = \prod_i G_i(\mu_i \cdot_{v} z)` for all $`z`, then
$`\theta(f) = \prod_i G_i(0)`. -/
theorem apply_eq_prod_of_entireTheta_smul (θ : W.spaceOfData s →L[ℂ] ℂ)
    {f : W.spaceOfData s} {ι : Type*} [Fintype ι] {G : ι → ℂ → ℂ} {c : ℂ}
    {μ : ι → InfinitePlace E × n → ℂ}
    (h : ∀ z, W.entireTheta θ f (c • z) = ∏ i, G i (μ i ⬝ᵥ z)) :
    θ f = ∏ i, G i 0 := by
  simpa using h 0

omit [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n] in
/-- For signs all $`+1`, the holomorphic coordinates are the complex conjugates. -/
private theorem holomorphicCoord_one (x : InfinitePlace E × n → ℂ) (p : InfinitePlace E × n) :
    Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) x p = conj (x p) :=
  Fock.holomorphicCoord_apply_of_eq_one rfl

/-- *The integral formula for the entire theta function*: for signs all $`+1` and
$`pr_{\infty} f = f`,
$`\Theta(y) = \int \exp\left(\sum_p y_p \operatorname{conj}(w_p)\right) e(w) \theta(\varrho(\operatorname{realVec}(w)) f) \, d\mu_{\infty}(w)`.
-/
theorem entireTheta_eq_integral (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) (y : InfinitePlace E × n → ℂ) :
    W.entireTheta θ f y = ∫ w, cexp (∑ p, y p * conj (w p)) *
      Fock.gaussian (InfinitePlace E × n) w * θ (W.dataHeisenbergRep 1 (W.realVec w) f)
        ∂Fock.measure (InfinitePlace E × n) := by
  classical
  have h : θ (W.dataHeisenbergRep 1 (W.realVec y) f) =
      θ (W.dataHeisenbergRep 1 (W.realVec y) (W.projReal 1 f)) := by
    rw [hf]
  rw [entireTheta_apply, h, projReal_apply, ← realIntegrated_heisenbergRep,
    map_realIntegrated_eq_integral_realVec, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [ReproducingModel.heisenbergRep_apply, ReproducingModel.vacuum_apply, smul_eq_mul,
    Fock.heisenbergDatum_mul_gaussian, holomorphicCoord_one, conj_conj]
  linear_combination (cexp (∑ p, y p * conj (w p)) * Fock.gaussian (InfinitePlace E × n) w *
    θ (W.dataHeisenbergRep 1 (W.realVec w) f)) * Fock.cexp_mul_gaussian y

/-- The integrand of {name}`TauCeti.WeilData.entireTheta_eq_integral`, for {lean}`y` within distance
$`1` of {lean}`y₀`, is bounded by
$`\|\theta\| \|f\| \exp(|\Phi \times n| (\|y_0\| + 1) \|w\|) |e(w)|`. -/
private theorem norm_entireTheta_integrand_le (θ : W.spaceOfData s →L[ℂ] ℂ)
    (f : W.spaceOfData s) {y₀ y : InfinitePlace E × n → ℂ} (hy : y ∈ Metric.ball y₀ 1)
    (w : InfinitePlace E × n → ℂ) :
    ‖cexp (∑ p, y p * conj (w p)) * Fock.gaussian (InfinitePlace E × n) w *
        θ (W.dataHeisenbergRep s (W.realVec w) f)‖ ≤
      ‖θ‖ * ‖f‖ * (Real.exp (Fintype.card (InfinitePlace E × n) * (‖y₀‖ + 1) * ‖w‖) *
        ‖Fock.gaussian (InfinitePlace E × n) w‖) := by
  have hy' : ‖y‖ ≤ ‖y₀‖ + 1 := (norm_lt_of_mem_ball hy).le
  have hsum := Fock.norm_phase_le (ε := Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) y w
  simp only [holomorphicCoord_one, conj_conj] at hsum
  have hθf : ‖θ (W.dataHeisenbergRep s (W.realVec w) f)‖ ≤ ‖θ‖ * ‖f‖ :=
    (θ.le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])
  rw [norm_mul, norm_mul, Complex.norm_exp, mul_comm]
  gcongr
  refine (re_le_norm _).trans (hsum.trans ?_)
  gcongr

/-- *The entire theta function is entire*: for signs all $`+1` and $`pr_{\infty} f = f`, the
function $`\Theta(y) = \theta(\varrho(\operatorname{realVec}(y)) f) \cdot \exp(|y|^2 / 2)` is
holomorphic on $`\mathbb{C}^{\Phi \times n}`.
-/
theorem differentiable_entireTheta (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    {f : W.spaceOfData 1} (hf : W.projReal 1 f = f) :
    Differentiable ℂ (W.entireTheta θ f) := by
  have h := analyticOnNhd_integral_of_dominated (μ := Fock.measure (InfinitePlace E × n))
    isOpen_univ (F := fun y w ↦ cexp (∑ p, y p * conj (w p)) *
      Fock.gaussian (InfinitePlace E × n) w * θ (W.dataHeisenbergRep 1 (W.realVec w) f))
    (fun y _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun y₀ _ ↦ ⟨_, Metric.ball_mem_nhds y₀ one_pos, _,
      (Fock.integrable_exp_mul_norm_gaussian _).const_mul (‖θ‖ * ‖f‖),
      .of_forall fun w y hy ↦ W.norm_entireTheta_integrand_le θ f hy w⟩)
    (.of_forall fun w ↦ (by fun_prop : Differentiable ℂ _).differentiableOn)
  rw [funext (W.entireTheta_eq_integral θ hf)]
  exact fun y ↦ (h y (Set.mem_univ y)).differentiableAt

/-! ### Injectivity of the entire theta map -/

/-- The *entire theta map* $`f \mapsto \Theta_f` on the space of data, for a bounded form {lean}`θ`,
as a linear map to functions on $`\mathbb{C}^{\Phi \times n}`. -/
def entireThetaHom (θ : W.spaceOfData s →L[ℂ] ℂ) :
    W.spaceOfData s →ₗ[ℂ] (InfinitePlace E × n → ℂ) → ℂ where
  toFun := W.entireTheta θ
  map_add' f g := funext fun y ↦ by
    simp only [entireTheta_apply, map_add, add_mul, Pi.add_apply]
  map_smul' c f := funext fun y ↦ by
    simp only [entireTheta_apply, map_smul, smul_eq_mul, mul_assoc, Pi.smul_apply,
      RingHom.id_apply]

/-- The entire theta map sends {lean}`f` to its entire theta function $`\Theta_f`. -/
@[simp]
theorem entireThetaHom_apply (θ : W.spaceOfData s →L[ℂ] ℂ) (f : W.spaceOfData s) :
    W.entireThetaHom θ f = W.entireTheta θ f :=
  (rfl)

/-- *The entire theta map is injective*: for a theta functional {lean}`θ` of the rational vectors
$`\Lambda_V` of a hermitian space {lean}`V` with an adelic frame, a vector $`f` of the space of data
is determined by its entire theta function $`\Theta_f`. -/
theorem entireThetaHom_injective (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    Function.Injective (W.entireThetaHom θ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦
    W.eq_zero_of_apply_dataHeisenbergRep_realVec_eq_zero V hθ fun y ↦ ?_
  have hy := congrFun hf y
  rw [entireThetaHom_apply, entireTheta_apply, Pi.zero_apply] at hy
  exact (mul_eq_zero.1 hy).resolve_right (Complex.exp_ne_zero _)

/-- *The entire theta function of the vacuum is nonzero*: for a theta functional {lean}`θ` of the
rational vectors $`\Lambda_V` of a hermitian space {lean}`V` with an adelic frame,
$`\Theta_{\mathrm{vac}} \ne 0`. -/
theorem entireTheta_dataVacuum_ne_zero (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
    [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    W.entireTheta θ (W.dataVacuum s) ≠ 0 := fun h ↦
  W.dataVacuum_ne_zero s <| W.entireThetaHom_injective V hθ <| by
    rw [map_zero, entireThetaHom_apply, h]

/-! ### Theta values of polynomial vectors -/

/-- *Theta values of polynomial vectors through the entire theta function*: for a polynomial
{lean}`P` in the Fock coordinates $`\zeta` of the real places, the theta value of the real insertion
$`v_P \otimes f` of the polynomial vector $`v_P(y) = P(\zeta(y)) e(y)` is
$`\theta(v_P \otimes f) = \int P(\zeta(y)) \Theta(y) \exp(-|y|^2) \, d\mu_{\infty}(y)`. For signs
all $`+1`, $`\zeta(y) = \operatorname{conj}(y)`
({name}`TauCeti.Fock.holomorphicCoord_apply_of_eq_one`). -/
theorem map_realIntegrated_polyVector_eq_integral_entireTheta [DecidableEq (InfinitePlace E)]
    (θ : W.spaceOfData s →L[ℂ] ℂ) (P : MvPolynomial (InfinitePlace E × n) ℂ)
    (f : W.spaceOfData s) :
    θ (W.realIntegrated s (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) P) f) =
      ∫ y, MvPolynomial.eval (Fock.holomorphicCoord (Fock.blockSign (InfinitePlace E) s) y) P *
        W.entireTheta θ f y * cexp (-∑ p, (‖y p‖ : ℂ) ^ 2)
          ∂Fock.measure (InfinitePlace E × n) := by
  rw [map_realIntegrated_eq_integral_realVec]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- `e(y) = exp(|y|² / 2) exp(-|y|²)`.
  have h : Fock.gaussian (InfinitePlace E × n) y =
      cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) * cexp (-∑ p, (‖y p‖ : ℂ) ^ 2) := by
    rw [Fock.gaussian_apply, ← Complex.exp_add]
    congr 1
    ring
  simp only [Fock.polyVector_apply, entireTheta_apply, smul_eq_mul, h]
  ring

end TauCeti.WeilData
