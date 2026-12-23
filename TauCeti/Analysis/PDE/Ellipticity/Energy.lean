/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyLowerBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy-integrand estimates from uniform ellipticity

{module}`TauCeti.Analysis.PDE.EnergyForm.Basic` and {module}`TauCeti.Analysis.PDE.EnergyLowerBounds`
prove the pointwise estimates for divergence-form energy integrands from raw coefficient bounds.
This file packages the same estimates for callers that hold the principal coefficient hypothesis
$`\operatorname{UniformlyEllipticOn}(\Omega, a, \lambda, \Lambda)`.

The statements are still pointwise finite-dimensional estimates on jets
{forward_lean}`ℝ × EuclideanSpace ℝ n`, not integrated Sobolev-space theorems, and they are not the
hypothesis of Lax--Milgram: that needs coercivity of the _integrated_ form on a complete
inner-product (H¹-type) space. They are the pointwise boundedness and diagonal lower bounds that the
integrated inequality of {module -checked}`TauCeti.Analysis.PDE.EnergyForm.Integrated.Basic`
consumes after integrating over the domain.

This file deliberately leaves symmetry to {module -checked}`TauCeti.Analysis.PDE.SymmetricEnergy`.
For a zero-drift uniformly elliptic operator with symmetric principal coefficient, use
{forward (full := TauCeti.PDE.UniformlyEllipticOn.min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self)}`UniformlyEllipticOn.min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self`
for the diagonal lower bound and the symmetry lemmas
{forward}`TauCeti.PDE.energyIntegrand_zero_drift_flip_eq_of_isSymm` and
{forward}`TauCeti.PDE.energyIntegrand_coefficientSymmetricPart_zero_drift_flip_eq`; for
nonsymmetric coefficients, the symmetric-part API in
{module}`TauCeti.Analysis.PDE.Ellipticity.Basic` preserves the ellipticity constants before applying
the same symmetry lemmas.

## Main declarations

* {forward}`TauCeti.PDE.UniformlyEllipticOn.norm_energyIntegrand_apply_le`: pointwise boundedness
  of the full energy integrand from a uniform ellipticity hypothesis and bounds on the
  lower-order coefficients at that point.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.opNorm_energyIntegrand_le`: operator-norm boundedness
  of the full energy integrand, with explicit constant $`\Lambda + \beta + \gamma`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyIntegrand_self`: the pointwise
  Gårding lower bound obtained from the lower ellipticity projection of
  {name (full := TauCeti.PDE.UniformlyEllipticOn)}`UniformlyEllipticOn`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyIntegrand_self_of_mass_lower_bound`:
  the pointwise Gårding lower bound with a mass floor.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self`:
  the explicit diagonal estimate for a signed mass floor.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.min_lam_mass_mul_norm_sq_le_energyIntegrand_zero_drift_self`:
  the zero-drift diagonal estimate from uniform ellipticity and arbitrary mass.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.mul_norm_snd_sq_le_energyIntegrand_zero_drift_self`:
  the zero-drift lower bound for the squared gradient component.
-/

public section

namespace TauCeti

namespace PDE

open Matrix
open scoped InnerProductSpace

variable {X n : Type*} [Fintype n] [DecidableEq n]

namespace UniformlyEllipticOn

variable {Ω : Set X} {a : X → Matrix n n ℝ}
variable {lam Lam beta gamma mu : ℝ}

/-- Pointwise boundedness of the energy integrand from uniform ellipticity of the principal
coefficient and pointwise bounds on the drift and mass coefficients. -/
lemma norm_energyIntegrand_apply_le (h : UniformlyEllipticOn Ω a lam Lam)
    {x : X} (hx : x ∈ Ω) {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ} (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma)
    (U V : ℝ × EuclideanSpace ℝ n) :
    ‖energyIntegrand (a x) b₀ c₀ U V‖ ≤ (Lam + beta + gamma) * ‖U‖ * ‖V‖ :=
  norm_energyIntegrand_apply_le_of_bounds h.upper_nonneg (h.upper_bound hx) hb hc U V

grind_pattern norm_energyIntegrand_apply_le =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, ‖c₀‖ ≤ gamma,
  energyIntegrand (a x) b₀ c₀ U V

/-- Operator-norm boundedness of the energy integrand from uniform ellipticity of the
principal coefficient and pointwise bounds on the drift and mass coefficients. -/
lemma opNorm_energyIntegrand_le (h : UniformlyEllipticOn Ω a lam Lam)
    {x : X} (hx : x ∈ Ω) {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ} (hb : ‖b₀‖ ≤ beta) (hc : ‖c₀‖ ≤ gamma) :
    ‖energyIntegrand (a x) b₀ c₀‖ ≤ Lam + beta + gamma :=
  opNorm_energyIntegrand_le_of_bounds h.upper_nonneg (h.upper_bound hx) hb hc

grind_pattern opNorm_energyIntegrand_le =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, ‖c₀‖ ≤ gamma,
  ‖energyIntegrand (a x) b₀ c₀‖

/-- Pointwise Gårding inequality for a uniformly elliptic principal coefficient.

With nonnegative mass coefficient and drift bound $`\beta`, the diagonal energy density is bounded
below by $`(\lambda/2)\|\nabla u\|^2 - (\beta^2/2\lambda)|u|^2`. -/
lemma garding_energyIntegrand_self (h : UniformlyEllipticOn Ω a lam Lam)
    {x : X} (hx : x ∈ Ω) {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ} (hb : ‖b₀‖ ≤ beta) (hc : 0 ≤ c₀)
    (U : ℝ × EuclideanSpace ℝ n) :
    lam / 2 * ‖U.2‖ ^ 2 - beta ^ 2 / (2 * lam) * U.1 ^ 2
      ≤ energyIntegrand (a x) b₀ c₀ U U :=
  garding_energyIntegrand_self_of_bounds h.pos (h.lower_bound hx) hb hc U

grind_pattern garding_energyIntegrand_self =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, 0 ≤ c₀,
  energyIntegrand (a x) b₀ c₀ U U

/-- Pointwise Gårding lower bound with a mass floor for a uniformly elliptic principal
coefficient.

For any $`\varepsilon > 0`, the gradient coefficient is $`\lambda - \varepsilon` and the value
coefficient is $`\mu - \beta^2/(4\varepsilon)`. The estimate also holds when either coefficient is
nonpositive. -/
lemma garding_energyIntegrand_self_of_mass_lower_bound_with_parameter
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    {b₀ : EuclideanSpace ℝ n} {c₀ eps : ℝ}
    (hb : ‖b₀‖ ≤ beta) (hc : mu ≤ c₀) (heps : 0 < eps) (U : ℝ × EuclideanSpace ℝ n) :
    (lam - eps) * ‖U.2‖ ^ 2 + (mu - beta ^ 2 / (4 * eps)) * U.1 ^ 2
      ≤ energyIntegrand (a x) b₀ c₀ U U :=
  garding_energyIntegrand_self_of_mass_lower_bound_of_bounds_with_parameter heps
    (h.lower_bound hx) hb hc U

grind_pattern garding_energyIntegrand_self_of_mass_lower_bound_with_parameter =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, mu ≤ c₀, 0 < eps,
  energyIntegrand (a x) b₀ c₀ U U

/-- Pointwise Gårding lower bound with a mass floor for a uniformly elliptic principal
coefficient.

With drift bound $`\beta` and mass lower bound $`\mu`, the diagonal energy density is bounded below
by $`(\lambda / 2)\|\nabla u\|^2 + (\mu - \beta^2 / (2\lambda))u^2`. -/
lemma garding_energyIntegrand_self_of_mass_lower_bound (h : UniformlyEllipticOn Ω a lam Lam)
    {x : X} (hx : x ∈ Ω) {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (hb : ‖b₀‖ ≤ beta) (hc : mu ≤ c₀) (U : ℝ × EuclideanSpace ℝ n) :
    lam / 2 * ‖U.2‖ ^ 2 + (mu - beta ^ 2 / (2 * lam)) * U.1 ^ 2
      ≤ energyIntegrand (a x) b₀ c₀ U U :=
  garding_energyIntegrand_self_of_mass_lower_bound_of_bounds h.pos (h.lower_bound hx) hb hc U

grind_pattern garding_energyIntegrand_self_of_mass_lower_bound =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, mu ≤ c₀,
  energyIntegrand (a x) b₀ c₀ U U

/-- The lower-bound estimate implies the explicit diagonal estimate with constant
$`\min(\lambda / 2, \mu - \beta^2 / (2\lambda))`, allowing the second coefficient to have either
sign. -/
lemma min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) {b₀ : EuclideanSpace ℝ n} {c₀ : ℝ}
    (hb : ‖b₀‖ ≤ beta) (hc : mu ≤ c₀)
    (U : ℝ × EuclideanSpace ℝ n) :
    min (lam / 2) (mu - beta ^ 2 / (2 * lam)) * ‖U‖ ^ 2
      ≤ energyIntegrand (a x) b₀ c₀ U U :=
  PDE.min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self h.pos (h.lower_bound hx)
    hb hc U

grind_pattern min_diagonal_lower_bound_mul_norm_sq_le_energyIntegrand_self =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, ‖b₀‖ ≤ beta, mu ≤ c₀,
  energyIntegrand (a x) b₀ c₀ U U

/-- Zero-drift diagonal lower bound for a uniformly elliptic principal coefficient and an
arbitrary mass coefficient. -/
lemma min_lam_mass_mul_norm_sq_le_energyIntegrand_zero_drift_self
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) {c₀ : ℝ}
    (U : ℝ × EuclideanSpace ℝ n) :
    min lam c₀ * ‖U‖ ^ 2 ≤ energyIntegrand (a x) 0 c₀ U U :=
  PDE.min_lam_mass_mul_norm_sq_le_energyIntegrand_zero_drift_self h.pos.le
    (h.lower_bound hx) U

grind_pattern min_lam_mass_mul_norm_sq_le_energyIntegrand_zero_drift_self =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, energyIntegrand (a x) 0 c₀ U U

/-- A zero-drift energy density for a uniformly elliptic principal coefficient dominates the
squared gradient component when the mass coefficient is nonnegative. -/
lemma mul_norm_snd_sq_le_energyIntegrand_zero_drift_self
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) {c₀ : ℝ} (hc : 0 ≤ c₀)
    (U : ℝ × EuclideanSpace ℝ n) :
    lam * ‖U.2‖ ^ 2 ≤ energyIntegrand (a x) 0 c₀ U U :=
  PDE.mul_norm_snd_sq_le_energyIntegrand_zero_drift_self (h.lower_bound hx) hc U

grind_pattern mul_norm_snd_sq_le_energyIntegrand_zero_drift_self =>
  UniformlyEllipticOn Ω a lam Lam, x ∈ Ω, 0 ≤ c₀, energyIntegrand (a x) 0 c₀ U U

end UniformlyEllipticOn

end PDE

end TauCeti
