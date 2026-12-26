/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.NormalizedChar
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DiscSlash
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant character of an analytic weight

Let $`O` be a discrete valuation ring with uniformizer $`\varpi` (the integers $`\mathcal{O}_v` of a
local field), $`I` an ideal of $`O` inside its Jacobson radical, and $`R` a complete ultrametric
normed commutative ring with $`\|1\| = 1`. An analytic weight at $`v` is a pair $`(n, \nu_0)` of
characters of $`O^x`: the character $`n`, with its analytic expansion
({name}`TauCeti.MvPowerSeries.AnalyticWeight`), and a determinant character $`\nu_0`, a monoid
homomorphism from $`O^x` to $`R`. The latter enters the action of $`\gamma \in \Sigma_0(I)` through
the normalized determinant character $`\nu(\varpi^e u) = \nu_0(u)`
({name}`IsDiscreteValuationRing.normalizedChar`), so the full factor is

$`j(\gamma) = n(d) \cdot N(\sigma(c/d) z) \cdot \nu(\det \gamma)`,

the automorphy factor of $`n` twisted by $`\gamma \mapsto \nu(\det \gamma)`
({forward}`TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor`, built from
{name}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist`). Its slash operators form a right
action of $`\Sigma_0(I)` on the unit Tate algebra $`R\langle z_1, \ldots, z_k\rangle`. This file
computes the operators that see the determinant character on their own, first for an arbitrary
character $`\psi` of the multiplicative monoid of $`O` in place of $`\nu`:

* the chart {forward_lean}`!![π, x; 0, 1]` acts by $`\psi(\pi)` times the affine substitution
  $`z = x + \pi w`; in particular, for $`\psi = \nu`, $`\operatorname{diag}(u, 1)` with $`u` a unit
  multiplies the constant function by $`\nu_0(u)`, although $`c z + d = 1`;
* a scalar $`u I` acts by the constant $`n(u) \psi(u)^2`, that is $`n(u) \nu_0(u)^2` for
  $`\psi = \nu`; for the algebraic weights $`n(u) = \prod_i \sigma_i(u)^{m_i}` and
  $`\nu_0(u) = \prod_i \sigma_i(u)^{s_i}` this is $`\prod_i \sigma_i(u)^{m_i + 2 s_i}`.

It also compares the normalized convention with an arbitrary character $`\chi` of the multiplicative
monoid of $`O` in place of $`\nu`, such as the algebraic determinant
$`x \mapsto \prod_i \sigma_i(x)^{s_i}`: on an element whose determinant has valuation $`e`, the
slash operator twisted by $`\chi(\det \gamma)` is $`\chi(\varpi)^e` times the one twisted by the
normalized character of the restriction of $`\chi` to $`O^x`
({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`). The
untwisted action is the one with $`\nu_0 = 1`, on elements of nonzero determinant
({forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_normalizedChar_one_slash_apply`).

## Main definitions

* {forward}`TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor`: the automorphy factor of
  an analytic weight twisted by a character of the determinant.

## Main results

* {forward}`TauCeti.MvPowerSeries.RestrictedAutomorphyFactor.twist_slash_apply_eq_pow_smul`:
  comparison of the twist by $`\chi(\det \gamma)` with the normalized twist.
* {forward}`TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor_slash_sigma0Chart_apply`:
  the slash of a chart.
* {forward}`TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor_slash_apply_of_eq_scalar`:
  a scalar $`u I` acts by $`n(u) \psi(u)^2`.
* {forward (full := TauCeti.MvPowerSeries.AnalyticWeight.twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar)}`AnalyticWeight.twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar`:
  for the weight $`(n, \nu_0)`, a scalar $`u I` acts by $`n(u) \nu_0(u)^2`.
* {forward}`TauCeti.MvPowerSeries.AnalyticWeight.algebraic_twistedAutomorphyFactor_slash_apply_of_eq_scalar`:
  for algebraic weights, a scalar $`u I` acts by $`\prod_i \sigma_i(u)^{m_i + 2 s_i}`.

## References

* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320 (2007), 59–120, §§9–10.
-/

public section

open MvPowerSeries MulOpposite TauCeti.Matrix IsDiscreteValuationRing

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  {k : ℕ}

namespace RestrictedAutomorphyFactor

variable {M : Type*} [Monoid M] (A : RestrictedAutomorphyFactor M R k)
  {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)

/-- *Normalizing a determinant character.* Let {lean}`M` map to the multiplicative monoid of a
discrete valuation ring by {lean}`φ` (for instance by the determinant) and let {lean}`χ` be a
character of that monoid. At {lean}`γ` with $`\operatorname{ord} \varphi(\gamma) = e`, the slash
operator twisted by $`\chi(\varphi \gamma)` is $`\chi(\varpi)^e` times the one twisted by
$`\nu(\varphi \gamma)`, where $`\nu` is the normalized character of the restriction of {lean}`χ` to
the units. -/
theorem twist_slash_apply_eq_pow_smul (φ : M →* O) (χ : O →* R) {γ : M} {e : ℕ}
    (hγ : addVal O (φ γ) = e) (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (A.twist (χ.comp φ)).slash (op γ) f =
      χ ϖ ^ e • (A.twist ((normalizedChar hϖ (χ.comp (Units.coeHom O)) : O →* R).comp φ)).slash
        (op γ) f := by
  rw [twist_slash_apply, twist_slash_apply, smul_smul, MonoidHom.comp_apply, MonoidHom.comp_apply,
    map_eq_pow_mul_normalizedChar hϖ χ hγ, MonoidHom.coe_ofClass]

/-- *The untwisted weights are those with $`\nu_0 = 1`*: twisting by the normalized character of the
trivial character does not change the slash operator of an element {lean}`γ` with {lean}`φ γ ≠ 0`.
-/
theorem twist_normalizedChar_one_slash_apply (φ : M →* O) {γ : M} (hγ : φ γ ≠ 0)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (A.twist ((normalizedChar hϖ (1 : Oˣ →* R) : O →* R).comp φ)).slash (op γ) f =
      A.slash (op γ) f := by
  rw [twist_slash_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    normalizedChar_one_apply hϖ hγ, one_smul]

end RestrictedAutomorphyFactor

namespace AnalyticWeight

variable {r : Fin k → ℝ} [∀ i, Fact (0 < r i)] {O : Type*} [CommRing O] {I : Ideal O}
  {hI : I ≤ Ring.jacobson O} {σ : Fin k → O →+* R} (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)

/-- The automorphy factor of an analytic weight $`n` *twisted by a determinant character*: for a
character {lean}`ψ` of the multiplicative monoid of {lean}`O`, the factor
$`\gamma \mapsto n(d) \cdot N(\sigma(c/d) z) \cdot \psi(\det \gamma)`. For {lean}`ψ` the normalized
character $`\nu` of a determinant character $`\nu_0`
({name}`IsDiscreteValuationRing.normalizedChar`), this is the factor $`j_{\kappa}` of the weight
$`\kappa = (n, \nu_0)`. -/
noncomputable def twistedAutomorphyFactor (ψ : O →* R) :
    RestrictedAutomorphyFactor (sigma0Submonoid I hI) R k :=
  (κ.automorphyFactor hσ hσI hr).twist
    (ψ.comp (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype))

theorem twistedAutomorphyFactor_def (ψ : O →* R) :
    κ.twistedAutomorphyFactor (hI := hI) hσ hσI hr ψ = (κ.automorphyFactor hσ hσI hr).twist
      (ψ.comp (Matrix.detMonoidHom.comp (sigma0Submonoid I hI).subtype)) :=
  (rfl)

/-- The slash operators of the twisted factor are those of the analytic weight, scaled by
$`\psi(\det \gamma)`. -/
theorem twistedAutomorphyFactor_slash_apply (ψ : O →* R) (γ : sigma0Submonoid I hI)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op γ) f =
      ψ (γ : Matrix (Fin 2) (Fin 2) O).det • (κ.automorphyFactor hσ hσI hr).slash (op γ) f :=
  RestrictedAutomorphyFactor.twist_slash_apply _ _ γ f

/-- *The slash of a chart for a twisted weight*: the chart {lean}`!![π, x; 0, 1]` acts by
$`\psi(\pi)` times the affine substitution $`z_i = \sigma_i(x) + \sigma_i(\pi) w_i`. -/
theorem twistedAutomorphyFactor_slash_sigma0Chart_apply (ψ : O →* R) (π x : O)
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op (sigma0Chart (hI := hI) π x)) f =
      ψ π • restrictedAffine (fun i ↦ σ i x) (fun i ↦ σ i π)
        (fun i ↦ hσ i x) (fun i ↦ by simpa using hσ i π) f := by
  rw [twistedAutomorphyFactor_slash_apply, automorphyFactor_slash_sigma0Chart_apply]
  simp [Matrix.det_fin_two_of]

/-- *Scalars for a twisted weight*: a scalar matrix $`u I`, for a unit {lean}`u`, acts by the
constant $`n(u) \psi(u)^2`. -/
theorem twistedAutomorphyFactor_slash_apply_of_eq_scalar (ψ : O →* R) {γ : sigma0Submonoid I hI}
    {u : Oˣ} (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr ψ).slash (op γ) f = (κ.char u * ψ u ^ 2) • f := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) O).det = (u : O) ^ 2 := by
    rw [hγ, Matrix.det_fin_two]
    simp [sq]
  rw [twistedAutomorphyFactor_slash_apply,
    κ.automorphyFactor_slash_apply_of_eq_scalar hσ hσI hr hγ, smul_smul, hdet, map_pow, mul_comm]

variable [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (ν₀ : Oˣ →* R)

/-- *{lean}`ν₀` is seen by $`\operatorname{diag}(u, 1)`*: for a unit {lean}`u`, the weight
$`(n, \nu_0)` multiplies the constant function by $`\nu_0(u)`, although the denominator $`c z + d`
is $`1`. -/
theorem twistedAutomorphyFactor_normalizedChar_slash_sigma0Chart_units_zero_one (u : Oˣ) :
    (κ.twistedAutomorphyFactor hσ hσI hr (normalizedChar hϖ ν₀)).slash
        (op (sigma0Chart (hI := hI) (u : O) 0)) 1 =
      algebraMap R _ (ν₀ u) := by
  rw [twistedAutomorphyFactor_slash_sigma0Chart_apply, map_one, MonoidHom.coe_ofClass,
    normalizedChar_units, Algebra.smul_def, mul_one]

/-- *Scalars for the weight $`(n, \nu_0)`*: a scalar matrix $`u I`, for a unit {lean}`u`, acts by
the constant $`n(u) \nu_0(u)^2`. -/
theorem twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar {γ : sigma0Submonoid I hI}
    {u : Oˣ} (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    (κ.twistedAutomorphyFactor hσ hσI hr (normalizedChar hϖ ν₀)).slash (op γ) f =
      (κ.char u * ν₀ u ^ 2) • f := by
  rw [twistedAutomorphyFactor_slash_apply_of_eq_scalar _ hσ hσI hr _ hγ, MonoidHom.coe_ofClass,
    normalizedChar_units]

/-- *Scalars for algebraic weights*: for $`n(u) = \prod_i \sigma_i(u)^{m_i}` and
$`\nu_0(u) = \prod_i \sigma_i(u)^{s_i}`, a scalar matrix $`u I`, for a unit {lean}`u`, acts by
$`\prod_i \sigma_i(u)^{m_i + 2 s_i}`. -/
theorem algebraic_twistedAutomorphyFactor_slash_apply_of_eq_scalar (m s : Fin k → ℕ)
    {γ : sigma0Submonoid I hI} {u : Oˣ}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) O) = Matrix.scalar (Fin 2) (u : O))
    (f : IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ)) :
    ((algebraic σ r m).twistedAutomorphyFactor hσ hσI hr
        (normalizedChar hϖ (algebraic σ r s).char)).slash (op γ) f =
      (∏ i, σ i u ^ (m i + 2 * s i)) • f := by
  rw [twistedAutomorphyFactor_normalizedChar_slash_apply_of_eq_scalar _ hσ hσI hr hϖ _ hγ,
    algebraic_char_apply, algebraic_char_apply, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul, ← pow_add, mul_comm 2]

end AnalyticWeight

end TauCeti.MvPowerSeries
