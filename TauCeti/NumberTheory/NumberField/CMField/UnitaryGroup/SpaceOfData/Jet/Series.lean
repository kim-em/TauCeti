/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# The jet series of a datum

Let $`W` be Weil data of a CM field $`E`, $`V` the space of data of signs $`s`, and $`\theta` a
bounded linear form on $`\mathcal{S}(V)`, typically a theta functional of a lattice. For
$`a \in \mathbb{C}` and $`f \in \mathcal{S}(V)`, the *jet series* of $`f` is the power series in
variables $`z_{w,i}` indexed by $`(w, i) \in \operatorname{InfinitePlace}(E) \times n` (the infinite
places stand in for the CM type $`\Phi`),
```
J_a(f) = Σ_μ (a ^ |μ| / μ!) · θ(v_{z^μ} ⊗ f) · z^μ,
```
where $`v_{z^{\mu}}` is the Fock vector of the monomial $`z^{\mu}` and $`v \otimes f` is the real
insertion.

If all signs are $`+1` and $`pr_{\infty} f = f`, $`J_a(f)` is the Taylor series at $`0` of
$`z \mapsto \Theta_f(a z)`, read on lines, where
$`\Theta_f(z) = \theta(\varrho(z) f) \cdot \exp(|z|^2 / 2)` is the theta function of $`f`: see
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Lines")}`TauCeti.WeilData.taylorSeries_entireTheta_smul`
in {module -checked}`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Lines`.
In the definition, $`J_a(f)` is the series that represents the functional
$`P \mapsto \theta(v_{P(a \cdot)} \otimes f)` through the jet pairing
$`\operatorname{jet}_P(F) = (P(\partial) F)(0)` ({name}`MvPolynomial.jetPairingDualEquiv`), where
$`P(a \cdot)` is {forward_lean}`MvPolynomial.rescale (fun _ ↦ a) P`. Its coefficients are the
values on monomials divided by the factorials $`\mu!`.

## Main definitions

* {forward}`TauCeti.WeilData.jetSeries` θ a: the jet series $`f \mapsto J_a(f)`, as a linear map.

## Main results

* {forward}`TauCeti.WeilData.coeff_jetSeries`: the coefficients of $`J_a(f)`.
* {forward}`TauCeti.WeilData.jetPairing_jetSeries`:
  $`\operatorname{jet}_P(J_a(f)) = \theta(v_{P(a \cdot)} \otimes f)`.
* {forward}`TauCeti.WeilData.constantCoeff_jetSeries`: the constant term of $`J_a(f)` is
  $`\theta(pr_{\infty} f)`.

## Attribution

Adapted from the source's definition of the jet series, the source's lemma identifying the jets of
the jet series with theta values and the source's lemma on the constant coefficient of the jet
series in [grh/src/Lib/Weil/Construction/ThetaJets.lean][ThetaJets] of [lsernau/grh-lean][grh] at
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC). There $`\theta` is the fixed theta functional of the space; here it is a parameter.

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207

[ThetaJets]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/ThetaJets.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open NumberField MvPolynomial

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} [DecidableEq (InfinitePlace E)]

/-- The *jet series*
$`J_a(f) = \sum_{\mu} (a^{|\mu|} / \mu!) \cdot \theta(v_{z^{\mu}} \otimes f) \cdot z^{\mu}` of
$`f \in \mathcal{S}(V)`, in variables $`z_{w,i}` indexed by
$`(w, i) \in \operatorname{InfinitePlace}(E) \times n` (the infinite places stand in for the CM type
{lean}`Φ`). It is the series representing, through the jet pairing, the functional
$`P \mapsto \theta(v_{P(a \cdot)} \otimes f)` on polynomials. -/
def jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) :
    W.spaceOfData s →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
  (jetPairingDualEquiv fun d ↦ (Finsupp.prod_factorial_ne_zero d).isUnit).symm.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun f P ↦ θ (W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (rescale (fun _ ↦ a) P)) f))
      (by simp) (by simp) (by simp) (by simp)

/-- *Jets of the jet series*: the jet of $`J_a(f)` along a polynomial {lean}`P` is
$`\operatorname{jet}_P(J_a(f)) = \theta(v_{P(a \cdot)} \otimes f)`, where $`v_{P(a \cdot)}` is the
Fock vector of $`z \mapsto P(a z)`. -/
@[simp]
theorem jetPairing_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (P : MvPolynomial (InfinitePlace E × n) ℂ) :
    jetPairing P (W.jetSeries θ a f) =
      θ (W.realIntegrated s
        (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (rescale (fun _ ↦ a) P)) f) := by
  rw [jetSeries, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← jetPairingDualEquiv_apply fun d ↦ (Finsupp.prod_factorial_ne_zero d).isUnit,
    LinearEquiv.apply_symm_apply, LinearMap.mk₂_apply]

/-- The coefficient of $`z^{\mu}` in the jet series $`J_a(f)` is
$`a^{|\mu|} / \mu! \cdot \theta(v_{z^{\mu}} \otimes f)`. -/
@[simp]
theorem coeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s)
    (μ : InfinitePlace E × n →₀ ℕ) :
    MvPowerSeries.coeff μ (W.jetSeries θ a f) =
      a ^ μ.degree / (μ.prod fun _ k ↦ (k.factorial : ℂ)) *
        θ (W.realIntegrated s
          (Fock.polyVector (Fock.blockSign (InfinitePlace E) s) (monomial μ 1)) f) := by
  rw [jetSeries, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeff_jetPairingDualEquiv_symm,
    LinearMap.mk₂_apply, rescale_monomial, Finsupp.prod_pow_eq_pow_degree,
    ← smul_eq_mul (a ^ μ.degree) 1, ← smul_monomial]
  simp [div_eq_inv_mul, mul_assoc]

/-- *The constant term of the jet series* is $`\theta(pr_{\infty} f)`, the value of {lean}`θ` at the
real projection of {lean}`f`. -/
@[simp]
theorem constantCoeff_jetSeries (θ : W.spaceOfData s →L[ℂ] ℂ) (a : ℂ) (f : W.spaceOfData s) :
    MvPowerSeries.constantCoeff (W.jetSeries θ a f) = θ (W.projReal s f) := by
  rw [← jetPairing_one, jetPairing_jetSeries, map_one, Fock.polyVector_one, projReal_apply]

end TauCeti.WeilData
