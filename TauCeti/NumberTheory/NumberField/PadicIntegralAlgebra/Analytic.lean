/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.PrincipalCharacterRadius
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.ProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.OrbitChar.Analytic
import TauCeti.NumberTheory.Padics.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eventual analyticity of weights along principal units

Let $`O_p = \mathbb{Z}_p \otimes_{\mathbb{Z}} \mathcal{O} K` be the integral $`p`-adic algebra of a
number field $`K`, and let $`\kappa : O_p^x \to R^x` be a continuous character, a $`p`-adic weight.
The principal unit group $`H_1 = 1 + p O_p` is pro-$`p`, so each $`u \in H_1` has $`p`-adic powers
$`u^z`, $`z \in \mathbb{Z}_p`. The *orbit character* of $`\kappa` at $`u` is the continuous additive
character

```
z ↦ κ(u ^ z),   ℤ_p → R
```

({forward}`TauCeti.NumberField.PadicIntegralAlgebra.orbitChar`), the orbit character
{name}`TauCeti.IsProP.orbitChar` of the restriction of $`\kappa` to $`H_1`. It is the restriction of
$`\kappa` to the one-parameter subgroup through $`u`, and is determined by its value $`\kappa(u)` at
$`z = 1`.

When $`R` is a complete ultrametric normed ring over $`\mathbb{Z}_p`, the orbit character is the
Mahler series $`z \mapsto \sum_n \binom{z}{n} t^n = (1 + t)^z` with $`t = \kappa(u) - 1`
({name}`TauCeti.IsProP.orbitChar_eq_addChar_of_value_at_one`). When moreover $`R` is a normed
$`\mathbb{Q}_p`-module and $`\|\kappa(u) - 1\| < r_h = p^{-1 / ((p - 1) p^h)}`, Amice's expansion of
$`(1 + t)^z` shows that the orbit character is analytic on every disc $`a + p^h \mathbb{Z}_p`: it is
the evaluation of a coefficient vector of norm one in the analytic stage $`\operatorname{LA}_h(R)`.
These facts hold for any pro-$`p` group ({name}`TauCeti.IsProP.eval_addCharExpansion_eq_orbitChar`
and its companions), and the results of the same names below are their specialisations to $`H_1`.

This gives two forms of the eventual analyticity of continuous weights along the one-parameter
subgroups $`z \mapsto u^z` of the principal units.

* For any complete ultrametric normed $`\mathbb{Q}_p`-algebra $`R`, a continuous weight is analytic
  along every one-parameter subgroup through a principal unit $`u` close enough to $`1`: for every
  such $`u`, hence for every $`u \in H_s` for some depth $`s`, the orbit character is analytic on
  the whole of $`\mathbb{Z}_p`, at every level. The depth depends on $`\kappa`, and is not bounded
  in terms of any numerical invariant fixed in advance.
* If the norm of $`R` is moreover power-multiplicative, as on a uniform Banach
  $`\mathbb{Q}_p`-algebra, the principal character radius
  $`T(\kappa) = \sup \{ \|\kappa(u) - 1\| : u \in H_{\mathrm{depth}} \}` is less than one, and any
  level $`h` with $`T(\kappa) < r_h` serves for all $`u \in H_{\mathrm{depth}}` at once. Such a
  level exists because $`r_h \to 1`, and every larger level works as well. The level is only an
  upper bound: nothing is claimed about the least level at which a given weight is analytic.

Analyticity of $`\kappa` itself on a polydisc chart of $`H_s`, read in a $`\mathbb{Z}_p`-basis of
$`H_s`, is not proved here.

## Main definitions

All declarations are in the namespace {name}`TauCeti.NumberField.PadicIntegralAlgebra`.

* $`\operatorname{orbitChar}(\kappa, u)`: the orbit character $`z \mapsto \kappa(u^z)`.

## Main results

* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.continuous_orbitChar)}`continuous_orbitChar`:
  the orbit character is continuous.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.eval_addCharExpansion_eq_orbitChar)}`eval_addCharExpansion_eq_orbitChar`:
  if $`\|\kappa(u) - 1\| < r_h`, the orbit character is analytic on the discs of level $`h`.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.exists_eval_eq_orbitChar_of_norm_sub_one_lt)}`exists_eval_eq_orbitChar_of_norm_sub_one_lt`:
  in that case the orbit character is the evaluation of a coefficient vector of norm one.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.eventually_exists_eval_eq_orbitChar)}`eventually_exists_eval_eq_orbitChar`:
  for $`u` close enough to $`1`, the orbit character is analytic at every level.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.exists_eval_eq_orbitChar_of_principalCharacterRadius_lt)}`exists_eval_eq_orbitChar_of_principalCharacterRadius_lt`:
  if $`T(\kappa) < r_h`, every orbit character along $`H_{\mathrm{depth}}` is analytic at level
  $`h`.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.exists_forall_le_exists_eval_eq_orbitChar)}`exists_forall_le_exists_eval_eq_orbitChar`:
  for a power-multiplicative norm, all orbit characters along $`H_{\mathrm{depth}}` are analytic at
  a common level.

## References

* F. Andreatta, A. Iovita, V. Pilloni, _The adic, cuspidal, Hilbert eigenvarieties_, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1.
* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964).
-/

public section

open Filter Topology

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- *The orbit character* of a continuous character $`\kappa : O_p^x \to R^x` at a principal unit
$`u \in H_1`: the additive character $`z \mapsto \kappa(u^z)` of $`\mathbb{Z}_p`, where $`u^z` is
the {lean}`p`-adic power in the pro-{lean}`p` group $`H_1`. It is {name}`TauCeti.IsProP.orbitChar`
for the restriction of {lean}`κ` to $`H_1`, with values in {lean}`R`, so the lemmas about the latter
apply to it. -/
noncomputable abbrev orbitChar {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) : AddChar ℤ_[p] R :=
  (isProP_principalUnits K p one_ne_zero).orbitChar
    ((Units.coeHom R).comp ((κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ).comp
      (principalUnits K p 1).subtype)) u

omit [NumberField K] in
/-- The restriction of a continuous weight to $`H_1`, with values in {lean}`R`, is continuous. -/
private theorem continuous_restrict {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    Continuous ((Units.coeHom R).comp ((κ : (PadicIntegralAlgebra K p)ˣ →* Rˣ).comp
      (principalUnits K p 1).subtype)) :=
  Units.continuous_val.comp (κ.continuous.comp continuous_subtypeVal)

/-- The orbit character of a continuous weight is continuous. -/
theorem continuous_orbitChar {R : Type*} [Monoid R] [TopologicalSpace R]
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) (u : principalUnits K p 1) :
    Continuous (orbitChar κ u) :=
  (isProP_principalUnits K p one_ne_zero).continuous_orbitChar (continuous_restrict κ) u

section Analytic

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- *Analyticity of an orbit character.* If $`\|\kappa(u) - 1\| < r_h`, the orbit character
$`z \mapsto \kappa(u^z)` is analytic on the discs $`a + p^h \mathbb{Z}_p` of level {lean}`h`: it is
the evaluation of the expansion in $`\operatorname{LA}_h(R)` of the character $`(1 + t)^z`,
$`t = \kappa(u) - 1`. -/
theorem eval_addCharExpansion_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) {h : ℕ} (hu : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ⇑(AnalyticStage.eval S (AnalyticStage.addCharExpansion p h _ hu)) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).eval_addCharExpansion_eq_orbitChar S
    (continuous_restrict κ) u hu

variable [NormOneClass R]

/-- If $`\|\kappa(u) - 1\| < r_h`, the orbit character $`z \mapsto \kappa(u^z)` is the evaluation of
a coefficient vector of norm one in $`\operatorname{LA}_h(R)`. -/
theorem exists_eval_eq_orbitChar_of_norm_sub_one_lt (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (u : principalUnits K p 1) {h : ℕ} (hu : ‖((κ u : Rˣ) : R) - 1‖ < amiceRadius p h) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).exists_eval_eq_orbitChar_of_norm_sub_one_lt S
    (continuous_restrict κ) u hu

/-- *Eventual analyticity of the orbit characters of a continuous weight.* For a continuous
character {lean}`κ` of $`O_p^x` with values in a complete ultrametric normed $`\mathbb{Q}_p`-algebra
{lean}`R`, every principal unit $`u` close enough to $`1` has an orbit character
$`z \mapsto \kappa(u^z)` analytic on $`\mathbb{Z}_p` at every level $`h`: it is the evaluation of a
coefficient vector of norm one in $`\operatorname{LA}_h(R)`. Since the $`H_s` form a basis of
neighbourhoods of $`1`, this holds for all $`u \in H_s` for some depth $`s`. This is analyticity
along each one-parameter subgroup $`z \mapsto u^z`, not analyticity of {lean}`κ` on a polydisc chart
of $`H_s`.
-/
theorem eventually_exists_eval_eq_orbitChar (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∀ᶠ u in 𝓝 (1 : principalUnits K p 1),
      ∀ h, ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  (isProP_principalUnits K p one_ne_zero).eventually_exists_eval_eq_orbitChar S
    (continuous_restrict κ)

/-- *A common level from the principal character radius.* If the principal character radius
$`T(\kappa)` of a continuous weight {lean}`κ` is less than $`r_h`, then for every
$`u \in H_{\mathrm{depth}}` the orbit character $`z \mapsto \kappa(u^z)` is analytic on the discs of
level {lean}`h`, with an expansion of norm one. -/
theorem exists_eval_eq_orbitChar_of_principalCharacterRadius_lt
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) {h : ℕ}
    (hT : principalCharacterRadius κ < amiceRadius p h) (u : principalUnits K p 1)
    (hu : (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (principalCharacterDepth p)) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u :=
  exists_eval_eq_orbitChar_of_norm_sub_one_lt S κ u
    (lt_of_le_of_lt (norm_sub_one_le_principalCharacterRadius κ hu) hT)

/-- *The orbit characters of a weight on a uniform algebra are analytic at a common level.* If the
norm of {lean}`R` is power-multiplicative, as on a uniform Banach $`\mathbb{Q}_p`-algebra, then for
every continuous weight {lean}`κ` there is a level $`h` such that for every $`k \ge h` and every
$`u \in H_{\mathrm{depth}}` the orbit character $`z \mapsto \kappa(u^z)` is analytic on the discs of
level $`k`, with an expansion of norm one. -/
theorem exists_forall_le_exists_eval_eq_orbitChar (hR : IsPowMul (‖·‖ : R → ℝ))
    (κ : (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ) :
    ∃ h, ∀ k, h ≤ k → ∀ u : principalUnits K p 1,
      (u : (PadicIntegralAlgebra K p)ˣ) ∈ principalUnits K p (principalCharacterDepth p) →
        ∃ f : AnalyticStage p k R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = orbitChar κ u := by
  -- `‖p‖ ≤ ‖p‖_p = p⁻¹ < 1` in the normed `ℤ_p`-algebra `R`.
  have hpR : ‖(p : R)‖ < 1 :=
    (norm_natCast_le_norm_natCast_padic p).trans_lt Padic.norm_p_lt_one
  obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p) (principalCharacterRadius_lt_one hR hpR κ)
  exact ⟨h, fun k hk ↦ exists_eval_eq_orbitChar_of_principalCharacterRadius_lt S κ
    (lt_of_lt_of_le hh (strictMono_amiceRadius.monotone hk))⟩

end Analytic

end TauCeti.NumberField.PadicIntegralAlgebra
