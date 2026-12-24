/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.TaylorExponential
public import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal homomorphism of an isogeny of normalised pointed lattices

Let $`(L, t, a_1)` and $`(L', t', a_1')` be normalised pointed lattices
({name}`PeriodPair.IsNormalizedPointed`), $`\iota` from $`\mathbb{C}` to $`R` a ring homomorphism
into a $`\mathbb{Q}`-algebra (such as $`\mathbb{C}_p`), and write $`y_C`, $`y_{C'}` for the Taylor
series at $`0` of {forward_lean}`(L : PeriodPair).translatedY t a₁` and
{forward_lean}`(L' : PeriodPair).translatedY t' a₁'` with $`\iota` applied to their coefficients.
Let $`\hat{E}^y_C` be the formal group law of $`y^2 + \iota(a_1)xy = x^3 + x` in the parameter $`y`
at $`(0, 0)`, whose exponential is $`y_C`
({name}`PeriodPair.IsNormalizedPointed.map_taylorSeries_translatedY_eq_exp`).

For $`c \in R` let $`h_c = \exp_{\hat{E}^y_{C'}}(c \cdot \log_{\hat{E}^y_C}(Z))` be the homomorphism
of formal group laws from $`\hat{E}^y_C` to $`\hat{E}^y_{C'}` with linear coefficient $`c`
({name}`TauCeti.FormalGroupHom.ofCoeffOne`). For $`c = \iota(a)` it is the series $`h_a` of the
isogeny $`z \mapsto a z`. We prove

$`h_c(y_C(z)) = y_{C'}(c z)`, and $`h_c` is the only series with this property, since substituting
$`y_C` is injective. For $`C' = C`, the series $`[\alpha]_C = h_{\alpha}` satisfy
$`[\alpha]_C \circ [\beta]_C = [\alpha\beta]_C`
({name}`TauCeti.FormalGroupHom.ofCoeffOne_comp_ofCoeffOne`),
$`[\alpha + \beta]_C = \hat{E}^y_C([\alpha]_C, [\beta]_C)`
({name}`TauCeti.FormalGroupHom.toPowerSeries_ofCoeffOne_add`) and $`[1]_C = Z`
({name}`TauCeti.FormalGroupHom.ofCoeffOne_one`), so $`\alpha \mapsto [\alpha]_C` is a ring
homomorphism into the endomorphisms of $`\hat{E}^y_C` over $`R`; and for $`n \in \mathbb{Z}`,
$`[n]_C` is the multiplication-by-$`n` series of $`\hat{E}^y_C`
({name}`TauCeti.FormalGroupHom.toPowerSeries_ofCoeffOne_intCast`). The series $`h_c` are constructed
over the $`\mathbb{Q}`-algebra $`R`; no integrality statement is made.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.subst_map_taylorSeries_translatedY_injective`:
  substituting $`y_C` is injective.
* {forward}`PeriodPair.IsNormalizedPointed.subst_ofCoeffOne_map_taylorSeries_translatedY`:
  $`h_c(y_C) = y_{C'}(c z)`.
* {forward}`PeriodPair.IsNormalizedPointed.toPowerSeries_ofCoeffOne_eq_of_subst_eq`: uniqueness of
  $`h_c`.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, IV.4 and IV.5.
-/

public section

open PowerSeries TauCeti WeierstrassCurve

namespace PeriodPair.IsNormalizedPointed

variable {L L' : PeriodPair} {t t' a₁ a₁' : ℂ} {R : Type*} [CommRing R]

/-- The formal group law of `y² + c x y = x³ + x` in the parameter `y` at `(0, 0)`. -/
local notation "Ey[" c "]" =>
  WeierstrassCurve.formalTranslate (orderTwoForm c) (isUnit_orderTwoForm_a₄ c) •
    WeierstrassCurve.formalGroup (orderTwoForm c)

/-- *Substituting the Taylor series of $`y` is injective*: for a normalised pointed lattice
$`(\Lambda, t, a_1)` and {lean}`ι : ℂ →+* R`, $`f \mapsto f(y_C)` is injective, where $`y_C` is the
Taylor series at $`0` of $`\operatorname{translatedY}_L(t, a_1)` with {lean}`ι` applied to its
coefficients. -/
theorem subst_map_taylorSeries_translatedY_injective
    (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* R) :
    Function.Injective fun f : R⟦X⟧ ↦ f.subst ((taylorSeries (L.translatedY t a₁) 0).map ι) := by
  let : Algebra ℚ R := (ι.comp (algebraMap ℚ ℂ)).toAlgebra
  have hexp := HasSubst.of_constantCoeff_zero' (Ey[ι a₁]).constantCoeff_exp
  have hlog := HasSubst.of_constantCoeff_zero' (Ey[ι a₁]).constantCoeff_log
  have key (k : R⟦X⟧) :
      PowerSeries.subst (Ey[ι a₁]).log
        (k.subst ((taylorSeries (L.translatedY t a₁) 0).map ι) : R⟦X⟧) = k := by
    rw [h.map_taylorSeries_translatedY_eq_exp, subst_comp_subst_apply hexp hlog,
      FormalGroup.subst_log_exp, X_subst]
  intro f g hfg
  rw [← key f, ← key g]
  exact congrArg (PowerSeries.subst (Ey[ι a₁]).log) hfg

/-- *The formal homomorphism of an isogeny*: for normalised pointed lattices $`(\Lambda, t, a_1)`,
$`(\Lambda', t', a_1')`, {lean}`ι : ℂ →+* R` into a $`\mathbb{Q}`-algebra and $`c \in R`, the
homomorphism $`h_c = \exp_{\hat{E}^y_{C'}}(c \cdot \log_{\hat{E}^y_C})` of the formal group laws in
the parameter $`y` satisfies $`h_c(y_C(z)) = y_{C'}(c z)`, where $`y_C`, $`y_{C'}` are the Taylor
series at $`0` of the translated coordinates $`y` with {lean}`ι` applied to their coefficients. -/
theorem subst_ofCoeffOne_map_taylorSeries_translatedY [Algebra ℚ R]
    (h : L.IsNormalizedPointed t a₁) (h' : L'.IsNormalizedPointed t' a₁') (ι : ℂ →+* R)
    (c : R) :
    (FormalGroupHom.ofCoeffOne Ey[ι a₁] Ey[ι a₁'] c).toPowerSeries.subst
        ((taylorSeries (L.translatedY t a₁) 0).map ι) =
      ((taylorSeries (L'.translatedY t' a₁') 0).map ι).rescale c := by
  rw [h.map_taylorSeries_translatedY_eq_exp, h'.map_taylorSeries_translatedY_eq_exp,
    FormalGroupHom.subst_exp_toPowerSeries, FormalGroupHom.coeff_one_ofCoeffOne,
    rescale_eq_subst]

/-- *Uniqueness of the formal homomorphism of an isogeny*: a power series {lean}`f` with
$`f(y_C(z)) = y_{C'}(c z)` is the homomorphism $`h_c` with linear coefficient {lean}`c` from the
formal group law of {name}`C` in $`y` to that of $`C'`. -/
theorem toPowerSeries_ofCoeffOne_eq_of_subst_eq [Algebra ℚ R]
    (h : L.IsNormalizedPointed t a₁) (h' : L'.IsNormalizedPointed t' a₁') (ι : ℂ →+* R)
    {c : R} {f : R⟦X⟧}
    (hf : f.subst ((taylorSeries (L.translatedY t a₁) 0).map ι) =
      ((taylorSeries (L'.translatedY t' a₁') 0).map ι).rescale c) :
    (FormalGroupHom.ofCoeffOne Ey[ι a₁] Ey[ι a₁'] c).toPowerSeries = f :=
  h.subst_map_taylorSeries_translatedY_injective ι
    ((h.subst_ofCoeffOne_map_taylorSeries_translatedY h' ι c).trans hf.symm)

end PeriodPair.IsNormalizedPointed
