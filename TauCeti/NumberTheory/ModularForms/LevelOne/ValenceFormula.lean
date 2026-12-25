/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Order.AtCusp
public import TauCeti.NumberTheory.ModularForms.Order.OrbitReduction
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ValencePV
import scripts.DocRoles

set_option doc.verso true

/-!
# The valence formula for level-one modular forms

The textbook valence formula, in orbit-sum form and with no hypothesis beyond $`f \ne 0`: for a
nonzero weight-$`k` modular form on $`\operatorname{SL}_2(\mathbb{Z})`,

$`\operatorname{ord}_\infty f + \frac{1}{2} \cdot \operatorname{ord}_i f + \frac{1}{3} \cdot \operatorname{ord}_\rho f + \sum_{q \text{ non-elliptic orbit}} \operatorname{ord}_q f = k / 12`.

The proof assembles the two sides of the development. The contour side
({module}`TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ValencePV`) proves
the identity for the divisor points of any finite set capturing all zeros of the closed fundamental
domain; instantiating it at the canonical divisor set
{name (full := TauCeti.ModularForm.fdZeros)}`fdZeros` discharges both capture hypotheses using
{name (full := TauCeti.ModularForm.mem_fdZeros)}`mem_fdZeros`. The orbit side
({module}`TauCeti.NumberTheory.ModularForms.Order.OrbitReduction`) rewrites the full non-elliptic
orbit sum first as the sum over the canonical left representatives and then as the three point-sum
families — strict interior, left vertical edge, left half-arc — which are literally the families of
the contour identity.

## The uniform form, and why it is the one general level needs

Singling out $`i` and $`\rho` is an artefact of level one, where those are the only two elliptic
points. The intrinsic statement weights _every_ orbit by the reciprocal $`1 / e_P` of its elliptic
order — the order of its $`\operatorname{PSL}(2, \mathbb{Z})`-stabiliser,
{name}`TauCeti.ModularGroup.ellipticOrder` — and then reads

$`\sum_{P \in \operatorname{SL}_2(\mathbb{Z}) \backslash \mathbb{H}} \frac{1}{e_P} \cdot \operatorname{ord}_P f + \operatorname{ord}_\infty f = k / 12`,

with the $`1/2` and the $`1/3` produced by $`e_i = 2` and $`e_{\rho} = 3` and every other weight
equal to $`1`. That is
{forward (full := TauCeti.ModularForm.valence_formula_weighted)}`valence_formula_weighted` below,
stated over $`\mathbb{Q}` because the weights are rational and the two sides are; the level-one
shape above is the special case obtained by splitting off the two orbits at which $`e_P \ne 1`.

The uniform shape is what the general-level formula by the coset norm consumes: there the level-one
formula is applied to the norm
$`\prod_{\gamma \in \Gamma \backslash \operatorname{SL}_2(\mathbb{Z})} f \mid [k] \, \gamma`, and
each level-one weight $`1 / e_P` is redistributed over the $`\Gamma`-orbits inside the
$`\operatorname{SL}_2(\mathbb{Z})`-orbit of $`P` by a stabiliser count. Only in the uniform form is
there a single weight per orbit to redistribute.

## Main declarations

* {forward}`TauCeti.ModularForm.valence_formula`: the valence formula.
* {forward}`TauCeti.ModularForm.valence_formula_weighted`: the uniform form.
* {forward}`TauCeti.ModularForm.twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder`: the
  resulting bound $`12 \cdot \operatorname{ord}_P f \le k \cdot e_P` on a single orbit, and
  {forward}`TauCeti.ModularForm.orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve`,
  the vanishing-order-zero conclusion it forces when $`k \cdot e_P < 12`.

## References

The statement shape follows AINTLIB's textbook orbit-finsum valence formula
([github.com/CBirkbeck/AINTLIB](https://github.com/CBirkbeck/AINTLIB), commit
[2baa76f742][AINTLIB-2baa76f], Apache 2.0,
[projects/LeanModularForms/LeanModularForms/ForMathlib/ValenceFormula.lean][ValenceFormula]), with
its core hypothesis discharged by the contour development rather than assumed. The uniform form
follows the divisor-of-automorphic-forms development in Diamond–Shurman, _A First Course in Modular
Forms_, §§3.5–3.6.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[ValenceFormula]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/ForMathlib/ValenceFormula.lean
-/

public section

open UpperHalfPlane

open scoped ModularForm MatrixGroups Modular

namespace TauCeti

namespace ModularForm

/-- *The valence formula* for weight-{lean}`k` modular forms on $`\operatorname{SL}_2(\mathbb{Z})`:
for $`f \ne 0`, the cusp order, the half-weighted order at $`i`, the third-weighted order at
{name}`ρ` and the orders along the non-elliptic orbits sum to $`k / 12`. -/
theorem valence_formula {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒮ℒ k] (f : F)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    ((∑ᶠ q : NonEllipticOrbit, orderOfVanishingOnOrbit f q.val : ℤ) : ℂ)
        + 1 / 2 * ((orderOfVanishingAt ⇑f UpperHalfPlane.I : ℤ) : ℂ)
        + 1 / 3 * ((orderOfVanishingAt ⇑f ρ : ℤ) : ℂ)
        + qExpansionOrderAtCusp 1 ⇑f = (k : ℂ) / 12 := by
  have hsplit : ((∑ᶠ q : NonEllipticOrbit, orderOfVanishingOnOrbit f q.val : ℤ) : ℂ) =
      ((∑ p ∈ (fdZeros f).filter (fun p : ℍ ↦ 1 < ‖(p : ℂ)‖ ∧ |(p : ℂ).re| < 1 / 2),
          orderOfVanishingAt ⇑f p
        + ∑ p ∈ (fdZeros f).filter (fun p : ℍ ↦ (p : ℂ).re = -(1 / 2) ∧ 1 < ‖(p : ℂ)‖),
          orderOfVanishingAt ⇑f p
        + ∑ p ∈ (fdZeros f).filter
            (fun p : ℍ ↦ (p : ℂ) ≠ (ρ : ℂ) ∧ ‖(p : ℂ)‖ = 1 ∧ (p : ℂ).re < 0),
          orderOfVanishingAt ⇑f p : ℤ) : ℂ) := by
    exact_mod_cast (finsum_orderOfVanishingOnOrbit_eq_sum_canonicalReps f).trans
      (sum_canonicalReps_split f)
  have key := sum_orderOfVanishingAt_add_elliptic_add_qExpansionOrderAtCusp_eq
    f hf (S := fdZeros f) (fun p hp _ ↦ (mem_fdZeros.mp hp).1)
    (fun p hpfd hord ↦ mem_fdZeros.mpr ⟨hpfd, hord⟩)
  push_cast at hsplit key ⊢
  linear_combination hsplit + key

variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

/-! ### The uniform form, weighted by the elliptic orders -/

/-- *The valence formula, uniformly over the orbit space.* For a nonzero weight-{lean}`k` modular
form on $`\operatorname{SL}_2(\mathbb{Z})`, weighting each orbit by the reciprocal of its elliptic
order,

$`\sum_{P \in \operatorname{SL}_2(\mathbb{Z}) \backslash \mathbb{H}} \frac{1}{e_P} \cdot \operatorname{ord}_P f + \operatorname{ord}_\infty f = k / 12`.

This is {name}`valence_formula` with the two exceptional orbits absorbed into the general weight:
$`e_i = 2` and $`e_{\rho} = 3` restore the $`1/2` and the $`1/3`, and $`e_P = 1` elsewhere makes
every other orbit count once. It is the form the general-level formula redistributes along the norm
map, where a single weight per orbit is what a stabiliser count can split. -/
theorem valence_formula_weighted [ModularFormClass F 𝒮ℒ k] (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ, weightedOrderOfVanishingOnOrbit f q)
      + (qExpansionOrderAtCusp 1 ⇑f : ℚ) = (k : ℚ) / 12 := by
  have key := valence_formula f hf
  rw [finsum_weightedOrderOfVanishingOnOrbit_eq_finsum_nonElliptic_add_elliptic f]
  refine Rat.cast_injective (α := ℂ) ?_
  push_cast
  linear_combination key

/-! ### Consequences for a single orbit -/

/-- *The mass at one orbit is bounded by the total mass*: every other term of the uniform valence
formula is nonnegative, so $`12 \cdot \operatorname{ord}_P f \le k \cdot e_P` for a nonzero form. -/
theorem twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder
    [ModularFormClass F 𝒮ℒ k] (f : F)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    12 * orderOfVanishingOnOrbit f q ≤ k * ModularGroup.ellipticOrder q := by
  have hsingle := single_le_finsum q (hasFiniteSupport_weightedOrderOfVanishingOnOrbit f)
    (weightedOrderOfVanishingOnOrbit_nonneg f)
  have hcusp : (0 : ℚ) ≤ (qExpansionOrderAtCusp 1 ⇑f : ℚ) := by
    exact_mod_cast qExpansionOrderAtCusp_nonneg 1 ⇑f
  have htotal := valence_formula_weighted f hf
  have he : (0 : ℚ) < (ModularGroup.ellipticOrder q : ℚ) := by
    exact_mod_cast ModularGroup.ellipticOrder_pos q
  have hle : weightedOrderOfVanishingOnOrbit f q ≤ (k : ℚ) / 12 := by linarith
  have hle' := mul_le_mul_of_nonneg_left hle he.le
  rw [ellipticOrder_mul_weightedOrderOfVanishingOnOrbit] at hle'
  have : (12 : ℚ) * (orderOfVanishingOnOrbit f q : ℚ) ≤
      (k : ℚ) * (ModularGroup.ellipticOrder q : ℚ) := by nlinarith
  exact_mod_cast this

/-- *A small enough weighted degree forces vanishing order zero at an orbit.* If {lean}`f` is
nonzero, this says that {lean}`f` does not vanish there; the statement also covers the zero form
under the convention that its vanishing order is zero. -/
theorem orderOfVanishingOnOrbit_eq_zero_of_weight_mul_ellipticOrder_lt_twelve
    [ModularFormClass F 𝒮ℒ k] (f : F)
    {q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ}
    (hk : k * ModularGroup.ellipticOrder q < 12) :
    orderOfVanishingOnOrbit f q = 0 := by
  rcases eq_or_ne (⇑f : ℍ → ℂ) 0 with hf | hf
  · induction q using Quotient.inductionOn with
    | _ p => simp [hf]
  · have hbound := twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder f hf q
    have := orderOfVanishingOnOrbit_nonneg f q
    omega

end ModularForm

end TauCeti

end
