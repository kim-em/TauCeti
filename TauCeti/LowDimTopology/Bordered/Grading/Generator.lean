/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.CurveHomology
public import TauCeti.LowDimTopology.Bordered.Grading.Domain
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradings of the generators of a bordered Heegaard diagram

Lipshitz, Ozsváth and Thurston grade the bordered invariants of a bordered Heegaard diagram one
spin^c structure at a time. Fix a generator $`x_0`. For a generator $`x` in the same
$`\varepsilon`-class, $`\varepsilon(x_0, x) = 0`, there is a domain $`B` from $`x_0` to $`x` with
basepoint multiplicity zero, and the grading of $`x` is the right coset $`P(x_0) g'(B)` of the
grading $`g'(B)` of $`B` modulo the subgroup $`P(x_0)` of gradings of periodic domains at $`x_0`. It
does not depend on the choice of $`B`
({name}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.rightRel_domainGrading`). Generators in
other $`\varepsilon`-classes get no grading from $`x_0`: no domain connects them to $`x_0`.

This file defines that grading, {forward}`TauCeti.BorderedHeegaardRegionSystem.generatorGrading`
applied to χ, x₀, x and h, an element of $`P(x_0) \backslash G`, for a generator $`x` with
$`h : \varepsilon(x_0, x) = 0`, where $`G` is the grading group
{forward_lean}`TauCeti.StrandGradingGroup (Fin n)` and $`\chi` records the Euler characteristics of
the regions. Its characteristic property is that it is the class of $`g'(B)` for every domain $`B`
from $`x_0` to $`x` with basepoint multiplicity zero
({forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq`). The base
generator has the class of $`1`, and a domain $`B` of basepoint multiplicity zero from $`x` to $`y`
multiplies the grading by $`g'(B)` on the right,
$`\operatorname{gr}(y) = \operatorname{gr}(x)\, g'(B)`
({forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq_mk_mul`).

## Main definitions

* {forward}`TauCeti.BorderedHeegaardRegionSystem.generatorGrading`: the grading $`P(x_0) g'(B)` of a
  generator in the $`\varepsilon`-class of $`x_0`.

## Main results

* {forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq`: the grading
  is the class of the grading of any domain from $`x_0` with basepoint multiplicity zero.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.generatorGrading_self`: the base generator has
  grading the class of $`1`.
* {forward}`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.generatorGrading_eq_mk_mul`:
  $`\operatorname{gr}(y) = \operatorname{gr}(x)\, g'(B)` for a domain $`B` from $`x` to $`y` with
  basepoint multiplicity zero.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer. Math.
  Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10:
  the grading sets of the bordered invariants as cosets of the gradings of periodic domains, and
  the gradings of generators within a spin^c structure.
-/

public section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

universe u v w r

variable {g n : ℕ} {Arc : Type u} {AlphaCircle : Type v} {Point : Type w} {Region : Type r}
  (H : BorderedHeegaardRegionSystem g n Arc AlphaCircle Point Region)
  [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ)

/-- The *grading of a generator* {lean}`x` in the $`\varepsilon`-class of the base generator
{lean}`x₀`: the right coset $`P(x_0) g'(B)` of the grading of a domain $`B` from {lean}`x₀` to
{lean}`x` with basepoint multiplicity zero, modulo the gradings $`P(x_0)` of the periodic domains at
{lean}`x₀`. By {forward}`IsDomainBetween.generatorGrading_eq` every such domain gives the same
coset. -/
noncomputable def generatorGrading (x₀ x : H.Generator) (h : H.epsilon x₀ x = 0) :
    Quotient (QuotientGroup.rightRel (H.periodicGradings χ x₀)) :=
  Quotient.mk _ (H.domainGrading χ x₀ x ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose)

variable {H} {x₀ x y : H.Generator} {D B : Region → ℤ}

/-- *The grading of a generator is the class of the grading of any domain* from the base
generator to it with basepoint multiplicity zero. -/
theorem IsDomainBetween.generatorGrading_eq (hD : H.IsDomainBetween x₀ x D)
    (h₀ : D (H.borderRegion 0) = 0) (h : H.epsilon x₀ x = 0) :
    H.generatorGrading χ x₀ x h = Quotient.mk _ (H.domainGrading χ x₀ x D) := by
  have hB := ((epsilon_eq_zero_iff_exists_basepoint_eq 0).mp h).choose_spec
  exact Quotient.sound (hB.1.rightRel_domainGrading χ hD (h₀.trans hB.2.symm))

/-- The base generator has the grading of the trivial coset. -/
@[simp]
theorem generatorGrading_self (x₀ : H.Generator) (h : H.epsilon x₀ x₀ = 0) :
    H.generatorGrading χ x₀ x₀ h = Quotient.mk _ 1 := by
  rw [(isDomainBetween_zero x₀).generatorGrading_eq χ rfl, domainGrading_zero]

/-- *A domain multiplies the grading by its own grading.* If {lean}`B` connects {lean}`x` to
{lean}`y` with basepoint multiplicity zero, then
$`\operatorname{gr}(y) = \operatorname{gr}(x)\, g'(B)` for the gradings relative to any base
generator {lean}`x₀` in their $`\varepsilon`-class: whenever $`\operatorname{gr}(x)` is the coset of
{lean}`a`, $`\operatorname{gr}(y)` is the coset of $`a\, g'(B)`. -/
theorem IsDomainBetween.generatorGrading_eq_mk_mul (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) {hx : H.epsilon x₀ x = 0} {a : StrandGradingGroup (Fin n)}
    (ha : H.generatorGrading χ x₀ x hx = Quotient.mk _ a) (hy : H.epsilon x₀ y = 0) :
    H.generatorGrading χ x₀ y hy = Quotient.mk _ (a * H.domainGrading χ x y B) := by
  obtain ⟨D, hD, hD₀⟩ := (epsilon_eq_zero_iff_exists_basepoint_eq 0).mp hx
  rw [hD.generatorGrading_eq χ hD₀] at ha
  have hrel : QuotientGroup.rightRel _ _ _ := Quotient.exact ha
  rw [(hD.add hB).generatorGrading_eq χ (by simp [hD₀, h₀]), hD.domainGrading_add χ hB]
  exact Quotient.sound <| QuotientGroup.rightRel_apply.mpr <| by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp hrel

end BorderedHeegaardRegionSystem

end TauCeti
