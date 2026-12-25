/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating
-- Non-public: the positive-cone argument is used only inside proofs.
import TauCeti.LinearAlgebra.RootSystem.DominantCone
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl denominator identity

The *Weyl denominator identity* is the equality

$`\prod_{\alpha > 0} (1 - e^{-\alpha}) = \sum_{w \in W} \operatorname{sgn}(w) e^{w \cdot 0}`

in the integral group algebra $`\mathbb{Z}[M]` of the weight space of a root system: the Weyl
denominator {name}`TauCeti.weylDenominator` is the Weyl numerator {name}`TauCeti.weylNumerator` of
the weight $`0`. Written without the dot action $`w \cdot 0 = w(\rho) - \rho` it is the familiar
$`\prod_{\alpha>0}(1 - e^{-\alpha}) = \sum_w \operatorname{sgn}(w) e^{w(\rho) - \rho}`, or, after
multiplying by $`e^{\rho}`, the symmetric form
$`\prod_{\alpha>0}(e^{\alpha/2} - e^{-\alpha/2}) = \sum_w \operatorname{sgn}(w) e^{w(\rho)}`.

It is the case $`\lambda = 0` of the Weyl character formula, which identifies the product of a
formal character with the denominator with the numerator of a dominant weight. Thus the identity is
proved first and on its own, with no representation theory involved.

## The argument

$`\Delta` is alternating for the dot action ({name}`TauCeti.isDotAlternating_weylDenominator`), so
{name}`TauCeti.IsDotAlternating.eq_weylNumerator` reduces the identity to two coefficient
computations on the open chamber of the dot action: the constant term of $`\Delta` is $`1`
({name}`TauCeti.coeff_weylDenominator_zero`, an elementary expansion proved with the denominator
itself), and $`0` is the only weight of that chamber where $`\Delta` does not vanish.

The second computation is the geometric heart of the identity, and is the only step specific to the
denominator. An exponent of $`\Delta` is $`-\nu` for a sum $`\nu` of positive roots; lying in the
open dot chamber makes $`\rho - \nu` strictly dominant, which bounds every
$`\langle \nu, \alpha_i^\vee \rangle` above by $`1`; these pairings are integers, hence nonpositive;
and the only antidominant member of the positive root cone is $`0`
({name}`TauCeti.eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos`).

## The coefficient ring

Everything below is stated over a linearly ordered coefficient ring, which is where the chamber
geometry the proof runs through lives: {name}`TauCeti.openDotDominantChamber` is defined through
{name}`RootPairing.openDominantChamber`, whose orbit-existence theorem asks for
{forward_lean}`[LinearOrder R]`, and {name}`TauCeti.IsDotAlternating.eq_weylNumerator` is stated
over an ordered ring. The identity therefore specializes directly to an ordered root pairing — a
rational or a real one — but not, without a base change, to one over an unordered field such as
$`\mathbb{C}`. Carrying it there is a scalar-restriction question about
{name}`RootPairing.restrictScalars'`, which produces a pairing on the span of the roots rather than
on the ambient weight module, and is not attempted here.

## Main results

* {forward}`TauCeti.weylDenominator_eq_weylNumerator_zero`: *the Weyl denominator identity*,
  $`\Delta = N(0)`.
* {forward}`TauCeti.eq_zero_of_neg_mem_posRootCone_of_mem_openDotDominantChamber`: minus a member of
  the positive root cone lies in the open dot chamber only if it is $`0`.
* {forward}`TauCeti.support_coeff_weylDenominator` and
  {forward}`TauCeti.card_support_coeff_weylDenominator`: consequently $`\Delta` is supported on the
  dot orbit of $`0` and has exactly $`|W|` terms.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. VI, §24.3.
* J.-P. Serre, _Complex Semisimple Lie Algebras_, Ch. VII, §7.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : _root_.RootPairing ι R M N) [Finite ι] (b : P.Base)

section Cone

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem]

/-- *Minus a member of the positive root cone lies in the open dot chamber only if it is $`0`.*

Strict dominance of $`\rho + y` bounds every $`\langle -y, \alpha_i^\vee \rangle` above by $`1`;
these pairings are integers, hence nonpositive, and the only antidominant member of the positive
root cone is $`0`. -/
theorem eq_zero_of_neg_mem_posRootCone_of_mem_openDotDominantChamber {y : M}
    (hcone : -y ∈ posRootCone P b) (hdom : y ∈ openDotDominantChamber P b) : y = 0 := by
  have hzero : -y = 0 := by
    refine eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos b hcone fun i hi => ?_
    obtain ⟨m, hm⟩ := exists_intCast_eq_coroot'_of_mem_posRootCone P b hcone i
    have hlt : P.coroot' i (-y) < 1 := by
      have h0 := (mem_openDotDominantChamber_iff_neg_one_lt_coroot' P b y).mp hdom i hi
      rw [map_neg]
      linarith
    rw [hm] at hlt ⊢
    have hm1 : m < 1 := by exact_mod_cast hlt
    exact_mod_cast (by omega : m ≤ 0)
  exact neg_eq_zero.mp hzero

/-- The Weyl denominator vanishes at a weight of the open chamber of the dot action, unless that
weight is $`0`, since an exponent of $`\Delta` is minus a sum of positive roots. -/
private theorem eq_zero_of_coeff_weylDenominator_ne_zero {y : M}
    (hy : (weylDenominator P b).coeff y ≠ 0)
    (hdom : y ∈ openDotDominantChamber P b) : y = 0 :=
  eq_zero_of_neg_mem_posRootCone_of_mem_openDotDominantChamber P b
    (neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero P b hy) hdom

end Cone

section Identity

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem] [Fintype P.weylGroup]

/-- *The Weyl denominator identity*: the Weyl denominator is the Weyl numerator of the weight
$`0`,

$`\prod_{\alpha > 0} (1 - e^{-\alpha}) = \sum_{w \in W} \operatorname{sgn}(w) e^{w \cdot 0}`,

an identity in the integral group algebra of the weight space. Written without the dot action, the
right-hand side is $`\sum_{w \in W} \operatorname{sgn}(w) e^{w(\rho) - \rho}`.

This is the case $`\lambda = 0` of the Weyl character formula, in which the character of the trivial
module is $`1`. -/
theorem weylDenominator_eq_weylNumerator_zero :
    weylDenominator P b = weylNumerator P b 0 := by
  have := P.flip_isReduced
  exact (isDotAlternating_weylDenominator P b).eq_weylNumerator
    (zero_mem_openDotDominantChamber P b) (coeff_weylDenominator_zero P b)
    fun _ hx hne => eq_zero_of_coeff_weylDenominator_ne_zero P b hne hx

/-- *The Weyl denominator is supported exactly on the dot orbit of $`0`*, one term for each
element of the Weyl group. -/
theorem support_coeff_weylDenominator [DecidableEq M] :
    (weylDenominator P b).coeff.support
      = Finset.univ.image fun w : P.weylGroup => dotAction P b w 0 := by
  rw [weylDenominator_eq_weylNumerator_zero]
  exact support_coeff_weylNumerator P b (zero_mem_dominantChamber P b)

/-- *The Weyl denominator has exactly $`|W|` terms.* Expanding the product over the positive roots
gives $`2^{|\Phi^+|}` terms, which collapse to one for each element of the Weyl group. -/
theorem card_support_coeff_weylDenominator :
    (weylDenominator P b).coeff.support.card = Fintype.card P.weylGroup := by
  rw [weylDenominator_eq_weylNumerator_zero]
  exact card_support_coeff_weylNumerator P b (zero_mem_dominantChamber P b)

end Identity

end TauCeti
