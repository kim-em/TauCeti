/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Braid
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Demazure's character formula for the longest element

Let $`P` be a root datum with a base, weight lattice $`M` and Weyl group $`W`, and let $`D_i` be the
integral Demazure operator of the simple root $`\alpha_i` on $`\mathbb{Z}[M]`
({name}`RootPairing.demazureOperator`). For a reduced word $`\omega = (i_1, \ldots, i_r)` of the
longest element $`w_0` of $`W` write $`D_{w_0} = D_{i_1} \cdots D_{i_r}`; by word independence
({name}`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq`) it does not depend on $`\omega`.
This file proves *Demazure's formula*

$`\Delta \cdot D_{w_0}(f) = \sum_{w \in W} \operatorname{sgn}(w) e^{-(\rho - w \rho)} w(f)`,

where $`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})` is the Weyl denominator and the right-hand
side is the dot alternatization $`J(f)` of
{module}`TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral`. For $`f = e^{\lambda}` the
right-hand side is $`\sum_w \operatorname{sgn}(w) e^{w \cdot \lambda}`, so $`D_{w_0}(e^{\lambda})`
is Weyl's quotient $`\sum_w \operatorname{sgn}(w) e^{w \cdot \lambda} / \Delta`. This is the
combinatorial side of the Weyl character formula and of the longest-word case of the Demazure
character formula; identifying $`D_{w_0}(e^{\lambda})` with a formal character (of a module, or of
the sections of a line bundle on the flag variety) is not done here.

## The argument

Three facts combine.

* $`J \circ D_i = J`. Put $`u = D_i f`. The localization identity
  $`(1 - e^{-\alpha_i}) u = f - e^{-\alpha_i} s_i(f)` and the invariance $`s_i(u) = u` give
  $`u - e^{-\alpha_i} s_i(u) = f - e^{-\alpha_i} s_i(f)`. Since $`J(e^{-\alpha_i} s_i(g)) = -J(g)`,
  applying $`J` gives $`2 J(u) = 2 J(f)`.
* $`D_{w_0}(f)` is Weyl-invariant. Each simple reflection $`s_i` is a left descent of $`w_0`, so
  $`w_0` has a reduced word beginning with $`i`, and $`D_{w_0} = D_i D_{w'}` has image fixed by
  $`s_i`.
* $`J` is linear over the Weyl-invariant elements and $`J(1) = \Delta`
  ({name}`RootPairing.dotAlternatization_one`).

Hence $`J(f) = J(D_{w_0} f) = D_{w_0}(f) \cdot J(1) = \Delta \cdot D_{w_0}(f)`.

The longest element is described by the property used, that every simple reflection is a left
descent; a reduced word with this property exists
({name}`RootPairing.exists_isReduced_forall_isLeftDescent`).

## Main results

* {forward}`RootPairing.dotAlternatization_demazureOperator`: $`J(D_i f) = J(f)`.
* {forward}`RootPairing.dotAlternatization_prod_map_demazureOperator`:
  $`J(D_{i_1} \cdots D_{i_r} f) = J(f)` for every word.
* {forward}`RootPairing.isWeylInvariant_prod_map_demazureOperator`: $`D_{w_0}(f)` is Weyl-invariant.
* {forward}`RootPairing.weylDenominator_mul_prod_map_demazureOperator`: *Demazure's formula*
  $`\Delta \cdot D_{w_0}(f) = J(f)`, and
  {forward}`RootPairing.weylDenominator_mul_prod_map_demazureOperator_single`, its value on
  $`e^{\lambda}`.

## References

* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Part II, §14.
* S. Kumar, _Kac–Moody Groups, their Flag Varieties and Representation Theory_, §8.2.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced]

/-- *The longest-element Demazure operator has Weyl-invariant image*: the product of the Demazure
operators along a reduced word of the longest element $`w_0` (an element of which every simple
reflection is a left descent) sends every element of $`\mathbb{Z}[M]` to a Weyl-invariant one. -/
theorem isWeylInvariant_prod_map_demazureOperator {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (f : AddMonoidAlgebra ℤ M) :
    IsWeylInvariant P ((ω.map fun m : b.support ↦ P.demazureOperator m).prod f) := by
  set cs := weylCoxeterSystem P b
  refine isWeylInvariant_of_forall_coeff_reflection P b fun i hi x ↦ ?_
  -- Some reduced word for `π ω` starts with `sᵢ`, so `D_ω = Dᵢ D_{ω'}` has image fixed by `sᵢ`.
  obtain ⟨ω', hω', hw'⟩ := cs.exists_isReduced (cs.simple ⟨i, hi⟩ * cs.wordProd ω)
  have hred := cs.isReduced_cons_of_isLeftDescent (hdesc ⟨i, hi⟩) hω' hw'.symm
  have heq := prod_map_demazureOperator_eq_of_wordProd_eq P b hω hred
    (by rw [cs.wordProd_cons, ← hw', cs.simple_mul_simple_cancel_left])
  rw [heq, List.map_cons, List.prod_cons, mul_apply_eq_comp]
  exact P.coeff_reflection_demazureOperator i _ x

variable [Fintype P.weylGroup]

/-- *The dot alternatization absorbs the Demazure operators*: $`J(D_i f) = J(f)` for a simple root
$`\alpha_i`. -/
@[simp]
theorem dotAlternatization_demazureOperator {i : ι} (hi : i ∈ b.support)
    (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b (P.demazureOperator i f) = dotAlternatization P b f := by
  set u := P.demazureOperator i f
  have hu : u - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv u =
      f - single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
    rw [mapDomainRingEquiv_reflection_demazureOperator, ← one_sub_mul,
      one_sub_single_neg_root_mul_demazureOperator]
  have h2 := congrArg (dotAlternatization P b) hu
  simp only [map_sub, dotAlternatization_single_neg_root_mul P b hi, sub_neg_eq_add,
    ← two_smul ℤ] at h2
  exact smul_right_injective _ two_ne_zero h2

/-- The dot alternatization absorbs every product of Demazure operators of simple roots,
$`J(D_{i_1} \cdots D_{i_r} f) = J(f)`, whether or not the word is reduced. -/
theorem dotAlternatization_prod_map_demazureOperator (ω : List b.support)
    (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b ((ω.map fun m : b.support ↦ P.demazureOperator m).prod f) =
      dotAlternatization P b f := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      dotAlternatization_demazureOperator P b i.property, ih]

/-- *Demazure's formula for the longest element*: for a reduced word {lean}`ω` of the longest
element $`w_0` (an element of which every simple reflection is a left descent),

$`\Delta \cdot D_{w_0}(f) = \sum_{w \in W} \operatorname{sgn}(w) e^{-(\rho - w \rho)} w(f)`,

where $`D_{w_0}` is the product of the Demazure operators along {lean}`ω`, $`\Delta` is the Weyl
denominator and the right-hand side is the dot alternatization
({name}`RootPairing.dotAlternatization_apply`). Since $`\Delta` is not a zero divisor, this
determines $`D_{w_0}(f)`. -/
theorem weylDenominator_mul_prod_map_demazureOperator {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (f : AddMonoidAlgebra ℤ M) :
    weylDenominator P b * (ω.map fun m : b.support ↦ P.demazureOperator m).prod f =
      dotAlternatization P b f := by
  rw [← dotAlternatization_prod_map_demazureOperator P b ω f, ← dotAlternatization_one,
    mul_comm, ← dotAlternatization_mul_of_isWeylInvariant P b
      (isWeylInvariant_prod_map_demazureOperator P b hω hdesc f), mul_one]

/-- *Demazure's formula on a basis element*: $`D_{w_0}(e^{\lambda})` is Weyl's quotient. For a
reduced word {lean}`ω` of the longest element $`w_0` and a weight $`\lambda`,

$`\Delta \cdot D_{w_0}(e^{\lambda}) = \sum_{w \in W} \operatorname{sgn}(w) e^{w \lambda - (\rho - w \rho)}`,

the alternating sum over the dot orbit $`w \cdot \lambda = w(\lambda + \rho) - \rho`. -/
theorem weylDenominator_mul_prod_map_demazureOperator_single {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)
    (lam : M) :
    weylDenominator P b * (ω.map fun m : b.support ↦ P.demazureOperator m).prod (single lam 1) =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
        single (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 := by
  rw [weylDenominator_mul_prod_map_demazureOperator P b hω hdesc, dotAlternatization_single]

end RootPairing
