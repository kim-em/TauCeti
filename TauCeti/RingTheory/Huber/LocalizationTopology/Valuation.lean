/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Integral.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Plus
public import TauCeti.RingTheory.Valuation.LtAddSubgroup
public import TauCeti.RingTheory.Valuation.Continuous.Basic
public import TauCeti.RingTheory.Valuation.ExtendToLocalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a valuation to Wedhorn's topological localisation

To a rational subset $`U = R(T/s)` of $`X = \operatorname{Spa}(A, A^+)` one attaches a coordinate
ring together with its ring of integral elements, and Wedhorn's Proposition 8.2 (2) identifies its
adic spectrum with $`U` by a natural homeomorphism

$$`\operatorname{Spa}(A_U, A_U^+) \simeq U.`

The map from left to right is built in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Basic`; the map in the other
direction has to _produce_ a point of an adic spectrum out of a point of $`U`, and this file is its
algebraic core, before any completion.

Mathlib's {name}`Valuation.extendToLocalization`, specialised to the away submonoid in
{module}`TauCeti.RingTheory.Valuation.ExtendToLocalization`, already extends a valuation $`v` with
$`v s \ne 0` from $`A` to a localisation $`A_s` away from $`s`. What has to be proved is that the
extension satisfies the two conditions defining a point of $`\operatorname{Spa}(A_s, A_s^+)`:

* it is *continuous* for the localisation topology of Wedhorn's Proposition and
  Definition 5.51 — {name}`TauCeti.Huber.PairOfDefinition.locTopology`; and
* it is *bounded by $`1`* on the integral closure of $`A^+[T/s]`, the plus ring that
  {name}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus` makes
  a ring of integral elements of $`A_s`.

Both use $`v t \le v s` for every numerator and $`v s \ne 0`. Continuity additionally requires $`v`
to be continuous and $`v \le 1` on the chosen ring of definition $`A_0`; sub-unitness on the plus
ring additionally requires $`v \le 1` on $`A^+`. For a point of $`\operatorname{Spa}(A, A^+)`,
continuity and the bound on $`A^+` are part of membership, while a choice $`A_0 \subseteq A^+`
supplies the remaining bound.

## Why continuity needs a bound on the ring of definition

The neighbourhoods of zero in $`A_s` are the images of the powers $`J^n` of $`J = I \cdot D`, where
$`D = A_0[t_1/s, \ldots, t_n/s]`. That is an ideal _of $`D`_, so a bound on $`v` over $`I^n` alone
says nothing about it: a general element is a $`D`-combination of images from $`I^n`, and the
$`D`-factor has to be harmless. So
{forward (full := TauCeti.Huber.PairOfDefinition.isContinuous_extendToLocalization)}`isContinuous_extendToLocalization`
asks for $`v \le 1` on $`A_0`, which together with $`v t \le v s` puts the whole of $`D` inside the
valuation ring of the extension
({forward (full := TauCeti.Huber.PairOfDefinition.extendToLocalization_le_one_of_mem_locSubring)}`PairOfDefinition.extendToLocalization_le_one_of_mem_locSubring`).

That hypothesis is *not automatic* for a continuous valuation. Give $`\mathbb{Q}` the discrete
topology: it is a Huber ring with ring of definition $`\mathbb{Q}` and ideal of definition $`0`,
every valuation on it is continuous ({name}`Valuation.isContinuous_of_discreteTopology`), and the
$`p`-adic valuation has $`v(1/p) > 1` with $`1/p` in the ring of definition.

It is *not restrictive* either, and that is what makes the results below usable rather than
conditional. A ring of integral elements $`A^+` is by definition open, so
{name (scope := "TauCeti.RingTheory.Huber.RingOfDefinition")}`TauCeti.Huber.PairOfDefinition.exists_pairOfDefinition_ringOfDefinition_le`
supplies a pair of definition with $`A_0 \subseteq A^+`; and every point of
$`\operatorname{Spa}(A, A^+)` is $`\le 1` on $`A^+`. The choice of pair of definition is free, and
this one costs nothing.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.extendToLocalization_le_one_of_mem_locSubring`: the
  extension is $`\le 1` on the candidate ring of definition $`D = A_0[T/s]` of $`A_s`.
* {forward}`TauCeti.Huber.PairOfDefinition.extendToLocalization_lt_of_mem_locIdealImage`: if $`v` is
  smaller than $`\gamma` on the image of $`I^n`, then the extension is smaller than $`\gamma` on the
  whole $`n`-th basic neighbourhood of zero in $`A_s`.
* {forward}`TauCeti.Huber.PairOfDefinition.isContinuous_extendToLocalization`: *the extension of a
  continuous valuation is continuous* for
  {name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology`.
* {forward}`TauCeti.Huber.le_one_of_mem_integralClosure_adjoin_plus`: *any valuation on $`A_s`
  bounded by $`1` on the image of $`A^+` and on the fractions $`t/s` is $`\le 1` on the plus ring of
  the localisation*, the integral closure of $`A^+[T/s]` in $`A_s`.
* {forward}`TauCeti.Huber.extendToLocalization_le_one_of_mem_integralClosure_adjoin_plus`: *the
  extension is $`\le 1` on the plus ring of the localisation*, the previous result for the extension
  of a valuation on $`A`.

The two headline results are assembled into a statement about adic spectra in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Surjective`.

## What is not proved here

Nothing about the _completed_ localisation $`A\langle T/s\rangle`. Extending a continuous valuation
from a Huber ring to its Hausdorff completion is a separate theorem, and it is not used or assumed
below; every statement here concerns $`A_s` with
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition and
  Definition 5.51 for the localisation topology, §7.3 for rational subsets, and §8.1 for the
  coordinate ring of a rational subset.

## Provenance

The mathematics is Huber's, in the form of Wedhorn's §8.1 identification of the adic spectrum of a
rational localisation with the rational subset; the Lean is written against this repository's own
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` and
{name (full := TauCeti.Huber.PairOfDefinition.locSubring)}`locSubring` API together with Mathlib's
{name}`Valuation.extendToLocalization`, and follows no existing formalisation. AINTLIB, a prior
formalisation of this material, was *not* consulted: no checkout of it was available in the
authoring environment. Nothing is ported.
-/

public section

open TauCeti.Localization

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
variable (S : Type*) [CommRing S] [Algebra A S]

namespace PairOfDefinition

variable (P : PairOfDefinition A) (T : Finset A) (s : A) [IsLocalization.Away s S]

/-- *The extension is $`\le 1` on $`D = A_0[t_1/s, \ldots, t_n/s]`.* $`D` is generated by the image
of the ring of definition together with the distinguished fractions, and the two hypotheses bound
the extension by $`1` on each family of generators; the valuation ring of the extension is a
subring, so it swallows the whole of $`D`. -/
theorem extendToLocalization_le_one_of_mem_locSubring {v : Valuation A Γ₀} (hs : v s ≠ 0)
    (hA₀ : ∀ a ∈ P.ringOfDefinition, v a ≤ 1) (hT : ∀ t ∈ T, v t ≤ v s)
    {x : S} (hx : x ∈ locSubring P T s S) :
    v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S x ≤ 1 := by
  have hle : locSubring P T s S ≤
      (v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S).integer := by
    refine (locSubring_le_iff P T s S).mpr ⟨fun a ha ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Valuation.mem_integer_iff _, Valuation.extendToLocalization_apply_map_apply]
      exact hA₀ a ha
    · exact (Valuation.mem_integer_iff _ _).mpr
        (Valuation.extendToLocalization_divBy_le_one S hs (hT t ht))
  exact (Valuation.mem_integer_iff _ _).mp (hle hx)

/-- *A bound on the {lean}`n`-th basic neighbourhood of zero in $`A_s`.* If {lean}`v` is smaller
than {lean}`γ` on the image of $`I^n`, then the extension is smaller than {lean}`γ` on the image of
$`J^n`.

The image of $`J^n` is not merely the image of $`I^n`: $`J^n` is the ideal of $`D` spanned by that
image, so its elements are $`D`-combinations. That is why the hypotheses bounding the extension on
$`D` appear here as well. -/
theorem extendToLocalization_lt_of_mem_locIdealImage {v : Valuation A Γ₀} (hs : v s ≠ 0)
    (hA₀ : ∀ a ∈ P.ringOfDefinition, v a ≤ 1) (hT : ∀ t ∈ T, v t ≤ v s)
    {γ : Γ₀} {n : ℕ} (hn : ∀ b ∈ P.idealImage n, v b < γ)
    {x : S} (hx : x ∈ locIdealImage P T s S n) :
    v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S x < γ := by
  obtain ⟨d, hd, rfl⟩ := (mem_locIdealImage_iff P T s S n).mp hx
  clear hx
  rw [locIdeal_pow_eq_span] at hd
  induction hd using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [toLocSubring_apply, Valuation.extendToLocalization_apply_map_apply]
    exact hn _ ((P.mem_idealImage n).mpr ⟨b, hb, rfl⟩)
  | zero => simpa using hn 0 (P.idealImage n).zero_mem
  | add y z _ _ hy hz => exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hy hz)
  | smul r y _ hy =>
    rw [smul_eq_mul, MulMemClass.coe_mul, Valuation.map_mul]
    have hr : v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S r ≤ 1 :=
      extendToLocalization_le_one_of_mem_locSubring S P T s hs hA₀ hT r.property
    calc _ ≤ 1 * v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S y := by gcongr
      _ < γ := by rwa [one_mul]

/-- *The extension of a continuous valuation to $`A_s` is continuous* for Wedhorn's localisation
topology, provided the valuation dominates the numerators by the denominator and is $`\le 1` on the
ring of definition. The module docstring explains why the last hypothesis is needed and why it
costs nothing. -/
theorem isContinuous_extendToLocalization [IsTopologicalRing A]
    (hden : HasDenominatorPower P T s S) {v : Valuation A Γ₀} (hv : v.IsContinuous) (hs : v s ≠ 0)
    (hA₀ : ∀ a ∈ P.ringOfDefinition, v a ≤ 1) (hT : ∀ t ∈ T, v t ≤ v s) :
    letI := locTopology P T s S hden
    (v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S).IsContinuous := by
  let _ := locTopology P T s S hden
  have _ := isTopologicalRing_locTopology P T s S hden
  rw [Valuation.isContinuous_iff_forall_ne_zero]
  intro b hb
  -- Every element of `Aₛ` is a fraction, so the value to be undercut is a ratio `v a / v y`,
  -- and Wedhorn's quantifier over the whole value group is exactly what reaches it.
  obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) b
  have hy : v (y : A) ≠ 0 := fun h ↦
    Ideal.mem_primeCompl_iff.mp (Valuation.powers_le_supp_primeCompl hs y.property)
      ((Valuation.mem_supp_iff _ _).mpr h)
  rw [Valuation.extendToLocalization_mk', ← div_eq_mul_inv] at hb ⊢
  have hnhds : {c : A | v c < v a / v (y : A)} ∈ nhds (0 : A) :=
    (hv.isOpen_lt_div a hy).mem_nhds (by simpa using pos_iff_ne_zero.mpr hb)
  obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp hnhds
  -- The sublevel set is an additive subgroup containing an open one, hence open.
  have hopen := AddSubgroup.isOpen_mono (H₁ := locIdealImage P T s S n)
    (H₂ := (v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S).ltAddSubgroupOfNeZero
      hb)
    (fun x hx ↦ (Valuation.mem_ltAddSubgroupOfNeZero hb).mpr
      (extendToLocalization_lt_of_mem_locIdealImage S P T s hs hA₀ hT (fun c hc ↦ hn hc) hx))
    (isOpen_locIdealImage P T s S hden n)
  rwa [Valuation.coe_ltAddSubgroupOfNeZero] at hopen

end PairOfDefinition

variable (T : Finset A) (s : A) [IsLocalization.Away s S]

omit [TopologicalSpace A] in
/-- *A valuation on $`A_s` that is $`\le 1` on the image of $`A^+` and on the distinguished
fractions is $`\le 1` on $`A^+[t_1/s, \ldots, t_n/s]`.*

The valuation is an arbitrary one on $`A_s`, not necessarily an extension from {lean}`A`. For the
extension of a valuation on {lean}`A`, see
{forward}`extendToLocalization_le_one_of_mem_integralClosure_adjoin_plus`. -/
theorem le_one_of_mem_adjoin_plus (Aplus : Subring A) {u : Valuation S Γ₀}
    (hplus : ∀ a ∈ Aplus, u (algebraMap A S a) ≤ 1) (hT : ∀ t ∈ T, u (divBy t s : S) ≤ 1) {x : S}
    (hx : x ∈ Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) :
    u x ≤ 1 := by
  -- the subalgebra is generated over `A⁺` by the fractions `t/s`, so the two hypotheses cover
  -- both families of generators and the remaining cases are the valuation axioms
  induction hx using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨t, rfl⟩ := hy; exact hT t t.property
  | algebraMap r => rw [IsScalarTower.algebraMap_apply ↥Aplus A S]; exact hplus _ r.property
  | add y z _ _ hy hz => exact le_trans (Valuation.map_add _ _ _) (max_le hy hz)
  | mul y z _ _ hy hz => rw [Valuation.map_mul]; exact mul_le_one hy hz

omit [TopologicalSpace A] in
/-- *A valuation on $`A_s` that is $`\le 1` on the image of $`A^+` and on the distinguished
fractions is $`\le 1` on the plus ring of the localisation* — the integral closure in $`A_s` of
$`A^+[t_1/s, \ldots, t_n/s]`, which
{name}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus` makes a
ring of integral elements of $`A_s`.

As with {name}`le_one_of_mem_adjoin_plus`, the valuation is arbitrary; the extension of a valuation
on {lean}`A` is the case {forward}`extendToLocalization_le_one_of_mem_integralClosure_adjoin_plus`
below. -/
theorem le_one_of_mem_integralClosure_adjoin_plus (Aplus : Subring A) {u : Valuation S Γ₀}
    (hplus : ∀ a ∈ Aplus, u (algebraMap A S a) ≤ 1) (hT : ∀ t ∈ T, u (divBy t s : S) ≤ 1) {x : S}
    (hx : x ∈ integralClosure
      ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S) :
    u x ≤ 1 :=
  -- the integral closure costs nothing: `Valuation.integer.isIntegrallyClosedIn` makes the
  -- valuation ring integrally closed in `Aₛ`, so a bound on the generating subalgebra is
  -- already a bound on its closure
  (Subring.integralClosure_le_iff (T := u.integer)).mpr
    (fun r ↦ le_one_of_mem_adjoin_plus S T s Aplus hplus hT r.property) hx

omit [TopologicalSpace A] in
/-- *The extension is $`\le 1` on the plus ring of the localisation* — the integral closure in
$`A_s` of $`A^+[t_1/s, \ldots, t_n/s]`, which
{name}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus` makes a
ring of integral elements of $`A_s`.

This is {name}`le_one_of_mem_integralClosure_adjoin_plus` for the extension of a valuation on
{lean}`A`. -/
theorem extendToLocalization_le_one_of_mem_integralClosure_adjoin_plus (Aplus : Subring A)
    {v : Valuation A Γ₀} (hs : v s ≠ 0) (hplus : ∀ a ∈ Aplus, v a ≤ 1) (hT : ∀ t ∈ T, v t ≤ v s)
    {x : S} (hx : x ∈ (integralClosure
      ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring) :
    v.extendToLocalization (Valuation.powers_le_supp_primeCompl hs) S x ≤ 1 :=
  -- the two hypotheses of the general form: the extension is `≤ 1` on the image of `A⁺` because
  -- `v` is, and on `t/s` because `v t ≤ v s`
  le_one_of_mem_integralClosure_adjoin_plus S T s Aplus
    (fun a ha ↦ by rw [Valuation.extendToLocalization_apply_map_apply]; exact hplus a ha)
    (fun t ht ↦ Valuation.extendToLocalization_divBy_le_one S hs (hT t ht))
    (Subalgebra.mem_toSubring.mp hx)

end TauCeti.Huber

end
