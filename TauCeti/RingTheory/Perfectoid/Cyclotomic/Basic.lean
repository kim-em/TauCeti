/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.Cyclotomic
import TauCeti.RingTheory.Perfection
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic generator of the kernel of Fontaine's map

Let $`A` be a $`p`-adically complete ring with tilt $`A^\flat`, which is {name}`PreTilt` of $`A` and
$`p`, let $`\varepsilon \in A^\flat`, and let $`\zeta = (\varepsilon^{1 / p})^\sharp \in A` be the
untilt of its $`p`-th root. Suppose that $`1 + \zeta + \cdots + \zeta^{p - 1} = 0`; this holds
whenever $`\zeta` is a primitive $`p`-th root of unity
({name (scope := "Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots")}`IsPrimitiveRoot.geom_sum_eq_zero`).
In the main example $`A = O_C` is the ring of integers of a complete algebraically closed extension
$`C` of $`\mathbb{Q}_p` and $`\varepsilon = (1, \zeta_p, \zeta_{p^2}, \ldots)`.

Then $`\varepsilon^\sharp = \zeta^p = 1`, so Fontaine's map $`\theta : W(A^\flat) \to A` sends the
cyclotomic period elements $`\mu = [\varepsilon] - 1`, $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j`
and $`\xi' = \varphi(\xi)` ({name}`TauCeti.WittVector.cyclotomicMu`,
{name}`TauCeti.WittVector.cyclotomicXi`, {name}`TauCeti.WittVector.cyclotomicXiTilde`) to $`0`, $`0`
and $`p`. Moreover $`\varepsilon - 1` lies in the Jacobson radical of $`A^\flat`, because its zeroth
coordinate in $`A / p` vanishes, so $`\xi` is distinguished. When $`A` is integral perfectoid, for
instance in the regular $`\pi`-adic sense of
{name}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow` or when $`A` is a ring
of integral elements of a perfectoid Tate ring, a distinguished element of $`\ker \theta` generates
it (by
{name}`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`), so

* $`\ker \theta = (\xi)`, and
* $`\ker \theta' = (\xi')`, where $`\theta' = \theta \circ \varphi^{-1}` is the Frobenius-shifted
  Fontaine map ({name}`TauCeti.WittVector.fontaineThetaShifted` applied to $`A`, $`p` and $`1`).

The shifted map sends $`\mu` to $`\zeta - 1` rather than to $`0`, and $`\xi'` to $`0` rather than to
$`p`.

## Main results

* {forward}`TauCeti.WittVector.fontaineTheta_cyclotomicMu_eq_zero`,
  {forward}`TauCeti.WittVector.fontaineTheta_cyclotomicXiTilde_eq_natCast`: $`\theta(\mu) = 0` and
  $`\theta(\xi') = p`.
* {forward}`TauCeti.WittVector.fontaineThetaShifted_one_cyclotomicMu`,
  {forward}`TauCeti.WittVector.fontaineThetaShifted_one_cyclotomicXiTilde`:
  $`\theta'(\mu) = \zeta - 1` and $`\theta'(\xi') = \sum_{j < p} \zeta^j`.
* {forward}`TauCeti.WittVector.isDistinguished_cyclotomicXi_of_untilt_eq_one`: $`\xi` is
  distinguished.
* {forward}`TauCeti.WittVector.ker_fontaineTheta_eq_span_cyclotomicXi`,
  {forward}`TauCeti.WittVector.ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde`:
  $`\ker \theta = (\xi)` and $`\ker \theta' = (\xi')` in the regular $`\pi`-adic setting.
* {forward}`TauCeti.Huber.IsRingOfIntegralElements.ker_fontaineTheta_eq_span_cyclotomicXi` and
  {forward}`TauCeti.Huber.IsRingOfIntegralElements.ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde`
  in the same namespace: the same for a ring of integral elements of a perfectoid Tate ring, such as
  $`O_C`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Example 3.16 and
  Proposition 3.17.
-/

public section

open Ideal _root_.WittVector
open scoped nonZeroDivisors

namespace TauCeti.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p

/-- Fontaine's map sends $`\mu = [\varepsilon] - 1` to $`\varepsilon^\sharp - 1`. -/
@[simp]
theorem fontaineTheta_cyclotomicMu (ε : A♭) :
    fontaineTheta A p (cyclotomicMu p ε) = ε.untilt - 1 := by
  simp [cyclotomicMu_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` to $`\sum_{j < p} \zeta^j`,
where $`\zeta = (\varepsilon^{1 / p})^\sharp`. -/
@[simp]
theorem fontaineTheta_cyclotomicXi (ε : A♭) :
    fontaineTheta A p (cyclotomicXi p ε) =
      ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j := by
  simp [cyclotomicXi_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends $`\xi' = \sum_{j < p} [\varepsilon]^j` to
$`\sum_{j < p} (\varepsilon^\sharp)^j`. -/
@[simp]
theorem fontaineTheta_cyclotomicXiTilde (ε : A♭) :
    fontaineTheta A p (cyclotomicXiTilde p ε) = ∑ j ∈ Finset.range p, ε.untilt ^ j := by
  simp [cyclotomicXiTilde_eq_sum, fontaineTheta_teichmuller]

/-- The Frobenius-shifted Fontaine map sends $`\mu = [\varepsilon] - 1` to $`\zeta - 1`, where
$`\zeta = (\varepsilon^{1 / p})^\sharp`. -/
@[simp]
theorem fontaineThetaShifted_one_cyclotomicMu (ε : A♭) :
    fontaineThetaShifted A p 1 (cyclotomicMu p ε) =
      ((_root_.frobeniusEquiv A♭ p).symm ε).untilt - 1 := by
  simp [cyclotomicMu_def]

/-- The Frobenius-shifted Fontaine map sends $`\xi' = \varphi(\xi)` to $`\sum_{j < p} \zeta^j`,
where $`\zeta = (\varepsilon^{1 / p})^\sharp`. -/
@[simp]
theorem fontaineThetaShifted_one_cyclotomicXiTilde (ε : A♭) :
    fontaineThetaShifted A p 1 (cyclotomicXiTilde p ε) =
      ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j := by
  rw [← frobenius_cyclotomicXi, fontaineThetaShifted_one_frobenius, fontaineTheta_cyclotomicXi]

/-- If $`\varepsilon^\sharp = 1`, then Fontaine's map kills $`\mu = [\varepsilon] - 1`. -/
theorem fontaineTheta_cyclotomicMu_eq_zero {ε : A♭} (hε : ε.untilt = 1) :
    fontaineTheta A p (cyclotomicMu p ε) = 0 := by
  rw [fontaineTheta_cyclotomicMu, hε, sub_self]

/-- If $`\varepsilon^\sharp = 1`, then Fontaine's map sends $`\xi' = \varphi(\xi)` to {lean}`p`. -/
theorem fontaineTheta_cyclotomicXiTilde_eq_natCast {ε : A♭} (hε : ε.untilt = 1) :
    fontaineTheta A p (cyclotomicXiTilde p ε) = p := by
  simp [hε]

/-- *$`\xi` is distinguished* (Bhatt–Morrow–Scholze, Example 3.16). If $`\varepsilon^\sharp = 1`,
then the zeroth coordinate of $`\varepsilon - 1` in $`A / p` vanishes; hence $`\varepsilon - 1` lies
in the Jacobson radical of $`A^\flat` and $`\xi` is distinguished. -/
theorem isDistinguished_cyclotomicXi_of_untilt_eq_one {ε : A♭} (hε : ε.untilt = 1) :
    (cyclotomicXi p ε).IsDistinguished := by
  refine isDistinguished_cyclotomicXi p (RingHom.ker_le_jacobson_of_isLocalHom (PreTilt.coeff 0) ?_)
  rw [RingHom.mem_ker, map_sub, map_one, ← PreTilt.mk_untilt_eq_coeff_zero, hε, map_one, sub_self]

/-- If $`\zeta = (\varepsilon^{1 / p})^\sharp` satisfies $`\sum_{j < p} \zeta^j = 0`, then $`\xi`
lies in the kernel of Fontaine's map. -/
theorem cyclotomicXi_mem_ker_fontaineTheta {ε : A♭}
    (hε : ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j = 0) :
    cyclotomicXi p ε ∈ RingHom.ker (fontaineTheta A p) := by
  rw [RingHom.mem_ker, fontaineTheta_cyclotomicXi, hε]

/-- *The cyclotomic generator of $`\ker \theta`* (Bhatt–Morrow–Scholze, Example 3.16 and Proposition
3.17). Let {lean}`A` be {lean}`π`-adically complete for a nonzerodivisor {lean}`π` with
$`\pi^p \mid p` and bijective relative Frobenius $`A / (\pi) \to A / (\pi^p)`, and let
$`\varepsilon \in A^\flat` be such that $`\zeta = (\varepsilon^{1 / p})^\sharp` satisfies
$`\sum_{j < p} \zeta^j = 0` (for instance, $`\zeta` is a primitive {lean}`p`-th root of unity). Then
the kernel of Fontaine's map $`\theta : W(A^\flat) \to A` is generated by
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j`. -/
theorem ker_fontaineTheta_eq_span_cyclotomicXi {π : A} {hdvd : π ^ p ∣ (p : A)}
    [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) {ε : A♭}
    (hε : ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineTheta A p) = span {cyclotomicXi p ε} := by
  have := Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow hreg hbij
  exact (Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished
    (cyclotomicXi_mem_ker_fontaineTheta hε)).mpr
    (isDistinguished_cyclotomicXi_of_untilt_eq_one (PreTilt.untilt_eq_one_of_geom_sum_eq_zero hε))

/-- *The cyclotomic generator of the kernel of $`\theta'`.* Under the hypotheses of
{name}`ker_fontaineTheta_eq_span_cyclotomicXi`, the kernel of the Frobenius-shifted Fontaine map
$`\theta' = \theta \circ \varphi^{-1} : W(A^\flat) \to A` is generated by
$`\xi' = \varphi(\xi) = \sum_{j < p} [\varepsilon]^j`. -/
theorem ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde {π : A}
    {hdvd : π ^ p ∣ (p : A)} [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (TauCeti.frobeniusModPow p hdvd)) {ε : A♭}
    (hε : ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineThetaShifted A p 1) = span {cyclotomicXiTilde p ε} := by
  rw [← frobenius_cyclotomicXi]
  exact ker_fontaineThetaShifted_one_eq_span_frobenius
    (ker_fontaineTheta_eq_span_cyclotomicXi hreg hbij hε)

end TauCeti.WittVector

namespace TauCeti.Huber.IsRingOfIntegralElements

open TauCeti.Perfectoid TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
  [IsPerfectoidTateRing p R] {Rplus : Subring R} [Fact ¬IsUnit (p : Rplus)]
  [IsAdicComplete (span {(p : Rplus)}) Rplus]

/-- *The cyclotomic generator of $`\ker \theta` for a perfectoid Tate ring* (Bhatt–Morrow–Scholze,
Example 3.16 and Proposition 3.17). Let $`R^+` be a ring of integral elements of a perfectoid Tate
ring, for instance $`O_C` for a complete algebraically closed extension $`C` of $`\mathbb{Q}_p`, and
let $`\varepsilon \in R^{+\flat}` be such that $`\zeta = (\varepsilon^{1 / p})^\sharp` satisfies
$`\sum_{j < p} \zeta^j = 0`. Then the kernel of Fontaine's map $`\theta : W(R^{+\flat}) \to R^+` is
generated by $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j`. -/
theorem ker_fontaineTheta_eq_span_cyclotomicXi (hplus : IsRingOfIntegralElements Rplus)
    {ε : PreTilt Rplus p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt Rplus p) p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineTheta Rplus p) = span {cyclotomicXi p ε} :=
  (hplus.ker_fontaineTheta_eq_span_iff_isDistinguished (cyclotomicXi_mem_ker_fontaineTheta hε)).mpr
    (isDistinguished_cyclotomicXi_of_untilt_eq_one (PreTilt.untilt_eq_one_of_geom_sum_eq_zero hε))

/-- *The cyclotomic generator of the kernel of $`\theta'` for a perfectoid Tate ring.* Under the
hypotheses of {name}`ker_fontaineTheta_eq_span_cyclotomicXi`, the kernel of the Frobenius-shifted
Fontaine map $`\theta' = \theta \circ \varphi^{-1} : W(R^{+\flat}) \to R^+` is generated by
$`\xi' = \varphi(\xi) = \sum_{j < p} [\varepsilon]^j`. -/
theorem ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde
    (hplus : IsRingOfIntegralElements Rplus) {ε : PreTilt Rplus p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt Rplus p) p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineThetaShifted Rplus p 1) = span {cyclotomicXiTilde p ε} := by
  rw [← frobenius_cyclotomicXi]
  exact ker_fontaineThetaShifted_one_eq_span_frobenius
    (hplus.ker_fontaineTheta_eq_span_cyclotomicXi hε)

end TauCeti.Huber.IsRingOfIntegralElements
