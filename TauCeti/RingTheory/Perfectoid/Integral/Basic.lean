/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Principal
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
public import TauCeti.RingTheory.Perfect.Basic
public import TauCeti.RingTheory.Perfectoid.FontaineTheta
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral perfectoid rings

Fix a prime $`p`. A commutative ring $`A` is _integral perfectoid_ (Bhatt–Morrow–Scholze,
_Integral p-adic Hodge theory_, Definition 3.5) if

* some $`\pi \in A` with $`\pi^p \mid p` makes $`A` $`\pi`-adically complete and separated;
* Frobenius $`A / p \to A / p`, $`x \mapsto x^p`, is surjective; and
* the kernel of Fontaine's map $`\theta : W(A^\flat) \to A` is principal, where
  $`A^\flat = \lim_{x \mapsto x^p} A / p` is the tilt (Mathlib's {name}`PreTilt` and
  {name}`WittVector.fontaineTheta`).

This is the integral counterpart of a perfectoid Tate ring: no topology is given, and the definition
does not depend on a choice of $`\pi`. Integral perfectoid rings may have $`p`-torsion and need not
be domains. Perfect rings of characteristic $`p` are examples, with $`\pi = 0`
({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.of_perfectRing)}`of_perfectRing`).

Mathlib's {name}`PreTilt` and {name (full := WittVector.fontaineTheta)}`fontaineTheta` need $`p` to
be a nonunit, as an instance argument. The completeness clause makes $`A` $`p`-adically complete,
since $`\pi \mid p`, and then $`p` lies in the Jacobson radical; so $`p` is a nonunit unless $`A` is
the zero ring. The kernel clause is therefore stated for every proof that $`p` is a nonunit, which
makes it vacuous for the zero ring, where the unique map to $`A` has principal kernel anyway.

In characteristic $`p` the integral perfectoid rings are exactly the perfect rings. A principal
Fontaine kernel already makes the zeroth tilt coordinate $`A^\flat \to A / p = A` injective
({name}`PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta`), and surjectivity of
Frobenius makes it bijective, so $`A` is reduced with surjective Frobenius.

## Main definitions

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid` $`p` $`A`: $`A` is an integral perfectoid ring.

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_span_natCast`: an integral
  perfectoid ring is $`p`-adically complete and separated.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.not_isUnit_natCast`: in a nonzero integral
  perfectoid ring, $`p` is not a unit.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta`: the kernel of
  Mathlib's Fontaine map is principal.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta`: Fontaine's map
  $`\theta : W(A^\flat) \to A` is surjective.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.coeff_surjective`: every coordinate
  $`A^\flat \to A / p` of the tilt is surjective.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_natCast_dvd_sub_untilt`: every element is
  a sharp modulo $`p`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_natCast_dvd_sub_pow`: every element is a
  $`p`-th power modulo $`p`.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.frobeniusModPow_surjective`: for every $`\pi`
  with $`\pi^p \mid p`, Frobenius $`A / \pi \to A / \pi^p` is surjective.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt`: for every $`\pi` with
  $`\pi^p \mid p` and $`A` being $`\pi`-adically complete (an instance of {name}`IsAdicComplete` for
  the ideal $`(\pi)`), $`\pi` is associated to $`\varpi^\sharp` for some $`\varpi` in
  {name}`PreTilt` $`A` $`p` with $`\pi p \mid \pi - \varpi^\sharp` (Bhatt–Morrow–Scholze, Lemma
  3.9).
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow`: if $`A` is
  $`\pi`-adically complete for a nonzerodivisor $`\pi` with $`\pi^p \mid p` and bijective relative
  Frobenius $`A / (\pi) \to A / (\pi^p)`, then $`A` is integral perfectoid (Bhatt–Morrow–Scholze,
  Lemma 3.10(ii)).
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_perfectRing`: a perfect ring of
  characteristic $`p` is integral perfectoid; the kernel of $`\theta` is $`(p)`
  ({name}`WittVector.ker_fontaineTheta_eq_span_p`).
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.perfectRing`,
  {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_iff_perfectRing`: conversely, a ring of
  characteristic $`p` is integral perfectoid only if it is perfect (Bhatt–Morrow–Scholze, Example
  3.15).
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_subsingleton`: so is the zero ring.
* {forward}`TauCeti.Perfectoid.isIntegralPerfectoid_iff_perfectRing_of_natCast_eq_zero`: more
  generally, a ring in which $`p` vanishes, such as the zero ring, is integral perfectoid exactly
  when its $`p`-th power map is bijective; such a ring is reduced
  ({forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.isReduced_of_natCast_eq_zero`).

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral p-adic Hodge theory_, §3.2, Definition 3.5,
  Lemmas 3.9–3.10 and Example 3.15.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

/-- A commutative ring {lean}`A` is _integral perfectoid_ if some $`\pi` with $`\pi^p \mid p` makes
{lean}`A` $`\pi`-adically complete and separated, Frobenius on $`A / p` is surjective, and the
kernel of Fontaine's map $`\theta : W(A^\flat) \to A` is principal (Bhatt–Morrow–Scholze, _Integral
p-adic Hodge theory_, Definition 3.5). Mathlib's $`\theta` is only defined when {lean}`p` is a
nonunit and {lean}`A` is {lean}`p`-adically complete, so the kernel condition is stated for every
proof of these two facts; the second always follows from the first clause
({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.isAdicComplete_span_natCast)}`isAdicComplete_span_natCast`),
and the first fails only for the zero ring
({forward (full := TauCeti.Perfectoid.IsIntegralPerfectoid.not_isUnit_natCast)}`not_isUnit_natCast`).
-/
class IsIntegralPerfectoid : Prop where
  /-- Some $`\pi` with $`\pi^p \mid p` makes {lean}`A` $`\pi`-adically complete and separated. -/
  exists_adic_element : ∃ π : A, π ^ p ∣ (p : A) ∧ IsAdicComplete (span {π}) A
  /-- Frobenius on $`A / p` is surjective. -/
  frobenius_surjective : Function.Surjective fun x : ModP A p ↦ x ^ p
  /-- The kernel of Fontaine's map $`\theta : W(A^\flat) \to A` is principal. -/
  theta_kernel_principal : ∀ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (span {(p : A)}) A),
    letI : Fact (¬IsUnit (p : A)) := ⟨hp⟩
    letI := hc
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal

namespace IsIntegralPerfectoid

section Basic

variable {p A} [IsIntegralPerfectoid p A]

/-- An integral perfectoid ring is {lean}`p`-adically complete and separated: it is complete for
some $`\pi` with $`\pi^p \mid p`, and $`\pi \mid p`. -/
instance isAdicComplete_span_natCast : IsAdicComplete (span {(p : A)}) A := by
  obtain ⟨π, hπ, hc⟩ := exists_adic_element (p := p) (A := A)
  exact .span_singleton_of_dvd ((dvd_pow_self π (Fact.out : p.Prime).ne_zero).trans hπ)

/-- In a nonzero integral perfectoid ring, {lean}`p` is not a unit: by completeness, {lean}`p` lies
in the Jacobson radical. This supplies the standing hypothesis of Mathlib's {name}`PreTilt` and
{name}`WittVector.fontaineTheta`. -/
theorem not_isUnit_natCast [Nontrivial A] : ¬IsUnit (p : A) :=
  IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : A))

/-- The kernel of Fontaine's map $`\theta : W(A^\flat) \to A` of an integral perfectoid ring is
principal. -/
theorem isPrincipal_ker_fontaineTheta [Fact ¬IsUnit (p : A)] :
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal :=
  theta_kernel_principal Fact.out inferInstance

/-- In an integral perfectoid ring, every element is a {lean}`p`-th power modulo {lean}`p`. -/
theorem exists_natCast_dvd_sub_pow (x : A) : ∃ y, (p : A) ∣ x - y ^ p := by
  obtain ⟨y, hy⟩ := frobenius_surjective (p := p) (Ideal.Quotient.mk (span {(p : A)}) x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]
  exact hy.symm

/-- Fontaine's map $`\theta : W(A^\flat) \to A` of an integral perfectoid ring is surjective. -/
theorem surjective_fontaineTheta [Fact ¬IsUnit (p : A)] :
    Function.Surjective (WittVector.fontaineTheta A p) :=
  _root_.surjective_fontaineTheta ((surjective_frobenius_modP_iff A).mpr exists_natCast_dvd_sub_pow)

/-- Every coordinate $`A^\flat \to A / p` of the tilt of an integral perfectoid ring is surjective.
-/
theorem coeff_surjective [Fact ¬IsUnit (p : A)] (n : ℕ) :
    Function.Surjective (PreTilt.coeff (O := A) (p := p) n) :=
  Perfection.coeff_surjective ((surjective_frobenius_modP_iff A).mpr exists_natCast_dvd_sub_pow) n

/-- In an integral perfectoid ring, every element is a sharp modulo {lean}`p`: for every $`a \in A`
there is $`b \in A^\flat` with $`a \equiv b^\sharp` modulo {lean}`p`. -/
theorem exists_natCast_dvd_sub_untilt [Fact ¬IsUnit (p : A)] (a : A) :
    ∃ b : PreTilt A p, (p : A) ∣ a - b.untilt := by
  obtain ⟨b, hb⟩ := coeff_surjective (p := p) 0 (Ideal.Quotient.mk (span {(p : A)}) a)
  refine ⟨b, ?_⟩
  rw [← mem_span_singleton, ← Ideal.Quotient.eq, PreTilt.mk_untilt_eq_coeff_zero]
  exact hb.symm

/-- In an integral perfectoid ring, Frobenius $`A / \pi \to A / \pi^p` is surjective for every
{lean}`π` with $`\pi^p \mid p`, with no completeness assumption on {lean}`π`. This is the
surjectivity half of Bhatt–Morrow–Scholze, _Integral p-adic Hodge theory_, Lemma 3.10(i). -/
theorem frobeniusModPow_surjective {π : A} (h : π ^ p ∣ (p : A)) :
    Function.Surjective (frobeniusModPow p h) :=
  (frobeniusModPow_surjective_iff h).mpr fun x ↦
    (exists_natCast_dvd_sub_pow x).imp fun _ ↦ h.trans

/-- *Existence of compatible {lean}`p`-power roots up to a unit* (Bhatt–Morrow–Scholze, *Integral
{lean}`p`-adic Hodge theory*, Lemma 3.9). If an integral perfectoid ring {lean}`A` is
{lean}`π`-adically complete for an element {lean}`π` with $`\pi^p \mid p`, then some $`\varpi` in
{name}`PreTilt` $`A` $`p` satisfies $`\pi p \mid \pi - \varpi^\sharp` and
{lean}`π` is {name}`Associated` to $`\varpi^\sharp`.
-/
theorem exists_associated_untilt [Fact ¬IsUnit (p : A)] {π : A} (hdvd : π ^ p ∣ (p : A))
    [IsAdicComplete (span {π}) A] :
    ∃ ϖ : PreTilt A p, π * (p : A) ∣ π - ϖ.untilt ∧ Associated π ϖ.untilt :=
  PreTilt.exists_associated_untilt hdvd
    ((frobeniusModPow_surjective_iff hdvd).mp (frobeniusModPow_surjective hdvd))

end Basic

/-- *Perfect rings of characteristic {lean}`p` are integral perfectoid*, with $`\pi = 0`: the ring
is $`0`-adically complete, Frobenius is bijective, and the kernel of $`\theta` is $`(p)`
({name}`WittVector.ker_fontaineTheta_eq_span_p`). -/
instance of_perfectRing [CharP A p] [PerfectRing A p] : IsIntegralPerfectoid p A where
  exists_adic_element := ⟨0, by simp, inferInstance⟩
  frobenius_surjective x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk _ ((frobeniusEquiv A p).symm x), ?_⟩
    dsimp only
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
  theta_kernel_principal hp hc := by
    let : Fact (¬IsUnit (p : A)) := ⟨hp⟩
    have := isReduced_of_perfectRing A p
    exact ⟨⟨p, WittVector.ker_fontaineTheta_eq_span_p⟩⟩

variable {p A} in
/-- *Integral perfectoid rings of characteristic {lean}`p` are perfect* (Bhatt–Morrow–Scholze,
_Integral {lean}`p`-adic Hodge theory_, Example 3.15). -/
theorem perfectRing [CharP A p] [IsIntegralPerfectoid p A] : PerfectRing A p := by
  -- The principal Fontaine kernel makes the zeroth tilt coordinate `A♭ → A ⧸ p = A` injective,
  -- and surjectivity of Frobenius makes it surjective, so `A` is reduced like the perfect `A♭`.
  have hp := (Fact.out : p.Prime)
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one hp.ne_one
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  -- the zeroth tilt coordinate is bijective, and reduction modulo `p = 0` is injective
  have hinj := PreTilt.coeff_zero_injective_of_isPrincipal_ker_fontaineTheta
    (isPrincipal_ker_fontaineTheta (p := p) (A := A))
  have hsurj := coeff_surjective (p := p) (A := A) 0
  have := isReduced_of_perfectRing (PreTilt A p) p
  let e := RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
  have : IsReduced A := isReduced_of_injective
    ((e.symm : ModP A p →+* PreTilt A p).comp (Ideal.Quotient.mk _))
    (e.symm.injective.comp (ModP.mk_bijective (CharP.cast_eq_zero A p)).1)
  refine PerfectRing.ofSurjective A p fun x ↦ ?_
  obtain ⟨y, hy⟩ := exists_natCast_dvd_sub_pow (p := p) x
  rw [CharP.cast_eq_zero, zero_dvd_iff, sub_eq_zero] at hy
  exact ⟨y, by rw [frobenius_def, hy]⟩

variable {p A} in
/-- *The characteristic {lean}`p` dictionary.* A ring of characteristic {lean}`p` is integral
perfectoid exactly when it is perfect. -/
theorem _root_.TauCeti.Perfectoid.isIntegralPerfectoid_iff_perfectRing [CharP A p] :
    IsIntegralPerfectoid p A ↔ PerfectRing A p :=
  ⟨fun _ ↦ perfectRing, fun _ ↦ of_perfectRing p A⟩

/-- The zero ring is integral perfectoid. -/
theorem of_subsingleton [Subsingleton A] : IsIntegralPerfectoid p A where
  exists_adic_element := ⟨0, ⟨0, Subsingleton.elim _ _⟩, inferInstance⟩
  frobenius_surjective x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    dsimp only
    rw [← map_pow, Subsingleton.elim (x ^ p) x]
  theta_kernel_principal hp := (hp (isUnit_of_subsingleton _)).elim

variable {p A} in
/-- *The characteristic {lean}`p` dictionary, including the zero ring.* A ring in which {lean}`p`
vanishes is integral perfectoid exactly when its {lean}`p`-th power map is bijective. Unlike
{name}`isIntegralPerfectoid_iff_perfectRing`, this applies to the zero ring, which does not have
characteristic {lean}`p`, and so to every quotient of a ring of characteristic {lean}`p`. -/
theorem _root_.TauCeti.Perfectoid.isIntegralPerfectoid_iff_perfectRing_of_natCast_eq_zero
    (h : (p : A) = 0) : IsIntegralPerfectoid p A ↔ PerfectRing A p := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ ↦ ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩⟩,
      fun _ ↦ of_subsingleton p A⟩
  · have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    exact isIntegralPerfectoid_iff_perfectRing

variable {p A} in
/-- An integral perfectoid ring in which {lean}`p` vanishes is reduced. -/
theorem isReduced_of_natCast_eq_zero [IsIntegralPerfectoid p A] (h : (p : A) = 0) :
    IsReduced A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · infer_instance
  · have := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    have := perfectRing (p := p) (A := A)
    exact isReduced_of_perfectRing A p

variable {p A} in
/-- *Relative Frobenius criterion for integral perfectoid rings* (Bhatt–Morrow–Scholze, _Integral
{lean}`p`-adic Hodge theory_, Lemma 3.10(ii)). Let {lean}`A` be {lean}`π`-adically complete for a
nonzerodivisor {lean}`π` with $`\pi^p \mid p`. If relative Frobenius $`A / (\pi) \to A / (\pi^p)` is
bijective, then {lean}`A` is an integral perfectoid ring. -/
theorem of_bijective_frobeniusModPow {π : A} {hdvd : π ^ p ∣ (p : A)}
    [IsAdicComplete (span {π}) A] (hreg : π ∈ A⁰)
    (hbij : Function.Bijective (frobeniusModPow p hdvd)) : IsIntegralPerfectoid p A where
  exists_adic_element := ⟨π, hdvd, inferInstance⟩
  frobenius_surjective := surjective_pow_modP_of_frobeniusModPow_surjective hbij.2
  theta_kernel_principal hp hc := by
    let : Fact (¬IsUnit (p : A)) := ⟨hp⟩
    obtain ⟨ξ, -, -, hker⟩ :=
      WittVector.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta hreg hbij
    exact ⟨⟨ξ, hker⟩⟩

end IsIntegralPerfectoid

end TauCeti.Perfectoid
