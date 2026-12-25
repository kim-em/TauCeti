/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Frobenius.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius congruence for conjugation-corrected letter maps

Let $`S` be a ring essentially of finite type over $`\mathbb{Z}` with an arithmetic Frobenius
$`\varphi` at a prime $`Q` that lies over a rational prime $`p` and is unramified over
$`\mathbb{Z}`, and let $`c` be an involution of $`S` commuting with $`\varphi^e`. A _letter map_ is
a ring map $`u` from $`S` to $`R`. In a signed Frobenius orbit, the step from one letter map to the
next applies $`\varphi^e` and then $`c`: the next letter map is $`u \circ \varphi^e \circ c`.

Two consecutive letter maps need not extend to the same localization $`S_Q`. Correct them by
opposite choices of conjugation, that is, precompose one of them with $`c`. If the corrected maps
$`f` and $`g` extend to $`S_Q`, then $`g = f \circ (\text{local lift of } \varphi)^e`, so
$`g(y) \equiv f(y)^{p^e}` modulo $`p`, by
{name}`AlgHom.IsArithFrobAt.natCast_dvd_localize_pow_sub_pow`. The congruence holds modulo the
rational prime $`p` in the target, not only modulo its maximal ideal. This is the congruence
required between consecutive letters of a
{name (scope := "TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic")}`TauCeti.FrobeniusCycle`.

## Main results

* {forward}`TauCeti.FrobeniusCycle.natCast_dvd_sub_pow_of_isArithFrobAt`: the corrected letter maps
  $`f`, $`g` satisfy $`p \mid g y - f y^{p^e}` for every $`y : S_Q`.

## References

* The signed step and the conjugation correction follow the source's lemma on divisibility of a
  letter embedding minus a power in
  [grh/src/New/UpperBound/Divisibility/MarkOperator.lean][MarkOperator] of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache
  2.0, Copyright 2026 Anthropic, PBC).

[MarkOperator]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/MarkOperator.lean
-/

public section

namespace TauCeti.FrobeniusCycle

/-- Let {lean}`Q` be a prime of {lean}`S`, essentially of finite type over $`\mathbb{Z}`, lying over
{lean}`p` and unramified over $`\mathbb{Z}`, let {lean}`φ` be an arithmetic Frobenius at {lean}`Q`,
and let {lean}`c` be an involution of {lean}`S` commuting with $`\varphi^e`. Suppose consecutive
letter maps are {lean}`u` and $`u \circ \varphi^e \circ c`, and that {lean}`f` and {lean}`g` on
$`S_Q` extend them corrected by opposite conjugation choices ({lean}`b` records which one is
corrected). Then {lean}`g y` is congruent to {lean}`f y ^ p ^ e` modulo {lean}`p` for every
$`y : S_Q`. The letter maps themselves need not extend to $`S_Q`. -/
theorem natCast_dvd_sub_pow_of_isArithFrobAt {S R : Type*} [CommRing S] [CommRing R]
    [Algebra.EssFiniteType ℤ S] {Q : Ideal S} [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ Q]
    {p e : ℕ} [Q.LiesOver (Ideal.span {(p : ℤ)})] {φ : S →ₐ[ℤ] S} (hφ : φ.IsArithFrobAt Q)
    {c : S →ₐ[ℤ] S} (hc : c * c = 1) (hcomm : Commute c (φ ^ e))
    (u : S →+* R) (f g : Localization.AtPrime Q →+* R) (b : Bool)
    (hf : ∀ x, f (algebraMap S (Localization.AtPrime Q) x) = u (if b then c x else x))
    (hg : ∀ x, g (algebraMap S (Localization.AtPrime Q) x) =
      u ((φ ^ e) (c (if b then x else c x)))) (y : Localization.AtPrime Q) :
    (p : R) ∣ g y - f y ^ p ^ e := by
  have hinvol (x : S) : c (c x) = x := congrArg (fun k : S →ₐ[ℤ] S ↦ k x) hc
  have hmove (x : S) : c ((φ ^ e) x) = (φ ^ e) (c x) :=
    congrArg (fun k : S →ₐ[ℤ] S ↦ k x) hcomm.eq
  have hlocal : g = f.comp ↑(hφ.localize ^ e) := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hφ.localize_pow_algebraMap, hf, hg]
    cases b
    · simp only [Bool.false_eq_true, ite_false, hinvol]
    · simp only [ite_true, hmove]
  rw [hlocal, RingHom.comp_apply, AlgHom.coe_toRingHom]
  exact hφ.natCast_dvd_localize_pow_sub_pow f e y

end TauCeti.FrobeniusCycle
