/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Flat.IntegrallyClosed
public import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
public import TauCeti.RingTheory.Localization.LocalizationLocalization
public import TauCeti.RingTheory.Localization.Normal
public import TauCeti.RingTheory.Smooth.IntegralClosure
public import TauCeti.RingTheory.Unramified.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Normality along étale homomorphisms

For an étale homomorphism of local rings $`A \to B`, that is, $`B` is the localization at a prime of
an étale $`A`-algebra and $`A \to B` is local, $`A` is a normal domain (a domain that is integrally
closed) if and only if $`B` is (Stacks, Proposition 41.19.7 (025P)).

The statements need no Noetherian, depth or dimension hypotheses.

## Main results

* {forward}`TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed` and
  {forward (full := TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed)}`isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`:
  the local rings of an étale algebra over an integrally closed domain are integrally closed
  domains. The algebra is integrally closed in its generic fibre, a reduced Artinian ring, so this
  is a case of {name}`IsIntegrallyClosedIn.isDomain_localization_atPrime`.
* {forward}`TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_localization_under` and
  {forward_lean (ns := TauCeti.Algebra.Etale)}`isIntegrallyClosed_localization_atPrime_of_localization_under`:
  for $`A \to S` étale and a prime $`q` of $`S` over $`p`, if $`A_p` is an integrally closed domain
  then so is $`S_q`.
* {forward}`TauCeti.Algebra.IsEtaleAt.isDomain_localization_atPrime_of_localization_under` and
  {forward_lean (ns := TauCeti.Algebra.Etale)}`isIntegrallyClosed_localization_atPrime_of_localization_under`:
  the same when $`S` is only finitely presented and étale at $`q`, since then some $`S_f` with
  $`f \notin q` is étale.
* {forward}`TauCeti.Algebra.Etale.isIntegrallyClosed`: an étale domain over an integrally closed
  domain is integrally closed.
* {forward}`TauCeti.Algebra.isNormalDomain_iff_of_etale`: Stacks 025P; normality is expressed by
  {name}`IsDomain` and {name}`IsIntegrallyClosed` since Mathlib has no predicate "normal domain".
* {forward}`TauCeti.Algebra.Etale.forall_isDomain_and_isIntegrallyClosed`: an étale algebra over a
  normal ring (one whose localizations at primes are integrally closed domains, Stacks, Definition
  10.37.11 (00GV)) is normal (Stacks, Lemma 10.163.9 (033C)).
* {forward}`TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_etale`: for an étale
  $`A`-algebra $`S` and an $`A`-algebra $`B` that is a normal ring, $`S \otimes_{A} B` is normal.
* {forward}`TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isSeparable`: for a
  finite separable field extension $`K / k` and a $`k`-algebra $`B` that is a normal ring,
  $`K \otimes_{k} B` is normal. This is the finite case of Stacks, Lemma 10.165.5 (06DF) with
  $`A = K`; the general case writes a finitely generated separable extension as a finite separable
  extension of a rational function field $`k(t_1, \ldots, t_n)`, and
  $`k(t_1, \ldots, t_n) \otimes_{k} B` as a localization of $`B[t_1, \ldots, t_n]`, and uses
  {name (scope := "TauCeti.RingTheory.MvPolynomial.IntegrallyClosed")}`TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed`
  and {name}`IsLocalization.forall_isDomain_and_isIntegrallyClosed`.

## References

* [Stacks Project, Proposition 41.19.7](https://stacks.math.columbia.edu/tag/025P),
  [Definition 10.37.11](https://stacks.math.columbia.edu/tag/00GV),
  [Lemma 10.163.9](https://stacks.math.columbia.edu/tag/033C) and
  [Lemma 10.165.5](https://stacks.math.columbia.edu/tag/06DF).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  [9a20b3f351446d64e6015d704198bc71c7002008][pcfawdformalization-9a20b3f] (Apache-2.0),
  [lean/Pcf/Stacks/Common/EtaleNormal.lean][EtaleNormal], which proves the ascent:
  {forward (full := TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed)}`Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed`
  and
  {forward (full := TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed)}`isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed`
  are its main theorem on the local rings of an étale algebra over an integrally closed domain
  (whose private steps lemma that primes of an étale algebra lying over the same prime, with one
  contained in the other, are equal and lemma that the localized tensor product with the fraction
  field is a field are generalized in {module}`TauCeti.RingTheory.IntegralClosure.ReducedArtinian`);
  {forward (full := TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_localization_under)}`Algebra.Etale.isDomain_localization_atPrime_of_localization_under`
  and
  {forward_lean (ns := TauCeti.Algebra.Etale)}`isIntegrallyClosed_localization_atPrime_of_localization_under`
  are its theorem on the local rings of an étale algebra whose base localization is an integrally
  closed domain; and
  {forward (full := TauCeti.Algebra.Etale.isIntegrallyClosed)}`Algebra.Etale.isIntegrallyClosed` is
  its theorem that an étale domain over an integrally closed domain is integrally closed, which the
  source states through its own normal-ring predicate. The descent direction and
  {forward (full := TauCeti.Algebra.isNormalDomain_iff_of_etale)}`isNormalDomain_iff_of_etale` are
  new.

[pcfawdformalization-9a20b3f]: https://github.com/tdupu/pcfawd-formalization/tree/9a20b3f351446d64e6015d704198bc71c7002008
[EtaleNormal]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/Stacks/Common/EtaleNormal.lean
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Algebra

namespace Etale

section Core

variable {R S : Type*} [CommRing R] [CommRing S] [_root_.Algebra R S] [IsDomain R]
  [IsIntegrallyClosed R] [_root_.Algebra.Etale R S]

variable (R) in
include R in
/-- *The local rings of an étale algebra over an integrally closed domain are domains.* The étale
case of Stacks, Lemma 10.163.9 (033C), at one prime. -/
@[stacks 033C "étale case, over an integrally closed domain, at one prime"]
theorem isDomain_localization_atPrime_of_isIntegrallyClosed (Q : Ideal S) [Q.IsPrime] :
    IsDomain (Localization.AtPrime Q) :=
  -- `S` is integrally closed in its generic fibre, a reduced Artinian ring.
  IsIntegrallyClosedIn.isDomain_localization_atPrime (S ⊗[R] FractionRing R) Q

variable (R) in
include R in
/-- *The local rings of an étale algebra over an integrally closed domain are integrally
closed.* The étale case of Stacks, Lemma 10.163.9 (033C), at one prime. -/
@[stacks 033C "étale case, over an integrally closed domain, at one prime"]
theorem isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed (Q : Ideal S) [Q.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime Q) :=
  IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime (S ⊗[R] FractionRing R) Q

end Core

section Pointwise

variable {A S : Type*} [CommRing A] [CommRing S] [_root_.Algebra A S] [_root_.Algebra.Etale A S]

variable (A) in
/-- Let $`A \to S` be étale and {lean}`q` a prime of {lean}`S` over $`p`. If $`A_p` is an integrally
closed domain, then so is $`S_q`, as a conjunction. -/
private theorem isDomain_and_isIntegrallyClosed_localization_atPrime (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let p := q.under A
  let Ap := Localization.AtPrime p
  let C := Ap ⊗[A] S
  let : _root_.Algebra S C := _root_.Algebra.TensorProduct.rightAlgebra
  let M := _root_.Algebra.algebraMapSubmonoid S p.primeCompl
  have : IsLocalization M C := IsLocalization.tensorRight (S := S) Ap p.primeCompl
  have hd : Disjoint (M : Set S) (q : Set S) :=
    (Ideal.disjoint_map_primeCompl_iff_comap_le (f := algebraMap A S) (p := p) (I := q)).mpr
      le_rfl |>.symm
  obtain ⟨P, _, -, ⟨f⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M C q hd
  have := isDomain_localization_atPrime_of_isIntegrallyClosed Ap P
  have := isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed Ap P
  exact ⟨f.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv (R := Localization.AtPrime P) f.symm⟩

variable (A) in
/-- *Local rings of an étale algebra over integrally closed local rings of the base are domains.*
Let $`A \to S` be étale and {lean}`q` a prime of {lean}`S` over $`p`. If $`A_p` is an integrally
closed domain, then $`S_q` is a domain. The étale case of Stacks, Lemma 10.163.9 (033C), in local
form. -/
@[stacks 033C "étale case, local form"]
theorem isDomain_localization_atPrime_of_localization_under (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime A q).1

variable (A) in
/-- *Integrally closed local rings ascend along étale maps.* Let $`A \to S` be étale and {lean}`q` a
prime of {lean}`S` over $`p`. If $`A_p` is an integrally closed domain, then $`S_q` is integrally
closed. The étale case of Stacks, Lemma 10.163.9 (033C), in local form. -/
@[stacks 033C "étale case, local form"]
theorem isIntegrallyClosed_localization_atPrime_of_localization_under (q : Ideal S) [q.IsPrime]
    [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime A q).2

variable (A S) in
/-- *An étale domain over an integrally closed domain is integrally closed.* The étale case of
Stacks, Lemma 10.163.9 (033C), for domains. -/
@[stacks 033C "étale case, both rings domains"]
theorem isIntegrallyClosed [IsDomain A] [IsIntegrallyClosed A] [IsDomain S] :
    IsIntegrallyClosed S := by
  refine IsIntegrallyClosed.of_localization_maximal fun q _ hq ↦ ?_
  have := hq.isPrime
  exact isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed A q

end Pointwise

end Etale

namespace IsEtaleAt

variable {A S : Type*} [CommRing A] [CommRing S] [_root_.Algebra A S]
  [_root_.Algebra.FinitePresentation A S]

variable (A) in
/-- Let {lean}`S` be finitely presented over {lean}`A` and étale at a prime {lean}`q` over $`p`. If
$`A_p` is an integrally closed domain, then so is $`S_q`, as a conjunction. -/
private theorem isDomain_and_isIntegrallyClosed_localization_atPrime (q : Ideal S) [q.IsPrime]
    [_root_.Algebra.IsEtaleAt A q] [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  -- Some `S_f` with `f ∉ q` is étale over `A`, and `S_q` is a localization of it at a prime `P`.
  obtain ⟨f, hfq, _⟩ := _root_.Algebra.exists_etale_of_isEtaleAt (R := A) q
  obtain ⟨P, _, hP, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime
    (Submonoid.powers f) (Localization.Away f) q
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hfq)
  subst hP
  -- The prime `(P.under S).under A` is `P.under A`, as `A → S_f` factors through `S`.
  have : IsDomain (Localization.AtPrime (P.under A)) := by
    convert (inferInstance : IsDomain (Localization.AtPrime ((P.under S).under A))) using 3 <;>
      exact (Ideal.under_under P).symm
  have : IsIntegrallyClosed (Localization.AtPrime (P.under A)) := by
    convert (inferInstance : IsIntegrallyClosed (Localization.AtPrime ((P.under S).under A)))
      using 3 <;> exact (Ideal.under_under P).symm
  have := Etale.isDomain_localization_atPrime_of_localization_under A P
  have := Etale.isIntegrallyClosed_localization_atPrime_of_localization_under A P
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

variable (A) in
/-- *Local rings at étale points are domains.* Let {lean}`S` be finitely presented over {lean}`A`
and étale at a prime {lean}`q` over $`p`. If $`A_p` is an integrally closed domain, then $`S_q` is a
domain. The pointwise étale case of Stacks, Lemma 10.163.9 (033C), in local form. -/
@[stacks 033C "pointwise étale case, local form"]
theorem isDomain_localization_atPrime_of_localization_under (q : Ideal S) [q.IsPrime]
    [_root_.Algebra.IsEtaleAt A q] [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsDomain (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime A q).1

variable (A) in
/-- *Local rings at étale points are integrally closed.* Let {lean}`S` be finitely presented over
{lean}`A` and étale at a prime {lean}`q` over $`p`. If $`A_p` is an integrally closed domain, then
$`S_q` is integrally closed. The pointwise étale case of Stacks, Lemma 10.163.9 (033C), in local
form. -/
@[stacks 033C "pointwise étale case, local form"]
theorem isIntegrallyClosed_localization_atPrime_of_localization_under (q : Ideal S) [q.IsPrime]
    [_root_.Algebra.IsEtaleAt A q] [IsDomain (Localization.AtPrime (q.under A))]
    [IsIntegrallyClosed (Localization.AtPrime (q.under A))] :
    IsIntegrallyClosed (Localization.AtPrime q) :=
  (isDomain_and_isIntegrallyClosed_localization_atPrime A q).2

end IsEtaleAt

/-- *Normality along étale homomorphisms of local rings.* Let {lean}`A` be a local ring, {lean}`C`
an étale {lean}`A`-algebra, {lean}`q` a prime of {lean}`C`, and {lean}`B` an {lean}`A`-algebra
isomorphic to $`C_q` with $`A \to B` local (an étale homomorphism of local rings, Stacks, Definition
41.11.1 (0258)). Then {lean}`A` is an integrally closed domain iff {lean}`B` is. Stacks, Proposition
41.19.7 (025P); Stacks assumes {lean}`A` and {lean}`B` Noetherian, and no Noetherian hypothesis is
assumed here. -/
@[stacks 025P]
theorem isNormalDomain_iff_of_etale {A B C : Type*} [CommRing A] [CommRing B]
    [CommRing C] [IsLocalRing A] [_root_.Algebra A B] [IsLocalHom (algebraMap A B)]
    [_root_.Algebra A C] [_root_.Algebra.Etale A C] (q : Ideal C) [q.IsPrime]
    (e : B ≃ₐ[A] Localization.AtPrime q) :
    (IsDomain A ∧ IsIntegrallyClosed A) ↔ (IsDomain B ∧ IsIntegrallyClosed B) := by
  constructor
  · rintro ⟨hA, hAc⟩
    have := Etale.isDomain_localization_atPrime_of_isIntegrallyClosed A q
    have := Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed A q
    exact ⟨e.toMulEquiv.isDomain _,
      IsIntegrallyClosed.of_equiv (R := Localization.AtPrime q) e.symm.toRingEquiv⟩
  · rintro ⟨hB, hBc⟩
    have : IsLocalRing B := e.toRingEquiv.symm.isLocalRing
    have : Module.Flat A B := Module.Flat.of_linearEquiv e.toLinearEquiv
    have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact ⟨IsDomain.of_faithfulSMul A B, IsIntegrallyClosed.of_faithfullyFlat A B⟩

namespace Etale

/-- *An étale algebra over a normal ring is normal.* If $`A \to S` is étale and every localization
of {lean}`A` at a prime is an integrally closed domain, then so is every localization of {lean}`S`
at a prime. Stacks, Lemma 10.163.9 (033C), étale case. -/
@[stacks 033C "étale case"]
theorem forall_isDomain_and_isIntegrallyClosed {A S : Type*} [CommRing A] [CommRing S]
    [_root_.Algebra A S] [_root_.Algebra.Etale A S]
    (hA : ∀ (p : Ideal A) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  obtain ⟨_, _⟩ := hA (q.under A)
  exact ⟨isDomain_localization_atPrime_of_localization_under A q,
    isIntegrallyClosed_localization_atPrime_of_localization_under A q⟩

end Etale

end Algebra

/-- *Étale base change preserves normality.* If {lean}`S` is an étale {lean}`A`-algebra and
{lean}`B` is an {lean}`A`-algebra whose localizations at primes are integrally closed domains, then
so are the localizations at primes of $`S \otimes_{A} B`, which is étale over {lean}`B`. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_etale {A S B : Type*} [CommRing A]
    [CommRing S] [CommRing B] [_root_.Algebra A S] [_root_.Algebra A B]
    [_root_.Algebra.Etale A S]
    (hB : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (S ⊗[A] B)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
  (_root_.Algebra.TensorProduct.comm A B S).toRingEquiv.forall_isDomain_and_isIntegrallyClosed
    (Algebra.Etale.forall_isDomain_and_isIntegrallyClosed (A := B) hB) q

/-- *Finite separable base change of the ground field preserves normality.* For a finite separable
field extension $`K / k` and a {lean}`k`-algebra {lean}`B` whose localizations at primes are
integrally closed domains, the localizations at primes of $`K \otimes_{k} B` are integrally closed
domains. {lean}`K` is étale over {lean}`k`, so this is a case of
{name}`TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_etale`. Stacks, Lemma
10.165.5 (06DF), for $`A = K` finite separable over {lean}`k`. -/
@[stacks 06DF "`A` a finite separable field extension"]
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isSeparable {k K B : Type*}
    [Field k] [Field K] [CommRing B] [_root_.Algebra k K] [_root_.Algebra k B]
    [FiniteDimensional k K] [_root_.Algebra.IsSeparable k K]
    (hB : ∀ (p : Ideal B) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (K ⊗[k] B)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) :=
  have : _root_.Algebra.Etale k K := _root_.Algebra.Etale.of_isSeparable k K
  forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_etale hB q

end TauCeti
