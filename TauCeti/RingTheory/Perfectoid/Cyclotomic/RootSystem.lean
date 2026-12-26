/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Primitive compatible systems of $`p`-power roots of unity in a tilt

Let $`A` be a $`p`-adically complete ring with tilt $`A^\flat = \operatorname{PreTilt}(A, p)`. An
element $`\varepsilon \in A^\flat` is a compatible system
$`(\varepsilon^\sharp, (\varepsilon^{1 / p})^\sharp, (\varepsilon^{1 / p^2})^\sharp, \ldots)` of
$`p`-power roots of $`\varepsilon^\sharp \in A`, read off by the untilts of the inverse Frobenius
iterates of $`\varepsilon`. We call $`\varepsilon` a _primitive root system_
({forward}`PreTilt.IsPrimitiveRootSystem`) when $`\varepsilon^\sharp = 1` and
$`(\varepsilon^{1 / p})^\sharp \ne 1`. Then for every $`n` the untilt of $`\varepsilon^{1 / p^n}` is
a primitive $`p^n`-th root of unity, and the condition says exactly that
$`(\varepsilon^{1 / p})^\sharp` is a primitive $`p`-th root of unity, the hypothesis under which the
cyclotomic periods $`\mu = [\varepsilon] - 1` and $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` of
$`A_{\mathrm{inf}} = W(A^\flat)` generate the expected kernels. In the main example $`A = O_C` for a
complete algebraically closed extension $`C` of $`\mathbb{Q}_p` and
$`\varepsilon = (1, \zeta_p, \zeta_{p^2}, \ldots)`.

The trivial system $`\varepsilon = 1` is not primitive; it gives $`\mu = 0`. If $`\varepsilon` is
primitive, then the delayed system $`\varepsilon^p` is not: it has
$`(\varepsilon^p)^{1 / p} = \varepsilon` with untilt $`1`, although its second root
$`\varepsilon^{1 / p}` still has untilt different from $`1`.

## Main definitions

* {forward}`PreTilt.IsPrimitiveRootSystem`: $`\varepsilon^\sharp = 1` and
  $`(\varepsilon^{1 / p})^\sharp \ne 1`.

## Main results

* {forward}`PreTilt.IsPrimitiveRootSystem.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm`: the
  untilt of $`\varepsilon^{1 / p^n}` is a primitive $`p^n`-th root of unity.
* {forward}`PreTilt.IsPrimitiveRootSystem.hasEnoughRootsOfUnity`: if $`A` is a domain whose tilt has
  a primitive root system, then $`A` has enough $`p^n`-th roots of unity for every $`n`, so that
  Mathlib's cyclotomic character of $`A` is described by its action on these roots of unity.
* {forward}`PreTilt.isPrimitiveRootSystem_iff_isPrimitiveRoot`: $`\varepsilon` is a primitive root
  system if and only if $`(\varepsilon^{1 / p})^\sharp` is a primitive $`p`-th root of unity.
* {forward}`PreTilt.not_isPrimitiveRootSystem_one`,
  {forward}`PreTilt.IsPrimitiveRootSystem.not_isPrimitiveRootSystem_frobeniusEquiv`: the trivial and
  the delayed systems are not primitive.
* {forward}`PreTilt.exists_isPrimitiveRootSystem`: an absolutely integrally closed domain in which
  $`p \ne 0`, such as $`O_C`, has a primitive root system in its tilt.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, §1.2 and Example 3.16.
-/

public section

open Ideal

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- An element {lean}`ε` of the tilt $`A^\flat` is a _primitive root system_ if
$`\varepsilon^\sharp = 1` and $`(\varepsilon^{1 / p})^\sharp \ne 1`. Then the untilts of the
$`\varepsilon^{1 / p^n}` form a compatible system of primitive $`p^n`-th roots of unity
({forward}`IsPrimitiveRootSystem.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm`). -/
structure IsPrimitiveRootSystem (ε : PreTilt A p) : Prop where
  /-- The untilt of {lean}`ε` is $`1`. -/
  untilt_eq_one : ε.untilt = 1
  /-- The untilt of $`\varepsilon^{1 / p}` is not $`1`. -/
  untilt_frobeniusEquiv_symm_ne_one : ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt ≠ 1

namespace IsPrimitiveRootSystem

variable {ε : PreTilt A p}

/-- For a primitive root system {lean}`ε`, the untilt of $`\varepsilon^{1 / p^n}` is a primitive
$`p^n`-th root of unity. The untilts are compatible: the {lean}`p`-th power of the $`(n + 1)`-st is
the {lean}`n`-th ({name}`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`). -/
theorem isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm (h : IsPrimitiveRootSystem ε) (n : ℕ) :
    IsPrimitiveRoot (((frobeniusEquiv (PreTilt A p) p).symm^[n] ε).untilt) (p ^ n) := by
  cases n with
  | zero => simp [h.untilt_eq_one]
  | succ k =>
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [Function.iterate_succ_apply, untilt_iterate_frobeniusEquiv_symm_pow]
      exact h.untilt_frobeniusEquiv_symm_ne_one
    · rw [untilt_iterate_frobeniusEquiv_symm_pow, h.untilt_eq_one]

/-- For a primitive root system {lean}`ε`, the untilt of $`\varepsilon^{1 / p}` is a primitive
{lean}`p`-th root of unity. -/
theorem isPrimitiveRoot_untilt_frobeniusEquiv_symm (h : IsPrimitiveRootSystem ε) :
    IsPrimitiveRoot ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt p := by
  simpa using h.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm 1

/-- A primitive root system is not $`1`. -/
theorem ne_one (h : IsPrimitiveRootSystem ε) : ε ≠ 1 :=
  ε.ne_one_of_isPrimitiveRoot h.isPrimitiveRoot_untilt_frobeniusEquiv_symm

/-- The delayed system $`\varepsilon^p` of a primitive root system {lean}`ε` is not primitive: its
{lean}`p`-th root is {lean}`ε`, whose untilt is $`1`. -/
theorem not_isPrimitiveRootSystem_frobeniusEquiv (h : IsPrimitiveRootSystem ε) :
    ¬IsPrimitiveRootSystem (frobeniusEquiv (PreTilt A p) p ε) := fun h' ↦
  h'.untilt_frobeniusEquiv_symm_ne_one (by rw [RingEquiv.symm_apply_apply, h.untilt_eq_one])

/-- If the tilt of a domain {lean}`A` has a primitive root system, then {lean}`A` has enough
$`p^n`-th roots of unity for every {lean}`n`: a primitive one, and a cyclic group of them. So
Mathlib's cyclotomic character of an action on {lean}`A` is characterised by its action on these
roots of unity
({name (scope := "Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter")}`cyclotomicCharacter.spec`)
rather than taking its default value. -/
theorem hasEnoughRootsOfUnity [IsDomain A] (h : IsPrimitiveRootSystem ε) (n : ℕ) :
    HasEnoughRootsOfUnity A (p ^ n) :=
  ⟨⟨_, h.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n⟩, rootsOfUnity.isCyclic _ _⟩

end IsPrimitiveRootSystem

/-- The trivial system $`\varepsilon = 1` is not a primitive root system. -/
theorem not_isPrimitiveRootSystem_one : ¬IsPrimitiveRootSystem (1 : PreTilt A p) :=
  fun h ↦ h.ne_one rfl

/-- {lean}`ε` is a primitive root system exactly when the untilt of $`\varepsilon^{1 / p}` is a
primitive {lean}`p`-th root of unity, the hypothesis of the cyclotomic kernel theorems such as
{name}`PreTilt.ker_fontaineTheta_eq_span_xi`. -/
theorem isPrimitiveRootSystem_iff_isPrimitiveRoot {ε : PreTilt A p} :
    IsPrimitiveRootSystem ε ↔
      IsPrimitiveRoot ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt p :=
  ⟨IsPrimitiveRootSystem.isPrimitiveRoot_untilt_frobeniusEquiv_symm, fun h ↦
    ⟨untilt_eq_one_of_isPrimitiveRoot ε h, h.ne_one hp.out.one_lt⟩⟩

/-- *Existence of a primitive root system.* If {lean}`A` is an absolutely integrally closed domain
in which $`p \ne 0`, for instance the ring of integers of a complete algebraically closed extension
of $`\mathbb{Q}_p`, then its tilt contains a primitive root system. -/
theorem exists_isPrimitiveRootSystem [IsDomain A] [TauCeti.IsAbsolutelyIntegrallyClosed A]
    [NeZero (p : A)] : ∃ ε : PreTilt A p, IsPrimitiveRootSystem ε := by
  obtain ⟨ζ, hζ⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_root
    (Polynomial.cyclotomic p A) (Polynomial.cyclotomic.monic p A) (by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp.out]
      exact Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨e, rfl⟩ := untilt_surjective (A := A) (p := p) (fun a ↦
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hp.out.pos) ζ
  refine ⟨frobeniusEquiv (PreTilt A p) p e, isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr ?_⟩
  rw [RingEquiv.symm_apply_apply]
  exact Polynomial.isRoot_cyclotomic_iff.mp hζ

end PreTilt
