/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.WittVector.Cyclotomic
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue map of a tilt and the Witt residue specialization

Let $`A` be a local ring with residue field $`k` in which the prime $`p` is not a unit, and let
$`A^\flat = \operatorname{PreTilt}(A, p)` be its tilt. The residue map
$`\operatorname{residue}(A, p) : A^\flat \to k` takes the zeroth coordinate $`A^\flat \to A / p` of
a compatible system of $`p`-th roots and reduces it to $`k`, which is possible because $`p` lies in
the maximal ideal. When $`A` is $`p`-adically complete it is the reduction of the sharp map: the
residue of $`x` is the residue of $`x^\sharp \in A`.

Applying the Witt vector functor gives the Witt residue specialization {forward}`PreTilt.residue`
(for $`A` and $`p`) mapped by the Witt vector functor,
$`W(\operatorname{residue}(A, p)) : W(A^\flat) \to W(k)`, which commutes with the Witt vector
Frobenius ({name}`WittVector.map_frobenius`). In the main example $`A = O_C` is the ring of integers
of a complete algebraically closed extension $`C` of $`\mathbb{Q}_p`, so $`W(A^\flat) = A_{\inf}`,
and this is the coefficient map $`A_{\inf} \to W(k)` of the crystalline cohomology of the special
fibre. For a compatible system $`\varepsilon = (1, \zeta_p, \zeta_{p^2}, \ldots)` of $`p`-power
roots of unity, it sends the cyclotomic period elements $`\mu = [\varepsilon] - 1`,
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` and $`\xi' = \varphi(\xi)` to $`0`, $`p` and $`p`. By
contrast Fontaine's map $`\theta : A_{\inf} \to O_C` sends $`\xi` to $`0`
({name (scope := "TauCeti.RingTheory.Perfectoid.Cyclotomic.Basic")}`TauCeti.WittVector.cyclotomicXi_mem_ker_fontaineTheta`).

## Main definitions

* {forward}`PreTilt.residue` (for $`A` and $`p`), a ring homomorphism from {name}`PreTilt` $`A` $`p`
  to {name}`IsLocalRing.ResidueField` $`A`: the residue map of the tilt.

## Main results

* {forward}`PreTilt.residue_eq_of_mk_eq_coeff_zero`: the residue of $`x` is the residue of any lift
  to $`A` of its zeroth coordinate.
* {forward}`PreTilt.residue_eq_residue_untilt`: for $`p`-adically complete $`A`, the residue of $`x`
  is that of $`x^\sharp`.
* {forward}`TauCeti.WittVector.map_residue_cyclotomicMu_eq_zero`,
  {forward}`TauCeti.WittVector.map_residue_cyclotomicXi_eq_natCast`,
  {forward}`TauCeti.WittVector.map_residue_cyclotomicXiTilde_eq_natCast`: if
  $`\varepsilon^\sharp = 1`, the Witt residue specialization sends $`\mu`, $`\xi` and $`\xi'` to
  $`0`, $`p` and $`p`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Introduction (p. 4) and
  §4.2.
-/

public section

open Ideal IsLocalRing _root_.WittVector

namespace PreTilt

variable (A : Type*) [CommRing A] [IsLocalRing A] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- The residue map $`A^\flat \to k` of the tilt of a local ring {lean}`A` with residue field $`k`
in which {lean}`p` is not a unit: the zeroth coordinate $`A^\flat \to A / p`, followed by the
reduction $`A / p \to k`. -/
noncomputable def residue : PreTilt A p →+* ResidueField A :=
  (Ideal.Quotient.lift _ (IsLocalRing.residue A) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := mem_span_singleton'.mp ha
    rw [residue_eq_zero_iff]
    exact mul_mem_left _ b ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr Fact.out))).comp
    (coeff 0)

variable {A p}

/-- The residue of {lean}`x` in $`A^\flat` is the residue of any lift $`a \in A` of its zeroth
coordinate. -/
theorem residue_eq_of_mk_eq_coeff_zero {x : PreTilt A p} {a : A}
    (h : Ideal.Quotient.mk (span {(p : A)}) a = coeff 0 x) :
    residue A p x = IsLocalRing.residue A a := by
  rw [residue, RingHom.comp_apply, ← h, Ideal.Quotient.lift_mk]

section Complete

variable [IsAdicComplete (span {(p : A)}) A]

/-- For a {lean}`p`-adically complete local ring {lean}`A`, the residue of {lean}`x` in $`A^\flat`
is the residue of its untilt $`x^\sharp \in A`. -/
theorem residue_eq_residue_untilt (x : PreTilt A p) :
    residue A p x = IsLocalRing.residue A x.untilt :=
  residue_eq_of_mk_eq_coeff_zero (mk_untilt_eq_coeff_zero x)

end Complete

end PreTilt

namespace TauCeti.WittVector

open PreTilt

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- If $`\varepsilon^\sharp = 1`, the Witt residue specialization $`W(A^\flat) \to W(k)` kills
$`\mu = [\varepsilon] - 1`. -/
theorem map_residue_cyclotomicMu_eq_zero {ε : PreTilt A p} (hε : ε.untilt = 1) :
    map (residue A p) (cyclotomicMu p ε) = 0 := by
  rw [map_cyclotomicMu, residue_eq_residue_untilt, hε, map_one, cyclotomicMu_one]

/-- If $`\varepsilon^\sharp = 1`, the Witt residue specialization $`W(A^\flat) \to W(k)` sends
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` to {lean}`p`. -/
theorem map_residue_cyclotomicXi_eq_natCast {ε : PreTilt A p} (hε : ε.untilt = 1) :
    map (residue A p) (cyclotomicXi p ε) = p :=
  map_cyclotomicXi_eq_natCast p (by rw [residue_eq_residue_untilt, hε, map_one])

/-- If $`\varepsilon^\sharp = 1`, the Witt residue specialization $`W(A^\flat) \to W(k)` sends
$`\xi' = \sum_{j < p} [\varepsilon]^j` to {lean}`p`. -/
theorem map_residue_cyclotomicXiTilde_eq_natCast {ε : PreTilt A p} (hε : ε.untilt = 1) :
    map (residue A p) (cyclotomicXiTilde p ε) = p :=
  map_cyclotomicXiTilde_eq_natCast p (by rw [residue_eq_residue_untilt, hε, map_one])

end TauCeti.WittVector
