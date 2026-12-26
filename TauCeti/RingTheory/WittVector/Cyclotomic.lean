/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
import TauCeti.RingTheory.Jacobson.Basic
-- Proof-only: `ε ^ (1 / p) - 1` is a `p`-th root of `ε - 1`.
import TauCeti.RingTheory.Perfect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic period elements of Witt vectors

Let $`S` be a perfect ring of characteristic $`p`, so that the Witt vector Frobenius $`\varphi` of
$`W(S)` is an automorphism, and let $`\varepsilon \in S`. Write $`[-]` for Teichmüller
representatives. This file defines the cyclotomic period elements

* $`\mu = [\varepsilon] - 1` ({forward}`TauCeti.WittVector.cyclotomicMu`),
* $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` ({forward}`TauCeti.WittVector.cyclotomicXi`),
* $`\xi' = \varphi(\xi) = \sum_{j < p} [\varepsilon]^j`
  ({forward}`TauCeti.WittVector.cyclotomicXiTilde`; usually written $`\xi` with a tilde).

In the main example $`S = O_C^\flat` is the tilt of the ring of integers of a complete algebraically
closed extension $`C` of $`\mathbb{Q}_p`, $`W(S) = A_{\mathrm{inf}}`, and
$`\varepsilon = (1, \zeta_p, \zeta_{p^2}, \ldots)` is a compatible system of primitive $`p`-power
roots of unity; then $`\xi` generates the kernel of Fontaine's map
$`\theta \colon A_{\mathrm{inf}} \to O_C` and $`\xi'` the kernel of $`\theta \circ \varphi^{-1}`
({name (scope := "TauCeti.RingTheory.Perfectoid.Cyclotomic.Basic")}`TauCeti.WittVector.ker_fontaineTheta_eq_span_cyclotomicXi`).

The three elements are natural in $`S`: a ring homomorphism $`f \colon S \to T` sends them, under
{name}`WittVector.map` $`f`, to the elements formed from $`f \varepsilon` (for $`\xi` and $`\xi'`
when $`T` is perfect too). At $`\varepsilon = 1` they are $`0`, $`p` and $`p`. Hence if
$`f \varepsilon = 1`, then $`W(f)` kills $`\mu` and sends $`\xi'` to $`p`, and also $`\xi` when $`T`
is reduced. In the main example $`f` is the residue map $`O_C^\flat \to k` to the residue field and
$`W(f) \colon A_{\mathrm{inf}} \to W(k)` is the specialization to the crystalline special fibre;
unlike Fontaine's map, it sends $`\xi` to $`p` rather than to $`0`.

The geometric sum identity gives the factorisations $`\mu = \xi \cdot \varphi^{-1}(\mu)` and
$`\varphi(\mu) = \xi' \cdot \mu` in $`W(S)`, without any division. If $`\varepsilon - 1` lies in the
Jacobson radical of $`S`, then modulo the Jacobson radical $`\xi` becomes $`p`, so $`\xi` and
$`\xi'` are distinguished: their first Witt coordinates are units.

## Main definitions

* {forward}`TauCeti.WittVector.cyclotomicMu`, {forward}`TauCeti.WittVector.cyclotomicXi`,
  {forward}`TauCeti.WittVector.cyclotomicXiTilde`: the elements $`\mu`, $`\xi` and $`\xi'` of
  $`W(S)`.

## Main results

* {forward}`TauCeti.WittVector.map_cyclotomicMu`, {forward}`TauCeti.WittVector.map_cyclotomicXi`,
  {forward}`TauCeti.WittVector.map_cyclotomicXiTilde`: naturality of $`\mu`, $`\xi` and $`\xi'`.
* {forward}`TauCeti.WittVector.map_cyclotomicXi_eq_natCast`,
  {forward}`TauCeti.WittVector.map_cyclotomicXiTilde_eq_natCast`: if $`f \varepsilon = 1`, then
  $`W(f)` sends $`\xi` (for reduced $`T`) and $`\xi'` to $`p`.
* {forward}`TauCeti.WittVector.cyclotomicMu_eq_cyclotomicXi_mul`:
  $`\mu = \xi \cdot \varphi^{-1}(\mu)`.
* {forward}`TauCeti.WittVector.frobenius_cyclotomicMu_eq_cyclotomicXiTilde_mul`:
  $`\varphi(\mu) = \xi' \cdot \mu`.
* {forward}`TauCeti.WittVector.cyclotomicXiTilde_eq_sum`: $`\xi' = \sum_{j < p} [\varepsilon]^j`.
* {forward}`TauCeti.WittVector.frobeniusEquiv_symm_cyclotomicXi`,
  {forward}`TauCeti.WittVector.frobenius_cyclotomicXi`,
  {forward}`TauCeti.WittVector.cyclotomicXiTilde_eq_cyclotomicXi_pow`:
  $`\varphi^{-1}(\xi(\varepsilon)) = \xi(\varepsilon^{1 / p})`, $`\varphi(\xi) = \xi'` and
  $`\xi'(\varepsilon) = \xi(\varepsilon^p)`.
* {forward}`TauCeti.WittVector.isDistinguished_cyclotomicXi`,
  {forward}`TauCeti.WittVector.isDistinguished_cyclotomicXiTilde`: if $`\varepsilon - 1` lies in the
  Jacobson radical of $`S`, then $`\xi` and $`\xi'` are distinguished.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Example 3.16 and
  Proposition 3.17.
-/

public section

open _root_.WittVector

namespace TauCeti.WittVector

variable (p : ℕ) [hp : Fact p.Prime] {S T : Type*} [CommRing S] [CommRing T]

local notation "𝕎" => _root_.WittVector p

/-- The cyclotomic period element $`\mu = [\varepsilon] - 1` of $`W(S)`. -/
noncomputable def cyclotomicMu (ε : S) : 𝕎 S :=
  teichmuller p ε - 1

theorem cyclotomicMu_def (ε : S) : cyclotomicMu p ε = teichmuller p ε - 1 := (rfl)

/-- For $`\varepsilon = 1`, the period element $`\mu = [\varepsilon] - 1` vanishes. -/
@[simp]
theorem cyclotomicMu_one : cyclotomicMu p (1 : S) = 0 := by
  simp [cyclotomicMu_def]

/-- The period element $`\mu` is natural: $`W(f)` sends $`\mu(\varepsilon) = [\varepsilon] - 1` to
$`\mu(f \varepsilon) = [f \varepsilon] - 1`. -/
@[simp]
theorem map_cyclotomicMu (f : S →+* T) (ε : S) :
    map f (cyclotomicMu p ε) = cyclotomicMu p (f ε) := by
  simp [cyclotomicMu_def, map_teichmuller]

/-- In characteristic {lean}`p`, the Frobenius of $`\mu(\varepsilon) = [\varepsilon] - 1` is
$`\mu(\varepsilon^p) = [\varepsilon^p] - 1`. -/
@[simp]
theorem frobenius_cyclotomicMu [CharP S p] (ε : S) :
    frobenius (cyclotomicMu p ε) = cyclotomicMu p (ε ^ p) := by
  simp [cyclotomicMu_def]

section Perfect

variable [CharP S p] [PerfectRing S p]

/-- The cyclotomic period element $`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` of $`W(S)`, for a
perfect ring {lean}`S` of characteristic {lean}`p`. It is defined without division, and
$`\mu = \xi \cdot \varphi^{-1}(\mu)` ({forward}`cyclotomicMu_eq_cyclotomicXi_mul`). -/
noncomputable def cyclotomicXi (ε : S) : 𝕎 S :=
  ∑ j ∈ Finset.range p, teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j

theorem cyclotomicXi_def (ε : S) :
    cyclotomicXi p ε =
      ∑ j ∈ Finset.range p, teichmuller p ((_root_.frobeniusEquiv S p).symm ε) ^ j :=
  (rfl)

/-- The cyclotomic period element $`\xi' = \varphi(\xi)` of $`W(S)`, the Frobenius twist of
{name}`cyclotomicXi`; it equals $`\sum_{j < p} [\varepsilon]^j`
({forward}`cyclotomicXiTilde_eq_sum`). -/
noncomputable def cyclotomicXiTilde (ε : S) : 𝕎 S :=
  frobenius (cyclotomicXi p ε)

theorem cyclotomicXiTilde_def (ε : S) : cyclotomicXiTilde p ε = frobenius (cyclotomicXi p ε) :=
  (rfl)

/-- The Frobenius of $`\xi` is $`\xi'`. -/
@[simp]
theorem frobenius_cyclotomicXi (ε : S) : frobenius (cyclotomicXi p ε) = cyclotomicXiTilde p ε :=
  (rfl)

/-- $`\xi' = \sum_{j < p} [\varepsilon]^j`. -/
theorem cyclotomicXiTilde_eq_sum (ε : S) :
    cyclotomicXiTilde p ε = ∑ j ∈ Finset.range p, teichmuller p ε ^ j := by
  rw [cyclotomicXiTilde_def, cyclotomicXi_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, frobenius_teichmuller, ← map_pow, frobeniusEquiv_symm_pow_p]

/-- $`\xi'(\varepsilon) = \xi(\varepsilon^p)`. -/
theorem cyclotomicXiTilde_eq_cyclotomicXi_pow (ε : S) :
    cyclotomicXiTilde p ε = cyclotomicXi p (ε ^ p) := by
  rw [cyclotomicXiTilde_eq_sum, cyclotomicXi_def, frobeniusEquiv_symm_pow]

/-- For $`\varepsilon = 1`, the period element $`\xi = \sum_{j < p} [1]^j` is {lean}`p`. -/
@[simp]
theorem cyclotomicXi_one : cyclotomicXi p (1 : S) = p := by
  simp [cyclotomicXi_def]

/-- For $`\varepsilon = 1`, the period element $`\xi' = \sum_{j < p} [1]^j` is {lean}`p`. -/
@[simp]
theorem cyclotomicXiTilde_one : cyclotomicXiTilde p (1 : S) = p := by
  simp [cyclotomicXiTilde_eq_sum]

/-- If a ring homomorphism {lean}`f` sends {lean}`ε` to $`1`, then $`W(f)` sends
$`\xi' = \sum_{j < p} [\varepsilon]^j` to {lean}`p`. -/
theorem map_cyclotomicXiTilde_eq_natCast {f : S →+* T} {ε : S} (hε : f ε = 1) :
    map f (cyclotomicXiTilde p ε) = p := by
  simp [cyclotomicXiTilde_eq_sum, map_sum, map_teichmuller, hε]

/-- If a ring homomorphism {lean}`f` to a reduced ring sends {lean}`ε` to $`1`, then $`W(f)` sends
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` to {lean}`p`: {lean}`f (ε ^ (1 / p))` is then $`1`
too. Reducedness is needed: otherwise {lean}`f (ε ^ (1 / p)) - 1` may be a nonzero element with
vanishing {lean}`p`-th power. -/
theorem map_cyclotomicXi_eq_natCast [IsReduced T] {f : S →+* T} {ε : S} (hε : f ε = 1) :
    map f (cyclotomicXi p ε) = p := by
  -- `f (ε ^ (1 / p)) - 1` is a `p`-th root of `f (ε - 1) = 0`, so it vanishes
  have h : f ((_root_.frobeniusEquiv S p).symm ε) = 1 := by
    rw [← sub_eq_zero]
    refine IsReduced.eq_zero _ ⟨p, ?_⟩
    rw [← map_one f, ← map_sub, ← map_pow, frobeniusEquiv_symm_sub_one_pow]
    simp [hε]
  simp [cyclotomicXi_def, map_sum, map_teichmuller, h]

section Natural

variable [CharP T p] [PerfectRing T p]

/-- The period element $`\xi` is natural for ring homomorphisms between perfect rings of
characteristic {lean}`p`: $`W(f)` sends $`\xi(\varepsilon)` to $`\xi(f \varepsilon)`. -/
@[simp]
theorem map_cyclotomicXi (f : S →+* T) (ε : S) :
    map f (cyclotomicXi p ε) = cyclotomicXi p (f ε) := by
  simp [cyclotomicXi_def, map_sum, map_teichmuller, RingHom.map_frobeniusEquiv_symm]

/-- The period element $`\xi'` is natural for ring homomorphisms between perfect rings of
characteristic {lean}`p`: $`W(f)` sends $`\xi'(\varepsilon)` to $`\xi'(f \varepsilon)`. -/
@[simp]
theorem map_cyclotomicXiTilde (f : S →+* T) (ε : S) :
    map f (cyclotomicXiTilde p ε) = cyclotomicXiTilde p (f ε) := by
  simp [cyclotomicXiTilde_eq_sum, map_sum, map_teichmuller]

end Natural

/-- The inverse Frobenius of $`\mu(\varepsilon) = [\varepsilon] - 1` is
$`\mu(\varepsilon^{1 / p}) = [\varepsilon^{1 / p}] - 1`. -/
@[simp]
theorem frobeniusEquiv_symm_cyclotomicMu (ε : S) :
    (frobeniusEquiv p S).symm (cyclotomicMu p ε) =
      cyclotomicMu p ((_root_.frobeniusEquiv S p).symm ε) := by
  simp [cyclotomicMu_def]

/-- The inverse Frobenius of $`\xi(\varepsilon) = \sum_{j < p} [\varepsilon^{1 / p}]^j` is
$`\xi(\varepsilon^{1 / p})`. -/
@[simp]
theorem frobeniusEquiv_symm_cyclotomicXi (ε : S) :
    (frobeniusEquiv p S).symm (cyclotomicXi p ε) =
      cyclotomicXi p ((_root_.frobeniusEquiv S p).symm ε) := by
  simp [cyclotomicXi_def, map_sum]

/-- The inverse Frobenius of $`\xi'` is $`\xi`. -/
@[simp]
theorem frobeniusEquiv_symm_cyclotomicXiTilde (ε : S) :
    (frobeniusEquiv p S).symm (cyclotomicXiTilde p ε) = cyclotomicXi p ε :=
  (frobeniusEquiv p S).symm_apply_apply (cyclotomicXi p ε)

/-- *$`\mu = \xi \cdot \varphi^{-1}(\mu)`*: with $`x = \varepsilon^{1 / p}`, this is the geometric
sum identity $`[x]^p - 1 = (\sum_{j < p} [x]^j) ([x] - 1)`. -/
theorem cyclotomicMu_eq_cyclotomicXi_mul (ε : S) :
    cyclotomicMu p ε = cyclotomicXi p ε * (frobeniusEquiv p S).symm (cyclotomicMu p ε) := by
  rw [frobeniusEquiv_symm_cyclotomicMu, cyclotomicXi_def, cyclotomicMu_def, cyclotomicMu_def,
    geom_sum_mul, ← map_pow, frobeniusEquiv_symm_pow_p]

/-- *$`\varphi(\mu) = \xi' \cdot \mu`*, the Frobenius twist of
{name}`cyclotomicMu_eq_cyclotomicXi_mul`. -/
theorem frobenius_cyclotomicMu_eq_cyclotomicXiTilde_mul (ε : S) :
    frobenius (cyclotomicMu p ε) = cyclotomicXiTilde p ε * cyclotomicMu p ε := by
  conv_lhs => rw [cyclotomicMu_eq_cyclotomicXi_mul]
  rw [map_mul, cyclotomicXiTilde_def, ← _root_.WittVector.frobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- *$`\xi` is distinguished* (Bhatt–Morrow–Scholze, Example 3.16). If $`\varepsilon - 1` lies in
the Jacobson radical of {lean}`S`, then the first Witt coordinate of
$`\xi = \sum_{j < p} [\varepsilon^{1 / p}]^j` is a unit: modulo the Jacobson radical,
$`\varepsilon^{1 / p}` becomes $`1` and $`\xi` becomes {lean}`p`. -/
theorem isDistinguished_cyclotomicXi {ε : S} (hε : ε - 1 ∈ Ring.jacobson S) :
    (cyclotomicXi p ε).IsDistinguished := by
  set x := (_root_.frobeniusEquiv S p).symm ε
  -- `x - 1` is a `p`-th root of `ε - 1`, and the Jacobson radical is a radical ideal
  have hx : x - 1 ∈ Ring.jacobson S :=
    Ring.isRadical_jacobson S ⟨p, by rwa [frobeniusEquiv_symm_sub_one_pow]⟩
  let q := Ideal.Quotient.mk (Ring.jacobson S)
  have : IsLocalHom q := isLocalHom_of_le_jacobson le_rfl
  have hq : map q (cyclotomicXi p ε) = p := by
    have hx1 : q x = 1 := by rw [← map_one q, Ideal.Quotient.eq]; exact hx
    simp [cyclotomicXi_def, map_teichmuller, x, hx1]
  rw [isDistinguished_iff, ← isUnit_map_iff q, ← map_coeff, hq]
  rcases subsingleton_or_nontrivial (S ⧸ Ring.jacobson S) with _ | _
  · exact isUnit_of_subsingleton _
  · have : CharP (S ⧸ Ring.jacobson S) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
      rw [← map_natCast q, CharP.cast_eq_zero, map_zero]
    rw [coeff_p_one]
    exact isUnit_one

/-- *$`\xi'` is distinguished.* If $`\varepsilon - 1` lies in the Jacobson radical of {lean}`S`,
then the first Witt coordinate of $`\xi' = \varphi(\xi)` is a unit: it is the {lean}`p`-th power of
that of $`\xi`. -/
theorem isDistinguished_cyclotomicXiTilde {ε : S} (hε : ε - 1 ∈ Ring.jacobson S) :
    (cyclotomicXiTilde p ε).IsDistinguished := by
  rw [cyclotomicXiTilde_def, isDistinguished_frobenius_iff]
  exact isDistinguished_cyclotomicXi p hε

end Perfect

end TauCeti.WittVector
