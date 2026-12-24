/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Balakrishnan integrals of the truncated parametrices of an expansion

Let $`p` be a symbol of order $`d` with values in the operators on a complex Hilbert space,
parameter-elliptic on a set $`R` of reciprocal spectral parameters $`r = 1 / \lambda` containing the
open negative real axis and homogeneous of degree $`d` above a radius $`\rho`, and let $`a_l` be
symbols of orders $`d - (l + 1)`, homogeneous of these degrees above $`\rho`, so that
$`p + a_0 + a_1 + \cdots` is the expansion of a classical symbol around its principal part. Seeley's
construction of the negative power $`A^{-\sigma}`, $`0 < \sigma < 1`, of a positive elliptic
operator $`A` with this symbol integrates parametrices of the normalized resolvent $`(1 - r A)^{-1}`
along the negative real axis, by Balakrishnan's formula
({name}`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). The parametrices that enter operator
identities with remainders of finite order are the truncations $`B_n = \sum_{j < N} q_j` of the
formal right or left parametrix of the expansion $`1 - r (p + a_0 + a_1 + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`,
{name}`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventParametrix`), which invert
$`1 - r (p + a_0 + \cdots + a_{K-2} + e)` up to order {forward_lean}`-min N K`
({name (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add)}`exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add`
in the namespace {name}`TauCeti.WeakParameterSymbol`).

This file shows that their Balakrishnan integrals are classical up to any order, with one classical
symbol serving all truncations:

* *The symbol of the negative power.* There is a classical symbol $`c` of order $`-d \sigma` such
  that for every $`N` the Balakrishnan integral of $`B_n` is $`c` up to a symbol of order
  $`-N - d \sigma`. The homogeneous terms of $`c` are the integrals of the $`q_j` at large
  frequencies, and its principal symbol at nonzero frequencies of norm at least $`\rho` is the
  integral of the normalized resolvent $`(1 - r p)^{-1}`, which is $`p(x, \xi)^{-\sigma}` where
  $`p(x, \xi)` is strictly positive
  ({name}`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`), and
  $`T A^{-\sigma} T^{-1}` where $`p(x, \xi) = T A T^{-1}` for a strictly positive $`A` read through
  an isomorphism $`T` of Hilbert spaces
  ({name (full := TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow)}`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`
  in the namespace {name}`TauCeti.WeakParameterSymbol`).
* *Cut off in the position.* For a smooth real function $`\psi` of the position, the Balakrishnan
  integral of $`\psi B_n` is, up to a symbol of order $`-N - d \sigma` vanishing where $`\psi = 0`,
  one classical symbol of order $`-d \sigma` that vanishes where $`\psi = 0` and whose principal
  symbol is $`\psi` times the integral of the normalized resolvent. These are the symbols whose
  quantizations, between the cutoffs of a chart, make up the integral of the patched resolvent
  parametrices of an operator on a manifold.

The lower-order terms $`a_l` enter only through the recursion of the $`q_j`, which keeps them
quasi-homogeneous
({name (full := TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms)}`isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms`
in the namespace {name}`TauCeti.WeakParameterSymbol`), so that $`p` alone has to be
parameter-elliptic. Both statements are instances of the general results for truncations of terms
that decay in the parameter and are quasi-homogeneous
({name}`TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub`,
{name (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub`
in the namespace {name}`TauCeti.WeakParameterSymbol`).

## Main results

* {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight)}`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionLeft)}`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionLeft`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: one classical symbol of order $`-d \sigma`
  is the Balakrishnan integral of every truncated right (left) parametrix of the expansion up to
  order $`-N - d \sigma`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionLeft)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionLeft`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the same for the truncations cut off by a
  smooth function of the position.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§9–11.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {d σ ρ : ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-! ### The right parametrix -/

/-- *The Balakrishnan integrals of the truncated right parametrices of an expansion are classical up
to any order.* Let {lean}`p` be parameter-elliptic on a set of reciprocal parameters containing the
open negative real axis and homogeneous of degree {lean}`d` above {lean}`ρ`, let each $`a_l` be
homogeneous of degree $`d - (l + 1)` above {lean}`ρ`, and let $`0 < \sigma < 1`. There is a
classical symbol $`c` of order $`-d \sigma` such that for every $`N` the Balakrishnan integral of
the truncation $`B_n = \sum_{j < N} q_j` of the formal right parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)` is $`c` minus a symbol of order $`-N - d \sigma`. The homogeneous
term of $`c` of degree $`-d \sigma - j` is the integral of $`q_j` at frequencies of norm at least
any radius larger than {lean}`ρ`, and its principal symbol at nonzero frequencies of norm at least
{lean}`ρ` is the integral of the normalized resolvent of {lean}`p`: $`p(x, \xi)^{-\sigma}` where
$`p(x, \xi)` is strictly positive. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionRightNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1
            (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp) (a := a) N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionRightNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionRightNormalizedResolventParametrix
    coefficient_expansionRightNormalizedResolventParametrix

/-- *The truncated right parametrices of an expansion, cut off in the position.* In the setting of
{name}`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight` (namespace
{name}`TauCeti.WeakParameterSymbol`), let {lean}`ψ` be a smooth real function of the position. There
is a classical symbol $`c` of order $`-d \sigma`, vanishing at the positions where $`\psi = 0`,
whose principal symbol at nonzero frequencies of norm at least {lean}`ρ` is $`\psi(x)` times the
integral of the normalized resolvent of {lean}`p`, such that for every $`N` the Balakrishnan
integral of $`\psi B_n`, {lean}`ψ` times the truncation $`B_n = \sum_{j < N} q_j` of the formal
right parametrix of $`1 - r (p + a_0 + a_1 + \cdots)`, is $`c` minus a symbol of order
$`-N - d \sigma` vanishing where $`\psi = 0`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)))
          (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp) (a := a)
            N))).coefficient =
          c.toSymbol.coefficient - e.coefficient :=
  exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionRightNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionRightNormalizedResolventParametrix
    coefficient_expansionRightNormalizedResolventParametrix hψ

/-! ### The left parametrix -/

/-- *The Balakrishnan integrals of the truncated left parametrices of an expansion are classical up
to any order.* The counterpart of
{name}`exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionRight` (namespace
{name}`TauCeti.WeakParameterSymbol`) for the truncations $`B_n = \sum_{j < N} q_j` of the formal
left parametrix of $`1 - r (p + a_0 + a_1 + \cdots)`: one classical symbol $`c` of order
$`-d \sigma`, with homogeneous terms the integrals of the $`q_j` at large frequencies and principal
symbol the integral of the normalized resolvent of {lean}`p` at nonzero frequencies of norm at least
{lean}`ρ`, is the Balakrishnan integral of every $`B_n` up to a symbol of order $`-N - d \sigma`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub_expansionLeft
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        balakrishnanIntegral hR hσ0 hσ1
            (hasParameterDecay_expansionLeftNormalizedResolventParametrix (hp := hp) (a := a) N) =
          c.toSymbol - Symbol.inclusion (by linarith [Nat.cast_nonneg (α := ℝ) N]) e :=
  exists_classicalSymbol_forall_balakrishnanIntegral_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionLeftNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionLeftNormalizedResolventParametrix
    coefficient_expansionLeftNormalizedResolventParametrix

/-- *The truncated left parametrices of an expansion, cut off in the position.* The counterpart of
{name}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight`
(namespace {name}`TauCeti.WeakParameterSymbol`) for the truncations $`B_n` of the formal left
parametrix of $`1 - r (p + a_0 + a_1 + \cdots)`: for a smooth real function {lean}`ψ` of the
position, one classical symbol $`c` of order $`-d \sigma`, vanishing where $`\psi = 0` and with
principal symbol $`\psi(x)` times the integral of the normalized resolvent of {lean}`p` at nonzero
frequencies of norm at least {lean}`ρ`, is the Balakrishnan integral of every $`\psi B_n` up to a
symbol of order $`-N - d \sigma` vanishing where $`\psi = 0`. -/
theorem exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionLeft
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      (∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) = ψ x •
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ)) ∧
      (∀ x, ψ x = 0 → ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ e : Symbol n V V (-N - d * σ),
        (∀ x, ψ x = 0 → ∀ ξ, e.coefficient (x, ξ) = 0) ∧
        (balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right
          (ofSymbol (Symbol.ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
            (hψ.smul contDiff_const)))
          (hasParameterDecay_expansionLeftNormalizedResolventParametrix (hp := hp) (a := a)
            N))).coefficient =
          c.toSymbol.coefficient - e.coefficient :=
  exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub hR hσ0 hσ1 hp
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionLeftNormalizedResolventTerms_zero q r) hpd
    hasParameterDecay_expansionLeftNormalizedResolventParametrix
    coefficient_expansionLeftNormalizedResolventParametrix hψ

end WeakParameterSymbol

end TauCeti
