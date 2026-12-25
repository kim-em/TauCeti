/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dedekind zeta function of $`\mathbb{Q}` is the Riemann zeta function

Every positive integer is the absolute norm of a unique integral ideal of $`\mathcal{O} \mathbb{Q}`
({name}`TauCeti.dedekindZetaCoeff_rat`), so {lean}`NumberField.dedekindZeta ℚ` has the same
{name}`LSeries` as $`1` ({name}`TauCeti.dedekindZeta_rat`), and agrees with {name}`riemannZeta` on
the half-plane $`\operatorname{Re} s > 1`. Since {name}`riemannZeta` is meromorphic on $`\mathbb{C}`
({name}`TauCeti.meromorphic_riemannZeta`) and analytic away from $`s = 1`, the canonical
continuation {lean}`TauCeti.LFunctions.dedekindZetaC ℚ` is the meromorphic normal form of
{name}`riemannZeta`.

At $`s = 1` both functions have a simple pole
({forward_lean (ns := TauCeti.LFunctions)}`dedekindZetaC ℚ 1 = 0` by normal-form normalization,
whereas {lean}`riemannZeta 1` is an unnormalized Hurwitz value), so the comparison is stated as an
equality of punctured germs at every $`s : \mathbb{C}` and as a value identity for $`s \ne 1`.
Punctured-germ agreement transports {name}`meromorphicOrderAt` everywhere without excluding $`1`
(and transports divisors and zero counts via the general lemmas
{name (scope := "TauCeti.Analysis.Meromorphic.Divisor")}`MeromorphicOn.divisor_congr_nhdsNE`,
{name (scope := "TauCeti.Analysis.Meromorphic.Counting.Basic")}`TauCeti.zeroCount_congr_nhdsNE`, and
{name (scope := "TauCeti.Analysis.Meromorphic.Counting.Basic")}`TauCeti.divisorCount_congr_nhdsNE`).

## Main results

* {forward}`TauCeti.LFunctions.dedekindZeta_rat_eq_riemannZeta`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_rat_eq_toMeromorphicNFOn`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_rat_eventuallyEq_riemannZeta`, and
  {forward}`TauCeti.LFunctions.dedekindZetaC_rat_eq_riemannZeta`: over $`\mathbb{Q}`,
  $`\zeta_{\mathbb{Q}}` and {forward_lean (ns := TauCeti.LFunctions)}`dedekindZetaC ℚ` identify with
  {name}`riemannZeta`.
* {forward}`TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_rat`: order transport at every
  point.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §5.
-/

public section

open Filter NumberField Set
open scoped Topology

namespace TauCeti.LFunctions

/-- *On $`\operatorname{Re} s > 1`, the Dedekind zeta function of $`\mathbb{Q}` equals the Riemann
zeta function.* -/
theorem dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta_rat, LSeries_one_eq_riemannZeta hs]

/-- *The continued Dedekind zeta function of $`\mathbb{Q}` is the meromorphic normal form of
{name}`riemannZeta`.* -/
theorem dedekindZetaC_rat_eq_toMeromorphicNFOn :
    dedekindZetaC ℚ = toMeromorphicNFOn riemannZeta univ := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_eq_toMeromorphicNFOn meromorphic_riemannZeta
    (fun s hs ↦ analyticOn_riemannZeta s fun h1 ↦ by simp [mem_singleton_iff.mp h1] at hs)
    fun _ hs ↦ (dedekindZeta_rat_eq_riemannZeta hs).symm

/-- *The continued Dedekind zeta function of $`\mathbb{Q}` has the punctured germ of
{name}`riemannZeta`* at every point of the plane, including the pole $`s = 1`. -/
theorem dedekindZetaC_rat_eventuallyEq_riemannZeta (s : ℂ) :
    dedekindZetaC ℚ =ᶠ[𝓝[≠] s] riemannZeta := by
  rw [dedekindZetaC_rat_eq_toMeromorphicNFOn]
  exact meromorphic_riemannZeta.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)

/-- *The continued Dedekind zeta function of $`\mathbb{Q}` equals {name}`riemannZeta`* at every
$`s \ne 1`. At $`s = 1` both sides have a pole, and
{name}`dedekindZetaC_rat_eventuallyEq_riemannZeta` compares their germs there. -/
theorem dedekindZetaC_rat_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC ℚ s = riemannZeta s := by
  rw [dedekindZetaC_rat_eq_toMeromorphicNFOn,
    toMeromorphicNFOn_apply_of_analyticAt meromorphic_riemannZeta (analyticOn_riemannZeta s hs)]

/-- Transports {name}`meromorphicOrderAt` from {lean}`dedekindZetaC ℚ` to {name}`riemannZeta` at
every $`s : \mathbb{C}`, including at $`s = 1`, since the two functions agree as punctured germs. -/
@[simp]
theorem meromorphicOrderAt_dedekindZetaC_rat (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC ℚ) s = meromorphicOrderAt riemannZeta s :=
  meromorphicOrderAt_congr (dedekindZetaC_rat_eventuallyEq_riemannZeta s)

end TauCeti.LFunctions
