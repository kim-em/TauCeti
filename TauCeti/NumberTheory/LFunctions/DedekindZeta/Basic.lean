/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.Analysis.Meromorphic.Continuation.Conjugate
import scripts.DocRoles

set_option doc.verso true

/-!
# The continued Dedekind zeta function

Mathlib's {name}`NumberField.dedekindZeta` $`K` is the Dirichlet series
$`\sum_{\mathfrak{a}} N\mathfrak{a}^{-s}` over the nonzero integral ideals of $`\mathcal{O} K`, and
its values are only meaningful on $`\operatorname{Re} s > 1`, where the series converges.
{forward}`TauCeti.LFunctions.dedekindZetaC` $`K` is its canonical meromorphic continuation
({name}`TauCeti.meromorphicContinuation`): the function in meromorphic normal form on the whole
plane that agrees with $`\zeta_K` on $`\operatorname{Re} s > 1`, and $`0` if there is none. Two such
functions agreeing on a half-plane agree everywhere, so the continued function is well defined, and
every statement about $`\zeta_K` off the half-plane of convergence, such as a factorization through
other L-functions, is a statement about {forward}`TauCeti.LFunctions.dedekindZetaC` $`K`.

## Main definitions

* {forward}`TauCeti.LFunctions.dedekindZetaC`: the continued Dedekind zeta function.

## Main results

* {forward}`TauCeti.LFunctions.dedekindZetaC_conj`: reflection symmetry
  $`\operatorname{dedekindZetaC}(K, \operatorname{conj}(s)) = \operatorname{conj}(\operatorname{dedekindZetaC}(K, s))`.
* {forward}`TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC`: it is in meromorphic normal form on
  $`\mathbb{C}`.
* {forward}`TauCeti.LFunctions.meromorphic_dedekindZetaC`: it is meromorphic on $`\mathbb{C}`.
* {forward}`TauCeti.LFunctions.analyticOnNhd_dedekindZetaC`: it is holomorphic on
  $`\operatorname{Re} s > 1`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §5.
-/

public section
noncomputable section

open Set

namespace TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

/-- *The continued Dedekind zeta function* of a number field {lean}`K`: the canonical meromorphic
continuation from $`\operatorname{Re} s > 1` of Mathlib's {lean}`NumberField.dedekindZeta K`. It
agrees with $`\zeta_K` on $`\operatorname{Re} s > 1` once a continuation to the plane exists
({name}`meromorphicContinuation_eqOn`), and is $`0` otherwise. -/
def dedekindZetaC : ℂ → ℂ :=
  meromorphicContinuation 1 (NumberField.dedekindZeta K)

/-- The defining equation of the continued Dedekind zeta function, through which the general
results on {name}`meromorphicContinuation` apply to it. -/
theorem dedekindZetaC_def :
    dedekindZetaC K = meromorphicContinuation 1 (NumberField.dedekindZeta K) := (rfl)

open scoped ComplexConjugate in
/-- *Reflection symmetry of the continued Dedekind zeta function*:
{lean}`dedekindZetaC K (conj s) = conj (dedekindZetaC K s)` for every $`s : \mathbb{C}`, including
at its pole $`s = 1` where both sides are zero. -/
@[simp]
theorem dedekindZetaC_conj (s : ℂ) :
    dedekindZetaC K (conj s) = conj (dedekindZetaC K s) := by
  have hseries : conj ∘ NumberField.dedekindZeta K ∘ conj = NumberField.dedekindZeta K := by
    funext z
    simp only [Function.comp_apply, NumberField.dedekindZeta_conj, Complex.conj_conj]
  simpa only [dedekindZetaC_def, hseries, Function.comp_apply, Complex.conj_conj] using
    congrFun (meromorphicContinuation_conj_conj 1 (NumberField.dedekindZeta K)) (conj s)

/-- The continued Dedekind zeta function is in meromorphic normal form on the plane. -/
theorem meromorphicNFOn_dedekindZetaC : MeromorphicNFOn (dedekindZetaC K) univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- The continued Dedekind zeta function is meromorphic on the plane. -/
@[fun_prop]
theorem meromorphic_dedekindZetaC : Meromorphic (dedekindZetaC K) :=
  meromorphicOn_univ.mp (meromorphicNFOn_dedekindZetaC K).meromorphicOn

/-- The continued Dedekind zeta function is holomorphic on $`\operatorname{Re} s > 1`. -/
theorem analyticOnNhd_dedekindZetaC : AnalyticOnNhd ℂ (dedekindZetaC K) {s | 1 < s.re} :=
  analyticOnNhd_meromorphicContinuation (analyticOnNhd_dedekindZeta K)

end TauCeti.LFunctions
