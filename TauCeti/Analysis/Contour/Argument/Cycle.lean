/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Order
public import TauCeti.Analysis.Contour.Residue.Cycle
public import TauCeti.Analysis.Contour.Residue.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The argument principle for an arbitrary null-homologous cycle

For $`f` whose zeros and poles _in_ an open set $`U` all lie in a finite set $`S`, and a closed
absolutely continuous curve $`\gamma` in $`U` that is *null-homologous* there and avoids $`S`,

$`\int_a^b \gamma'(t) \cdot \operatorname{logDeriv}(f)(\gamma(t))\,dt = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`,

where $`n_z(\gamma)` is the generalized winding number of $`\gamma` about $`z` and
$`\operatorname{ord}` is a caller-supplied integer-valued function required to agree with
$`\operatorname{meromorphicOrderAt}(f)` only at the points of $`S` that lie in $`U` — positive at a
zero, negative at a pole. Nothing is asked of $`f` or of $`\operatorname{ord}` at a point of $`S`
outside $`U`: null-homology forces the winding number there to vanish, so its term drops out
whatever $`\operatorname{ord}` says. This is the arbitrary-cycle form of the argument principle: the
circle statement {name}`TauCeti.Contour.argumentPrinciple` fixes the contour to be a round circle
with every special point strictly inside, so each order is counted exactly once; here the contour is
any absolutely continuous loop and each order is counted with the multiplicity with which the loop
winds around it.

The proof is the classical one-liner over the two pieces the repository already has: the residue
theorem for a null-homologous cycle ({name}`TauCeti.Contour.classicalResidueTheorem_nullHomologous`)
applied to $`\operatorname{logDeriv}(f)`, whose residue at each point is the order of $`f` there
({name}`TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt`). What has to be supplied is the
input regularity of $`\operatorname{logDeriv}(f)` rather than of $`f`: on $`U \setminus S` the
logarithmic derivative is holomorphic because $`f` is analytic _and non-vanishing_ there (a zero of
$`f` is a pole of $`\operatorname{logDeriv}(f)`, which is exactly why the hypothesis asks $`S` to
collect the zeros as well as the poles), and at each point of $`S` lying in $`U` it is meromorphic
because $`f` is.

Null-homology is load-bearing, as it already is for the residue theorem: on a domain with a hole
a loop that merely avoids the zeros and poles can still see the function's behaviour in the hole,
and $`n_w(\gamma) = 0` for every $`w \notin U` is exactly the hypothesis that rules this out.

Unlike the circle statement, the hypotheses ask for genuine analyticity and non-vanishing of $`f` at
every point of $`U \setminus S`, so no pointwise "wrong value" there is tolerated. Nothing pointwise
is asked at the points of $`S` lying in $`U`, where only meromorphy is required, nor anywhere
outside $`U`. The circle proof may instead replace $`f` by its meromorphic normal form, because a
circle integral is unchanged by a change of integrand on a set codiscrete within the sphere
({name}`circleIntegral.circleIntegral_congr_codiscreteWithin`). The statements here make no such
replacement: the null-homologous residue theorem they are deduced from asks for honest
differentiability of $`\operatorname{logDeriv}(f)` on $`U \setminus S`. The divisor form
{name (scope := "TauCeti.Analysis.Contour.Argument.Divisor")}`TauCeti.Contour.argumentPrinciple_nullHomologous_divisor`
does make it, for a closed absolutely continuous curve on $`\operatorname{frontier}(K)`.

## Main results

* {forward}`TauCeti.Contour.argumentPrinciple_nullHomologous` — the argument principle for a closed
  null-homologous absolutely continuous curve:
  $`\oint_\gamma f'/f = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.
* {forward}`TauCeti.Contour.argumentPrinciple_nullHomologous_local` — the one-point case
  $`\oint_\gamma f'/f = 2\pi i \cdot n_{z_0}(\gamma) \cdot n`, the arbitrary-cycle counterpart of
  {name}`TauCeti.Contour.argumentPrinciple_local`.
* {forward}`TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd` — the zero-counting
  specialisation: for $`f` analytic on $`U` whose zeros lie in a finite $`S`,
  $`\oint_\gamma f'/f = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{analyticOrderNatAt}(f, z)`,
  the winding-weighted count of the zeros of $`f` with multiplicity.

This is the arbitrary-cycle upgrade of the circle argument principle; like the residue theorem it
rests on, its hypotheses and its proof go through the homology Cauchy theorem.

## Provenance

No formal source is vendored: the statement is assembled here from the repository's residue
theorem for a null-homologous cycle and the local residue-form of the argument principle, which
are themselves migrated from the AINTLIB LeanModularForms development (where the residue
theorem is applied to $`\operatorname{logDeriv}(f)`).

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018).
* S. Lang, _Complex Analysis_ (GTM 103), Ch. VI, §1 (the argument principle in its homology form).
-/

public section

open Set

open scoped Interval

namespace TauCeti.Contour

/-- *The argument principle for an arbitrary null-homologous cycle.* Let {lean}`U` be open,
{lean}`S` a finite set collecting every zero and pole of {lean}`f` in {lean}`U`: {lean}`f` is
analytic and non-vanishing at each point of $`U \setminus S`, and meromorphic of order
$`\operatorname{ord} s` at each $`s \in S` lying in {lean}`U`. Let {lean}`γ` be a closed absolutely
continuous curve in {lean}`U`, *null-homologous* in {lean}`U`, that *avoids* {lean}`S`. Then the
contour integral of the logarithmic derivative counts the orders, each weighted by the winding
number of {lean}`γ` about it:

$`\int_a^b \gamma'(t) \cdot \operatorname{logDeriv}(f)(\gamma(t))\,dt = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{ord}(z)`.

Since {lean}`ord` is positive at a zero and negative at a pole, this is $`2\pi i` times the number
of zeros minus poles counted with multiplicity _and_ with winding multiplicity — for a simple loop
enclosing them once, the classical zero-minus-pole count.

As in {name}`TauCeti.Contour.classicalResidueTheorem_nullHomologous`, points of {lean}`S` outside
{lean}`U` are harmless rather than excluded: null-homology forces their winding number, hence their
contribution, to vanish, so nothing is asked of {lean}`f` there. Likewise {lean}`S` may list regular
non-vanishing points of {lean}`f`, whose order is $`0`.

The round-circle case, which asks nothing pointwise of {lean}`f` because it may pass to the
meromorphic normal form, is {name}`TauCeti.Contour.argumentPrinciple`. -/
theorem argumentPrinciple_nullHomologous {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} {ord : ℂ → ℤ}
    (hU : IsOpen U) (hoff : ∀ z ∈ U, z ∉ S → AnalyticAt ℂ f z ∧ f z ≠ 0)
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s)
    (hord : ∀ s ∈ S, s ∈ U → meromorphicOrderAt f s = (ord s : WithTop ℤ))
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, γ t ∉ (↑S : Set ℂ)) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • logDeriv f (γ t)
      = 2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, windingNumber γ a b z * (ord z : ℂ) := by
  -- Off `S` the function is analytic and non-vanishing, so its logarithmic derivative is
  -- holomorphic there.
  have hdiff : DifferentiableOn ℂ (logDeriv f) (U \ (↑S : Set ℂ)) := fun z hz =>
    ((hoff z hz.1 hz.2).1.logDeriv
      (hoff z hz.1 hz.2).2).differentiableAt.differentiableWithinAt
  rw [classicalResidueTheorem_nullHomologous hU hdiff hγ hγU hclosed hγoff hnull]
  simp only [smul_eq_mul]
  rw [sum_mul_residue_logDeriv hmero hord fun s _ ↦ isNullHomologous_iff.mp hnull s]

/-- *The argument principle for a cycle around a single zero or pole.* If {lean}`z₀` is the only
point of an open {lean}`U` at which {lean}`f` fails to be analytic and non-vanishing, of order
{lean}`n` there, and {lean}`γ` is a closed absolutely continuous curve in {lean}`U`, null-homologous
in {lean}`U`, missing {lean}`z₀`, then

$`\int_a^b \gamma'(t) \cdot \operatorname{logDeriv}(f)(\gamma(t))\,dt = 2\pi i \cdot n_{z_0}(\gamma) \cdot n`.

This is the $`S = \{z_0\}` case of {name}`TauCeti.Contour.argumentPrinciple_nullHomologous`, and the
arbitrary-cycle counterpart of {name}`TauCeti.Contour.argumentPrinciple_local`: a loop winding $`k`
times around a zero of order {lean}`n` integrates $`f'/f` to $`2\pi i \cdot k \cdot n`.

Membership $`z_0 \in U` is not required, and nothing at all is asked of {lean}`f` at {lean}`z₀`
unless it holds: if {lean}`z₀` lies outside {lean}`U` then {lean}`f` is analytic and non-vanishing
on all of {lean}`U`, and null-homology makes $`n_{z_0}(\gamma)` vanish, so both sides are $`0` for
any {lean}`n`. Accordingly the meromorphy and the order hypotheses are conditional on $`z_0 \in U`,
exactly as they are in {name}`TauCeti.Contour.argumentPrinciple_nullHomologous`. -/
theorem argumentPrinciple_nullHomologous_local {f : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {n : ℤ}
    (hU : IsOpen U) (hmero : z₀ ∈ U → MeromorphicAt f z₀)
    (hn : z₀ ∈ U → meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hoff : ∀ z ∈ U, z ≠ z₀ → AnalyticAt ℂ f z ∧ f z ≠ 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, γ t ≠ z₀) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • logDeriv f (γ t)
      = 2 * (Real.pi : ℂ) * Complex.I * (windingNumber γ a b z₀ * (n : ℂ)) := by
  have key := argumentPrinciple_nullHomologous (S := {z₀}) (ord := fun _ => n) hU
    (fun z hzU hzS => hoff z hzU (by simpa using hzS))
    (fun s hs hsU => by rw [Finset.mem_singleton.mp hs] at hsU ⊢; exact hmero hsU)
    (fun s hs hsU => by rw [Finset.mem_singleton.mp hs] at hsU ⊢; exact hn hsU) hγ hγU hclosed
    (fun t ht => by simpa using hγoff t ht) hnull
  simpa using key

/-- *Winding-weighted zero counting.* Let {lean}`f` be analytic on an open {lean}`U` with all its
zeros in a finite set {lean}`S`, and let {lean}`γ` be a closed absolutely continuous curve in
{lean}`U`, null-homologous in {lean}`U`, along which {lean}`f` does not vanish. Then

$`\int_a^b \gamma'(t) \cdot \operatorname{logDeriv}(f)(\gamma(t))\,dt = 2\pi i \cdot \sum_{z \in S} n_z(\gamma) \cdot \operatorname{analyticOrderNatAt}(f, z)`:

the contour integral of $`f'/f` counts the zeros of {lean}`f` with multiplicity, each weighted by
the winding number of {lean}`γ` about it. This is the pole-free specialisation of
{name}`TauCeti.Contour.argumentPrinciple_nullHomologous`, with the orders read off by
{name}`analyticOrderNatAt` instead of by a caller-supplied $`\operatorname{ord}`.

Only the _zeros_ need be avoided, not all of {lean}`S`: {lean}`S` may list points where {lean}`f`
does not vanish, and {lean}`γ` is free to run through them, since {lean}`logDeriv f` is holomorphic
there and their order — and so their term in the sum — is $`0`.

The zeros are automatically of finite order
({name}`TauCeti.analyticOrderAt_ne_top_of_zeros_subset`): confining them to a finite set already
rules out {lean}`f` vanishing identically near a point of {lean}`U`. -/
theorem argumentPrinciple_nullHomologous_of_analyticOnNhd {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hzeros : ∀ z ∈ U, f z = 0 → z ∈ S)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hγoff : ∀ t ∈ uIcc a b, f (γ t) ≠ 0) (hnull : IsNullHomologous γ a b U) :
    ∫ t in a..b, deriv γ t • logDeriv f (γ t)
      = 2 * (Real.pi : ℂ) * Complex.I *
          ∑ z ∈ S, windingNumber γ a b z * (analyticOrderNatAt f z : ℂ) := by
  classical
  -- Discard from `S` the points where `f` does not vanish: their order is `0`, so the sum is
  -- unchanged, and what is left is a set the curve does avoid.
  rw [← Finset.sum_subset (Finset.filter_subset (f · = 0) S) fun z _ hz => ?_]
  · refine argumentPrinciple_nullHomologous (S := S.filter (f · = 0))
      (ord := fun z => (analyticOrderNatAt f z : ℤ)) hU
      (fun z hzU hzS => ⟨hf z hzU, fun h => hzS (Finset.mem_filter.mpr ⟨hzeros z hzU h, h⟩)⟩)
      (fun s _ hsU => (hf s hsU).meromorphicAt) (fun s _ hsU => ?_) hγ hγU hclosed
      (fun t ht hmem => hγoff t ht (Finset.mem_filter.mp hmem).2) hnull
    -- For an analytic function the meromorphic order is the analytic one, which is finite here.
    rw [(hf s hsU).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_zeros_subset hU hsU hzeros)]
    simp
  · have : analyticOrderNatAt f z = 0 := by
      by_contra h
      exact hz (Finset.mem_filter.mpr ⟨‹z ∈ S›, apply_eq_zero_of_analyticOrderNatAt_ne_zero h⟩)
    simp [this]

end TauCeti.Contour

end
