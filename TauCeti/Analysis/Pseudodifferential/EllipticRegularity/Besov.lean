/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.EllipticRegularity.Basic
public import TauCeti.Analysis.Pseudodifferential.BesovSpace
public import TauCeti.Analysis.Holder.Zygmund.Basic
import TauCeti.Analysis.Pseudodifferential.InteriorRegularity
import TauCeti.Analysis.Pseudodifferential.Smoothing
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior elliptic regularity on Besov and Hölder–Zygmund spaces

Let $`a` be a scalar symbol of order $`m` on $`\mathbb{R}^n`, elliptic above some radius
({name}`TauCeti.Symbol.IsEllipticAbove`), let $`\psi` be a compactly supported Schwartz function,
and let $`c` be a symbol with compact spatial support that agrees with $`a` near
$`\operatorname{tsupport}(\psi)`, for instance $`\chi(x) a(x, \xi)` for a cutoff $`\chi` equal to
$`1` near $`\operatorname{tsupport}(\psi)`. This file proves that $`\operatorname{Op}(c)` gains back
on the Besov scale $`B^s_{p,q}`, near $`\operatorname{tsupport}(\psi)`, the $`m` derivatives it
takes away, for every real $`s` and all $`1 \le p, q \le \infty`, on arbitrary tempered
distributions:

* {forward}`TauCeti.Symbol.IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`:
  *interior elliptic regularity.* If $`T` is a tempered distribution with
  $`\operatorname{Op}(c) T \in B^s_{p,q}`, then $`\psi T \in B^{s + m}_{p,q}`. No a priori
  regularity of $`T` is assumed: this is the elliptic case of
  {name}`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`, which holds for every
  symbol with a formal left parametrix and vector-valued distributions, but assumes
  $`T \in B^r_{p,q}` for some $`r`.
* {forward}`TauCeti.Symbol.IsEllipticAbove.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM`: *the
  interior estimate*
  $`\|\psi u\|_{B^{s + m}_{p,q}} \le C (\|\operatorname{Op}(c) u\|_{B^s_{p,q}} + \|u\|_{B^r_{p,q}})`
  for $`u \in B^r_{p,q}` with $`\operatorname{Op}(c) u \in B^s_{p,q}`, for all real $`r` and $`s`,
  with $`C` independent of $`u`: the elliptic case of
  {name}`TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM`, which holds for every
  symbol with a formal left parametrix.
* {forward}`TauCeti.Symbol.IsEllipticAbove.exists_smulLeftCLM_eq_toLpTop`: *the Schauder regularity
  of elliptic operators.* For $`0 < \alpha < 1` and natural numbers $`k` and $`l` with $`k + m = l`,
  if $`\operatorname{Op}(c) T` is a bounded $`C^k` function with bounded derivatives through order
  $`k` and $`\alpha`-Hölder $`k`-th derivative ({forward_lean}`TauCeti.CkHolderSpace k α`), then
  $`\psi T` is such a function of class $`C^{l,\alpha}`.

For $`p = q = \infty` the Besov spaces are the Hölder–Zygmund spaces
$`\mathcal{C}^s = B^s_{\infty,\infty}`, where operators of order $`0` need not be bounded on
$`L^{\infty}`, and at non-integer order $`k + \alpha` they are the bounded Hölder spaces
({name}`TauCeti.BesovSpace.ckHolderSpaceEquiv`). This is how the Schauder statement follows from the
Besov one. Since $`\operatorname{Op}(c) T` vanishes at positions outside the spatial support of
$`c`, the hypothesis of the Schauder statement only concerns $`\operatorname{Op}(c) T` on a compact
set.

## The argument

The local parametrix
({name}`TauCeti.Symbol.IsEllipticAbove.exists_isSmoothing_and_quantizeTempered_eq_smulLeftCLM_add`)
is a symbol $`b` of order $`-m` with compact spatial support such that

$`\operatorname{Op}(b) \operatorname{Op}(c) T = \psi T + \operatorname{Op}(r) T`

for every tempered distribution $`T`, with a smoothing symbol $`r` of compact spatial support. The
operator $`\operatorname{Op}(b)` maps $`B^s_{p,q}` into $`B^{s + m}_{p,q}`
({name}`TemperedDistribution.MemBesov.quantizeTempered`). The smoothing term
$`\operatorname{Op}(r) T` lies in every Besov space
({name}`TauCeti.Symbol.IsSmoothing.memBesov_quantizeTempered`), since it is a Schwartz function
({name}`TauCeti.Symbol.IsSmoothing.exists_hasCompactSupport_quantizeTempered_eq`) and Schwartz
functions lie in every Besov space ({name}`SchwartzMap.memBesov`). The estimate applies
{name}`TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM` to the formal left parametrix
of $`a` ({name}`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`).

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (3.32)–(3.34) (the Hölder–Zygmund mapping) and (4.6)–(4.11) (elliptic regularity
  by the parametrix).
* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.8.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped SchwartzMap Topology ENNReal NNReal ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)}

/-! ### Interior regularity -/

section Regularity

variable {a c : Symbol n ℂ ℂ m} {R : ℝ} {ψ : 𝓢(CoordinateSpace n, ℂ)} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Interior elliptic regularity on Besov spaces.* Let {lean}`a` be a scalar symbol elliptic of
order {lean}`m`, let {lean}`ψ` be a compactly supported Schwartz function, and let {lean}`c` be a
symbol with compact spatial support that agrees with {lean}`a` on a neighbourhood of
{lean}`tsupport ψ`. If $`\operatorname{Op}(c) T \in B^s_{p,q}` for a tempered distribution
{lean}`T`, then $`\psi T \in B^{s + m}_{p,q}`. For $`p = q = \infty` this is regularity on the
Hölder–Zygmund scale $`\mathcal{C}^s`. Unlike
{name}`TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`, which applies to every
symbol with a formal left parametrix, {lean}`T` is not assumed to lie in any Besov space: the
smoothing remainder of the local parametrix maps every scalar tempered distribution into every Besov
space ({name}`TauCeti.Symbol.IsSmoothing.memBesov_quantizeTempered`). -/
theorem IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered
    (ha : a.IsEllipticAbove R) (hc : c.HasCompactSpatialSupport) (hψ : HasCompactSupport ψ)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {s : ℝ} {T : 𝓢'(CoordinateSpace n, ℂ)}
    (hT : (quantizeTempered ℂ c hc.isUniform T).MemBesov φ s p q) :
    (smulLeftCLM ℂ ψ T).MemBesov φ (s + m) p q := by
  obtain ⟨b, hb, r, hr, hrS, h⟩ :=
    ha.exists_isSmoothing_and_quantizeTempered_eq_smulLeftCLM_add ℂ hc hψ hca
  have h₁ := hT.quantizeTempered hb.isUniform
  rw [h, sub_neg_eq_add] at h₁
  convert h₁.sub (hrS.memBesov_quantizeTempered hr T φ (s + m) p (one_pos.trans_le Fact.out).ne')
    using 1
  exact (add_sub_cancel_right _ _).symm

/-- *The interior elliptic estimate on Besov spaces.* Let {lean}`a` be a scalar symbol elliptic of
order {lean}`m`, let {lean}`ψ` be a compactly supported Schwartz function, and let {lean}`c` be a
symbol with compact spatial support that agrees with {lean}`a` on a neighbourhood of
{lean}`tsupport ψ`. For all real {lean}`r` and {lean}`s` there is a constant $`C` with

$`\|\psi u\|_{B^{s + m}_{p,q}} \le C (\|\operatorname{Op}(c) u\|_{B^s_{p,q}} + \|u\|_{B^r_{p,q}})`

for every $`u \in B^r_{p,q}` with $`\operatorname{Op}(c) u \in B^s_{p,q}`. Here $`f` and $`v` are
elements of $`B^s_{p,q}` and $`B^{s + m}_{p,q}` with the tempered distributions
$`\operatorname{Op}(c) u` and $`\psi u`; for scalar $`u` the latter exists by
{name}`IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`. This is the elliptic case
of {name}`TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM`, which holds for every
symbol with a formal left parametrix. -/
theorem IsEllipticAbove.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (ha : a.IsEllipticAbove R)
    (hc : c.HasCompactSpatialSupport) (hψ : HasCompactSupport ψ)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    (r s : ℝ) :
    ∃ C, ∀ (u : BesovSpace F φ r p q) (f : BesovSpace F φ s p q) (v : BesovSpace F φ (s + m) p q),
      f.toDistr = quantizeTempered F c hc.isUniform u.toDistr →
      v.toDistr = smulLeftCLM F (ψ : CoordinateSpace n → ℂ) u.toDistr →
        ‖v‖ ≤ C * (‖f‖ + ‖u‖) :=
  have ⟨_, hab, _⟩ := ha.exists_isAsymptoticSum_sharpTerm
  Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM hab hψ hc hca r s

/-- *Schauder regularity of elliptic operators.* Let {lean}`a` be a scalar symbol elliptic of order
{lean}`m`, let {lean}`ψ` be a compactly supported Schwartz function, and let {lean}`c` be a symbol
with compact spatial support that agrees with {lean}`a` on a neighbourhood of {lean}`tsupport ψ`.
Let $`0 < \alpha < 1` and let {lean}`k` and {lean}`l` be natural numbers with $`k + m = l`. If
$`\operatorname{Op}(c) T` is (the tempered distribution of) a bounded $`C^k` function with bounded
derivatives through order {lean}`k` and {lean}`α`-Hölder {lean}`k`-th derivative, then so is
$`\psi T`, with {lean}`l` in place of {lean}`k`. -/
theorem IsEllipticAbove.exists_smulLeftCLM_eq_toLpTop (ha : a.IsEllipticAbove R)
    (hc : c.HasCompactSpatialSupport) (hψ : HasCompactSupport ψ)
    (hca : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, c.coefficient (x, ξ) = a.coefficient (x, ξ))
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {k l : ℕ} (hkl : (k : ℝ) + m = l)
    {T : 𝓢'(CoordinateSpace n, ℂ)} (f : CkHolderSpace k α (CoordinateSpace n) ℂ)
    (hT : quantizeTempered ℂ c hc.isUniform T =
      BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction) :
    ∃ g : CkHolderSpace l α (CoordinateSpace n) ℂ, smulLeftCLM ℂ ψ T =
      BoundedContinuousFunction.toLpTop volume ℂ g.toBoundedContinuousFunction := by
  let φ : ContDiffBump (0 : CoordinateSpace n) := default
  have hf := (BesovSpace.ofCkHolderSpace ℂ φ k α f).memBesov_toDistr
  rw [BesovSpace.toDistr_ofCkHolderSpace, ← hT] at hf
  have hψT := ha.memBesov_smulLeftCLM_of_memBesov_quantizeTempered hc hψ hca hf
  rw [show (k : ℝ) + α + m = l + α by linarith] at hψT
  set u := hψT.toBesovSpace
  refine ⟨BesovSpace.toCkHolderSpace ℂ φ l hα0 hα1 u, ?_⟩
  rw [BesovSpace.toLpTop_toCkHolderSpace, MemBesov.toDistr_toBesovSpace]

end Regularity

end Symbol

end TauCeti
