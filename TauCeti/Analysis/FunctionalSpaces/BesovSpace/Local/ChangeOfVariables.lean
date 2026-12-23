/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.LocalRegularity
public import TauCeti.Analysis.Distribution.MicrolocalRegularity
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local
import TauCeti.Analysis.Distribution.ChangeOfVariables.Tempered
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Besov regularity under smooth changes of variables

Let $`e` be a smooth open partial homeomorphism of a finite-dimensional real inner product space
$`E` with smooth inverse, $`U` an open subset of its source and $`\Omega` an open set containing
$`e '' U`. A complex distribution $`T` on $`\Omega` pulls back to the distribution $`e^* T` on $`U`
({name}`Distribution.compCLMOfOpenPartialHomeomorph`). This file proves that being $`B^s_{p,q}` near
a point ({name}`Distribution.IsLocallyMemBesovAt`) is invariant under this pullback, for every real
$`s` and all $`1 \le p, q \le \infty`:

$`e^* T` is $`B^s_{p,q}` near $`x` if and only if $`T` is $`B^s_{p,q}` near $`e(x)`

({forward}`Distribution.isLocallyMemBesovAt_compCLMOfOpenPartialHomeomorph_iff`). For
$`p = q = \infty` this is the invariance of the local Hölder–Zygmund spaces
$`\mathcal{C}^s_{\mathrm{loc}}`, including negative orders. Since chart transitions are such maps
$`e`, this is the chart-change invariance needed to define local Besov and Zygmund regularity on
manifolds chart by chart.

## The argument

This is the argument for the Sobolev scale
({name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.ChangeOfVariables")}`Distribution.IsLocallySobolevAt.compCLMOfOpenPartialHomeomorph`),
with the Besov pullback theorem in place of the Sobolev one. Pullback along a bijection $`\Phi` of
$`E` such that $`\Phi` and $`\Phi^{-1}` are smooth with bounded derivatives of every positive order
preserves $`B^s_{p,q}` ({name}`TemperedDistribution.MemBesov.compCLM`). Near $`x`, the pullback
$`e^* T` is the tempered pullback $`\Phi^* (\chi T)` of a cut-off distribution along such a
bijection, with $`\chi` supported in any prescribed neighbourhood of $`e(x)`
({name}`Distribution.exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution`). If $`T`
is $`B^s_{p,q}` near $`e(x)`, then $`\chi T \in B^s_{p,q}` for such $`\chi`, so
$`\Phi^* (\chi T) \in B^s_{p,q}`, and $`e^* T` is $`B^s_{p,q}` near $`x`. Being $`B^s_{p,q}` near a
point is therefore an invariant notion of local regularity
({forward}`Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt`), and the converse follows
as for any such notion, by pulling back along $`e^{-1}`.

## Main results

* {forward}`Distribution.IsLocallyMemBesovAt.compCLMOfOpenPartialHomeomorph`,
  {forward}`Distribution.isLocallyMemBesovAt_compCLMOfOpenPartialHomeomorph_iff`: invariance of
  local Besov regularity under smooth changes of variables.
* {forward}`Distribution.isLocalRegularity_isLocallyMemBesovAt`,
  {forward}`Distribution.isInvariantLocalRegularity_isLocallyMemBesovAt`: being $`B^s_{p,q}` near a
  point is a notion of local regularity ({name}`Distribution.IsLocalRegularity`), invariant for
  $`1 \le q` ({name}`Distribution.IsInvariantLocalRegularity`).
* {forward}`Distribution.isInvariantMicrolocalRegularity_isLocallyMemBesovAt`: read as a notion of
  microlocal regularity independent of the covector, it is invariant as well
  ({name}`Distribution.IsInvariantMicrolocalRegularity`), so the constructions for microlocal
  regularity on vector bundles apply to it.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.10.2 (diffeomorphisms of
  $`\mathbb{R}^n` preserve the Besov spaces) and §3.2.2 (Besov spaces on manifolds, defined chart by
  chart).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Distributions ContDiff ENNReal

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {e : OpenPartialHomeomorph E E} {U Ω : Opens E}
  {he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source} {he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target}
  {hU : (U : Set E) ⊆ e.source} {hUΩ : MapsTo e U Ω}
  {φ : ContDiffBump (0 : E)} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

variable (φ p q) in
/-- Being $`B^s_{p,q}` near a point is a notion of local regularity: it is open and linear. -/
theorem isLocalRegularity_isLocallyMemBesovAt (s : ℝ) :
    IsLocalRegularity fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemBesovAt φ s p q x where
  isOpen_setOf _ T := isOpen_setOf_isLocallyMemBesovAt φ s p q T
  zero hx := isLocallyMemBesovAt_zero_iff.2 hx
  add hS hT := hS.add hT
  smul c hT := hT.smul c

variable [Fact (1 ≤ q)]

/-- *Pulling back preserves local Besov regularity.* If {lean}`T` is $`B^s_{p,q}` near {lean}`e x`,
then its pullback $`e^* T` along {lean}`e` is $`B^s_{p,q}` near {lean}`x`. -/
theorem IsLocallyMemBesovAt.compCLMOfOpenPartialHomeomorph {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}
    (hx : x ∈ U) (hT : T.IsLocallyMemBesovAt φ s p q (e x)) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemBesovAt φ s p q x := by
  -- `ψ T ∈ B^s_{p,q}` for every test function `ψ` supported in a neighbourhood `W` of `e x`.
  obtain ⟨W, hW, -, hWT⟩ := isLocallyMemBesovAt_iff.1 hT
  obtain ⟨Φ, hΦ, hΨ, N, hNU, χ, hΦb, hΨb, hxN, hχW, hT⟩ :=
    exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution he he' hU hUΩ hx hW T
  rw [← isLocallyMemBesovAt_restrictCLM_iff hNU hxN, hT]
  exact ((hWT χ hχW).compCLM hΦ hΨ (fun n hn _ ↦ hΦb n hn) (fun n hn _ ↦ hΨb n hn))
    |>.isLocallyMemBesovAt_toDistribution hxN

variable (φ p q) in
/-- For $`1 \le q`, being $`B^s_{p,q}` near a point is an invariant notion of local regularity: it
is open, linear, preserved by smooth multiples and pullback along smooth changes of variables, and
unchanged by restriction to smaller open sets. -/
theorem isInvariantLocalRegularity_isLocallyMemBesovAt (s : ℝ) :
    IsInvariantLocalRegularity
      fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemBesovAt φ s p q x where
  toIsLocalRegularity := isLocalRegularity_isLocallyMemBesovAt φ p q s
  smulLeftCLM hg hT := hT.smulLeftCLM hg
  restrictCLM_iff h _ _ hx := isLocallyMemBesovAt_restrictCLM_iff h hx
  compCLMOfOpenPartialHomeomorph _ _ _ _ _ _ hx hT := hT.compCLMOfOpenPartialHomeomorph hx

variable (φ p q) in
/-- For $`1 \le q`, being $`B^s_{p,q}` near a point, read as a notion of microlocal regularity which
does not depend on the covector, is invariant. So the constructions for invariant notions of
microlocal regularity, such as their transfer to vector bundles over manifolds, apply to local
Besov regularity. -/
theorem isInvariantMicrolocalRegularity_isLocallyMemBesovAt (s : ℝ) :
    IsInvariantMicrolocalRegularity
      fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x (_ : E) ↦ T.IsLocallyMemBesovAt φ s p q x where
  isOpen_setOf _ T := (isOpen_setOf_isLocallyMemBesovAt φ s p q T).preimage continuous_fst
  zero hx _ := isLocallyMemBesovAt_zero_iff.2 hx
  add hS hT := hS.add hT
  smul c hT := hT.smul c
  smul_covector _ hT := hT
  smulLeftCLM hg hT := hT.smulLeftCLM hg
  smulLeftCLM_iff hg hx := isLocallyMemBesovAt_smulLeftCLM_iff hg hx
  restrictCLM_iff h _ _ hx _ := isLocallyMemBesovAt_restrictCLM_iff h hx
  compCLMOfOpenPartialHomeomorph _ _ _ _ _ _ _ hx hT := hT.compCLMOfOpenPartialHomeomorph hx

/-- *Local Besov regularity is invariant under changes of variables.* The pullback $`e^* T` of a
distribution {lean}`T` along {lean}`e` is $`B^s_{p,q}` near a point $`x \in U` exactly when
{lean}`T` is $`B^s_{p,q}` near {lean}`e x`. -/
theorem isLocallyMemBesovAt_compCLMOfOpenPartialHomeomorph_iff {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}
    (hx : x ∈ U) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemBesovAt φ s p q x ↔
      T.IsLocallyMemBesovAt φ s p q (e x) :=
  (isInvariantLocalRegularity_isLocallyMemBesovAt φ p q s).compCLMOfOpenPartialHomeomorph_iff hx

end Distribution
