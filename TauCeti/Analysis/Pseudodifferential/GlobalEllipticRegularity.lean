/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
public import TauCeti.Analysis.Pseudodifferential.UniformSobolev
import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic estimates and regularity on all of $`\mathbb{R}^n` for uniform symbols

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` with values in the continuous
$`\mathbb{C}`-linear maps from $`V` to $`W`, for complex Hilbert spaces $`V` and $`W`, whose
estimates hold uniformly in the position ({name}`TauCeti.Symbol.IsUniform`) and which is uniformly
elliptic above some radius: $`\|a(x, \xi)^{-1}\| \le C \langle\xi\rangle^{-m}` for $`\|\xi\| \ge R`,
with $`C` and $`R` independent of $`x` ({name}`TauCeti.Symbol.IsUniformlyEllipticAbove`). Its
quantization $`\operatorname{Op}(a)` extends to bounded operators
$`T : H^s(\mathbb{R}^n; V) \to H^{s - m}(\mathbb{R}^n; W)` for every real $`s`
({name}`TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`). This file proves the elliptic
estimate and elliptic regularity for these operators on the whole space, with no cutoff:

* {forward}`TauCeti.Symbol.IsUniformlyEllipticAbove.exists_norm_le`: *the global elliptic estimate.*
  For all real $`r \le s` there is a constant $`C` with

  $`\|u\|_{H^s} \le C (\|T u\|_{H^{s - m}} + \|u\|_{H^r})` for all $`u \in H^s(\mathbb{R}^n; V)`.

* {forward}`TauCeti.Symbol.IsUniformlyEllipticAbove.memSobolev_toDistr_of_memSobolev`: *global
  elliptic regularity.* If $`u \in H^t` and $`T u \in H^{s - m}`, then $`u \in H^s`, for all real
  $`s` and $`t`.
* {forward}`TauCeti.Symbol.IsUniformlyEllipticAbove.exists_contDiff_of_forall_memSobolev`:
  *hypoellipticity.* If $`u \in H^t` and $`T u` lies in every $`H^{\sigma}`, for instance if
  $`T u = 0`, then $`u` is a smooth function.

The interior versions
{name (scope := "TauCeti.Analysis.Pseudodifferential.InteriorEstimate")}`TauCeti.Symbol.IsEllipticAbove.exists_norm_smulLeftCLM_le`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.EllipticRegularity.Basic")}`TauCeti.Symbol.IsEllipticAbove.memSobolev_smulLeftCLM`
only need ellipticity above a radius on a compact set of positions, and conclude for $`\varphi u`
with a compactly supported cutoff $`\varphi`, with constants depending on $`\varphi`. The
lower-order term $`\|u\|_{H^r}` cannot be dropped, since a uniformly elliptic operator may have a
kernel: for a smooth compactly supported $`\psi` equal to $`1` near $`0`, the symbol
$`1 - \psi(\xi)` is uniformly elliptic of order $`0`, and its quantization, a Fourier multiplier,
vanishes on the nonzero Schwartz functions whose Fourier transforms are supported in a small enough
ball around $`0`.

## Proof outline

The uniform parametrix
({name}`TauCeti.Symbol.IsUniformlyEllipticAbove.exists_quantizeUniformCLM_comp_eq_id_add`) is a
uniform symbol $`b` of order $`-m` with
$`\operatorname{Op}(b) \operatorname{Op}(a) = 1 + \operatorname{Op}(r)` on Schwartz space, for a
uniformly smoothing symbol $`r`. Both $`\operatorname{Op}(b) : H^{s - m} \to H^s` and
$`\operatorname{Op}(r) : H^r \to H^s` are bounded, for all real $`r` and $`s`
({name}`TauCeti.Symbol.IsUniformlySmoothing.hasSobolevExtension_quantizeUniformCLM`), and by density
of the Schwartz functions the identity $`u = \operatorname{Op}(b)(T u) - \operatorname{Op}(r) u`
holds on every $`H^t`, as an identity of tempered distributions. For $`u \in H^s` this gives the
estimate. For $`u \in H^t` with $`T u \in H^{s - m}`, the first term lies in $`H^s` and so does the
second, because $`r` is smoothing; Sobolev realizations of $`\operatorname{Op}(b)` at different
orders agree as maps of tempered distributions ({name}`SchwartzMap.toDistr_apply_congr_of_comp_eq`).

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (4.6)–(4.11).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open scoped SchwartzMap BesselPotentialSpace ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m R : ℝ} {a : Symbol n V W m}

/-! ### The global elliptic estimate -/

/-- *The global elliptic estimate.* Let {lean}`a` be a symbol of order {lean}`m` whose estimates
hold uniformly in the position and which is uniformly elliptic above some radius, and let
$`T : H^s \to H^{s - m}` be the bounded operator extending $`\operatorname{Op}(a)` from Schwartz
functions. For every real $`r \le s` there is a constant $`C` with

$`\|u\|_{H^s} \le C (\|T u\|_{H^{s - m}} + \|u\|_{H^r})`

for all $`u \in H^s(\mathbb{R}^n; V)`. No cutoff in the position is needed. -/
theorem IsUniformlyEllipticAbove.exists_norm_le (ha : a.IsUniformlyEllipticAbove R)
    (hau : a.IsUniform) {r s : ℝ} (hrs : r ≤ s)
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, W)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM s 2 =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 ∘L quantizeUniformCLM a hau) :
    ∃ C, ∀ u : H^{s}(CoordinateSpace n, V),
      ‖u‖ ≤ C * (‖T u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
  obtain ⟨b, hb, ⟨q, hq, hbar⟩, -⟩ := ha.exists_quantizeUniformCLM_comp_eq_id_add hau
  obtain ⟨B, hB⟩ := SchwartzMap.hasSobolevExtension_iff.1 <|
    hasSobolevExtension_quantizeUniformCLM b hb (s - m)
  obtain ⟨Q, hQ⟩ := SchwartzMap.hasSobolevExtension_iff.1 <|
    hq.hasSobolevExtension_quantizeUniformCLM r s
  have hQ' : (Q ∘L BesselPotentialSpace.inclusion hrs) ∘L
      SchwartzMap.toBesselPotentialSpaceCLM s 2 =
        SchwartzMap.toBesselPotentialSpaceCLM s 2 ∘L quantizeUniformCLM q hq.isUniform := by
    rw [← hQ]
    ext1 w
    simp
  refine ⟨‖B‖ + ‖Q‖, fun u ↦ ?_⟩
  -- `u + Op(q) u = Op(b) (T u)` as tempered distributions.
  have hu : ‖u + Q (BesselPotentialSpace.inclusion hrs u)‖ ≤ ‖B (T u)‖ :=
    BesselPotentialSpace.norm_le_of_toDistr_eq (by linarith) (by
      rw [toDistr_apply_apply_eq_add_of_comp_eq_id_add ENNReal.ofNat_ne_top hbar hT hB hQ' u,
        ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_add])
  calc ‖u‖ = ‖(u + Q (BesselPotentialSpace.inclusion hrs u)) -
        Q (BesselPotentialSpace.inclusion hrs u)‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖B‖ * ‖T u‖ + ‖Q‖ * ‖BesselPotentialSpace.inclusion hrs u‖ :=
        (norm_sub_le _ _).trans (add_le_add (hu.trans (B.le_opNorm _)) (Q.le_opNorm _))
    _ ≤ (‖B‖ + ‖Q‖) * (‖T u‖ + ‖BesselPotentialSpace.inclusion hrs u‖) := by
        nlinarith [norm_nonneg B, norm_nonneg Q, norm_nonneg (T u),
          norm_nonneg (BesselPotentialSpace.inclusion hrs u)]

/-! ### Global elliptic regularity -/

/-- *Global elliptic regularity.* Let {lean}`a` be a symbol of order {lean}`m` whose estimates hold
uniformly in the position and which is uniformly elliptic above some radius, and let
$`T : H^t \to H^{t - m}` be the bounded operator extending $`\operatorname{Op}(a)` from Schwartz
functions. If $`u \in H^t(\mathbb{R}^n; V)` and $`T u \in H^{s - m}`, then $`u \in H^s`, for all
real {lean}`s` and {lean}`t`. -/
theorem IsUniformlyEllipticAbove.memSobolev_toDistr_of_memSobolev
    (ha : a.IsUniformlyEllipticAbove R) (hau : a.IsUniform) {s t : ℝ}
    {T : H^{t}(CoordinateSpace n, V) →L[ℂ] H^{t - m}(CoordinateSpace n, W)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM t 2 =
      SchwartzMap.toBesselPotentialSpaceCLM (t - m) 2 ∘L quantizeUniformCLM a hau)
    {u : H^{t}(CoordinateSpace n, V)} (hu : (T u).toDistr.MemSobolev (s - m) 2) :
    u.toDistr.MemSobolev s 2 := by
  obtain ⟨b, hb, ⟨q, hq, hbar⟩, -⟩ := ha.exists_quantizeUniformCLM_comp_eq_id_add hau
  obtain ⟨B, hB⟩ := SchwartzMap.hasSobolevExtension_iff.1 <|
    hasSobolevExtension_quantizeUniformCLM b hb (t - m)
  obtain ⟨B', hB'⟩ := SchwartzMap.hasSobolevExtension_iff.1 <|
    hasSobolevExtension_quantizeUniformCLM b hb (s - m)
  obtain ⟨Q, hQ⟩ := SchwartzMap.hasSobolevExtension_iff.1 <|
    hq.hasSobolevExtension_quantizeUniformCLM t s
  -- `u = Op(b) (T u) - Op(q) u`, where `Op(b) (T u)` only depends on the tempered distribution
  -- `T u ∈ H^{s - m}`, and `Op(q) u ∈ H^s`.
  have hBv : (B (T u)).toDistr = (B' hu.toBesselPotentialSpace).toDistr :=
    SchwartzMap.toDistr_apply_congr_of_comp_eq ENNReal.ofNat_ne_top hB hB'
      hu.toBesselPotentialSpace_toDistr.symm
  have hid : u.toDistr = (B' hu.toBesselPotentialSpace).toDistr - (Q u).toDistr := by
    rw [← hBv, toDistr_apply_apply_eq_add_of_comp_eq_id_add ENNReal.ofNat_ne_top hbar hT hB hQ u,
      add_sub_cancel_right]
  rw [hid]
  exact (BesselPotentialSpace.memSobolev_toDistr_of_eq _ (by ring)).sub
    (BesselPotentialSpace.memSobolev_toDistr _)

/-- *Hypoellipticity of uniformly elliptic operators.* Let {lean}`a` be a symbol of order {lean}`m`
whose estimates hold uniformly in the position and which is uniformly elliptic above some radius,
and let $`T : H^t \to H^{t - m}` be the bounded operator extending $`\operatorname{Op}(a)` from
Schwartz functions. If $`u \in H^t(\mathbb{R}^n; V)` and {lean}`T u` lies in every $`H^{\sigma}`,
for instance if {lean}`T u = 0`, then {lean}`u` is a smooth function $`g`: it pairs with every
Schwartz function $`\psi` as $`\int \psi \bullet g`. -/
theorem IsUniformlyEllipticAbove.exists_contDiff_of_forall_memSobolev
    (ha : a.IsUniformlyEllipticAbove R) (hau : a.IsUniform) {t : ℝ}
    {T : H^{t}(CoordinateSpace n, V) →L[ℂ] H^{t - m}(CoordinateSpace n, W)}
    (hT : T ∘L SchwartzMap.toBesselPotentialSpaceCLM t 2 =
      SchwartzMap.toBesselPotentialSpaceCLM (t - m) 2 ∘L quantizeUniformCLM a hau)
    {u : H^{t}(CoordinateSpace n, V)} (hu : ∀ σ : ℝ, (T u).toDistr.MemSobolev σ 2) :
    ∃ g : CoordinateSpace n → V, ContDiff ℝ ∞ g ∧ ∀ ψ : 𝓢(CoordinateSpace n, ℂ),
      u.toDistr ψ = ∫ x, ψ x • g x :=
  TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev fun s ↦
    ha.memSobolev_toDistr_of_memSobolev hau hT (hu (s - m))

end Symbol

end TauCeti
