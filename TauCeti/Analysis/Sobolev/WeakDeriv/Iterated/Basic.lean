/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated weak directional derivatives

For directions $`v : \operatorname{Fin}(n) \to E`, a locally integrable $`u' : E \to F` is a weak
derivative of $`u` along $`v` on an open set $`\Omega`
({forward}`TauCeti.HasWeakIteratedLineDerivOn`) when

$`\int (\partial_{v(0)} \cdots \partial_{v(n-1)} \varphi) \cdot u \, d\mu = (-1)^n \int \varphi \cdot u' \, d\mu`

for every real test function $`\varphi` on $`\Omega`. Taking coordinate vectors with multiplicities,
this is the weak partial derivative $`\partial^\alpha u` for a multi-index $`\alpha` of order $`n`.
It concerns one derivative of order $`n` at a time: unlike an iteration of
{name}`TauCeti.HasWeakLineDerivOn`, it assumes nothing about the intermediate derivatives. The fibre
$`F` is an arbitrary real Banach space.

The definition follows {name}`TauCeti.HasWeakLineDerivOn`, the case $`n = 1`: completeness of $`F`
and local integrability are part of the definition, and $`\mu` is an arbitrary measure. Iterated
weak derivatives are unique almost everywhere on $`\Omega`
({forward}`TauCeti.HasWeakIteratedLineDerivOn.ae_eq`), linear, commute with continuous linear maps
and finite sums ({forward}`TauCeti.HasWeakIteratedLineDerivOn.clm_comp`,
{forward}`TauCeti.HasWeakIteratedLineDerivOn.sum`), and compose with first-order weak derivatives on
either side ({forward}`TauCeti.HasWeakIteratedLineDerivOn.cons`,
{forward}`TauCeti.HasWeakIteratedLineDerivOn.snoc`). Conversely, the first direction can be peeled
off using {forward}`TauCeti.HasWeakIteratedLineDerivOn.of_cons`. They are multilinear in the
directions: those along the words in a finite basis of $`E` determine all of them
({forward}`Module.Basis.hasWeakIteratedLineDerivOn_of_forall`). For an additive Haar measure, a
$`C^n` function on $`\Omega` has its classical iterated derivative as iterated weak derivative
({forward}`ContDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv`).

On the whole space, for $`u \in L^p` and $`u' \in L^q` with $`1 \le p, q \le \infty` and a measure
of temperate growth on a finite-dimensional space, testing against compactly supported smooth
functions is equivalent to testing against all real Schwartz functions
({forward}`TauCeti.hasWeakIteratedLineDerivOn_top_iff_schwartzMap`). Both sides of the identity are
continuous in the Schwartz topology and compactly supported Schwartz functions are dense. This is
how weak derivatives of Bochner functions on $`\mathbb{R}^d` are compared with derivatives of
tempered distributions and Fourier multipliers.

## Main declarations

* {forward}`TauCeti.HasWeakIteratedLineDerivOn`: the iterated weak derivative along
  $`v : \operatorname{Fin}(n) \to E`.
* {forward}`TauCeti.hasWeakIteratedLineDerivOn_iff`: the defining identity for unbundled test
  functions, with the iterated Fréchet derivative
  $`\operatorname{iteratedFDeriv}(\mathbb{R}, n, \varphi, x, v)`.
* {forward}`TauCeti.hasWeakIteratedLineDerivOn_fin_zero_iff` and
  {forward}`TauCeti.hasWeakIteratedLineDerivOn_one_iff`: orders zero and one.
* {forward}`TauCeti.HasWeakIteratedLineDerivOn.ae_eq`: uniqueness almost everywhere on $`\Omega`.
* {forward}`TauCeti.HasWeakIteratedLineDerivOn.cons`,
  {forward}`TauCeti.HasWeakIteratedLineDerivOn.snoc`: composition with a first-order weak
  derivative.
* {forward}`TauCeti.HasWeakIteratedLineDerivOn.of_cons` and
  {forward}`TauCeti.HasWeakIteratedLineDerivOn.hasWeakLineDerivOn_of_snoc`: the respective
  converses, peeling off the first or last direction.
* {forward}`Module.Basis.hasWeakIteratedLineDerivOn_of_forall`: the iterated weak derivatives along
  the words in a finite basis give those along all directions.
* {forward}`ContDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv`: a $`C^n` function has its
  classical iterated derivative as iterated weak derivative.
* {forward}`TauCeti.hasWeakIteratedLineDerivOn_top_iff_schwartzMap`: Schwartz tests on the whole
  space.

## References

* L. C. Evans, _Partial Differential Equations_, Section 5.2.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Section 2.5 (weak derivatives of Bochner functions).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace LineDeriv
open scoped ContDiff Distributions SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ} {v : Fin n → E}

section Defs

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- {lean}`HasWeakIteratedLineDerivOn μ Ω u u' v` says that {lean}`u'` is a *weak derivative* of
{lean}`u` along the directions {lean}`v : Fin n → E` on the open set {lean}`Ω`, relative to
{lean}`μ`: the codomain {lean}`F` is complete, {lean}`u` and {lean}`u'` are locally integrable on
{lean}`Ω`, and

$`\int (\partial^{v} \varphi) \cdot u \, d\mu = (-1)^n \int \varphi \cdot u' \, d\mu`

for every test function $`\varphi : \mathcal{D}(\Omega, \mathbb{R})`, where
$`\partial^{v} \varphi = \partial_{v(0)} \cdots \partial_{v(n-1)} \varphi`. For coordinate
directions with multiplicities this is the weak partial derivative $`\partial^\alpha u` of order
{lean}`n`. The intermediate derivatives are not required to exist.

As in {name}`TauCeti.HasWeakLineDerivOn`, which is the case $`n = 1`
({forward}`TauCeti.hasWeakIteratedLineDerivOn_one_iff`), completeness and local integrability are
part of the definition so that the identity is not satisfied through junk values of the integral. -/
def HasWeakIteratedLineDerivOn (μ : Measure E) (Ω : Opens E) (u u' : E → F) (v : Fin n → E) :
    Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ =
      (-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • u' x ∂μ

/-- The constructor-and-eliminator form of {name}`TauCeti.HasWeakIteratedLineDerivOn`, using bundled
test functions. The definition is sealed by the module system, so downstream modules use this
theorem rather than unfolding it. -/
theorem hasWeakIteratedLineDerivOn_iff_testFunction :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔
      CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ =
          (-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • u' x ∂μ :=
  Iff.rfl

/-- The codomain of an iterated weak derivative is complete; use as
{tactic}`have := h.completeSpace`. -/
theorem HasWeakIteratedLineDerivOn.completeSpace (h : HasWeakIteratedLineDerivOn μ Ω u u' v) :
    CompleteSpace F := h.1

/-- A function with an iterated weak derivative on {lean}`Ω` is locally integrable on {lean}`Ω`. -/
theorem HasWeakIteratedLineDerivOn.locallyIntegrableOn
    (h : HasWeakIteratedLineDerivOn μ Ω u u' v) : LocallyIntegrableOn u Ω μ := h.2.1

/-- An iterated weak derivative on {lean}`Ω` is locally integrable on {lean}`Ω`. -/
theorem HasWeakIteratedLineDerivOn.locallyIntegrableOn_deriv
    (h : HasWeakIteratedLineDerivOn μ Ω u u' v) : LocallyIntegrableOn u' Ω μ := h.2.2.1

/-- The integration-by-parts identity defining an iterated weak derivative. -/
theorem HasWeakIteratedLineDerivOn.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul
    (h : HasWeakIteratedLineDerivOn μ Ω u u' v) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ = (-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • u' x ∂μ :=
  h.2.2.2 φ

/-- The defining identity of an iterated weak derivative, stated for unbundled test functions and
the iterated Fréchet derivative: for a complete {lean}`F` and locally integrable {lean}`u` and
{lean}`u'`, {lean}`u'` is the weak derivative of {lean}`u` along {lean}`v` exactly when the identity
holds for every smooth compactly supported function with support inside {lean}`Ω`. -/
theorem hasWeakIteratedLineDerivOn_iff [CompleteSpace F] (hu : LocallyIntegrableOn u Ω μ)
    (hu' : LocallyIntegrableOn u' Ω μ) :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x, iteratedFDeriv ℝ n φ x v • u x ∂μ = (-1 : ℝ) ^ n • ∫ x, φ x • u' x ∂μ := by
  simp_rw [hasWeakIteratedLineDerivOn_iff_testFunction,
    TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv]
  exact ⟨fun h φ hφ hφc hφs => h.2.2.2 ⟨φ, hφ, hφc, hφs⟩,
    fun h => ⟨‹_›, hu, hu', fun φ => h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset⟩⟩

/-- An iterated weak derivative on {lean}`Ω` is one on every smaller open set. -/
theorem HasWeakIteratedLineDerivOn.mono {Ω' : Opens E} (h : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (hΩ : Ω' ≤ Ω) : HasWeakIteratedLineDerivOn μ Ω' u u' v := by
  have := h.completeSpace
  refine (hasWeakIteratedLineDerivOn_iff (h.locallyIntegrableOn.mono_set hΩ)
    (h.locallyIntegrableOn_deriv.mono_set hΩ)).2 fun φ hφ hφc hφs => ?_
  exact (hasWeakIteratedLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h φ
    hφ hφc (hφs.trans hΩ)

/-- Every locally integrable function is its own derivative of order zero. -/
theorem hasWeakIteratedLineDerivOn_self [CompleteSpace F] (hu : LocallyIntegrableOn u Ω μ)
    (v : Fin 0 → E) : HasWeakIteratedLineDerivOn μ Ω u u v :=
  ⟨‹_›, hu, hu, fun φ => by simp⟩

/-- The iterated weak derivative along a single direction is the weak directional derivative. -/
@[simp]
theorem hasWeakIteratedLineDerivOn_one_iff (v : Fin 1 → E) :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔ HasWeakLineDerivOn μ Ω u u' (v 0) := by
  simp [hasWeakIteratedLineDerivOn_iff_testFunction, hasWeakLineDerivOn_iff_testFunction,
    TestFunction.lineDerivOp_apply]

/-- *A weak directional derivative followed by an iterated one.* If {lean}`u₁` is the weak
derivative of {lean}`u` in the direction {lean}`w` and {lean}`u₂` is the weak derivative of
{lean}`u₁` along {lean}`v`, then {lean}`u₂` is the weak derivative of {lean}`u` along
{forward_lean}`Fin.cons w v`. -/
theorem HasWeakIteratedLineDerivOn.cons {u₁ u₂ : E → F} {w : E}
    (h₁ : HasWeakLineDerivOn μ Ω u u₁ w) (h₂ : HasWeakIteratedLineDerivOn μ Ω u₁ u₂ v) :
    HasWeakIteratedLineDerivOn μ Ω u u₂ (Fin.cons w v) := by
  refine ⟨h₂.completeSpace, h₁.locallyIntegrableOn, h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  rw [iteratedLineDerivOp_succ_left, Fin.cons_zero, Fin.tail_cons]
  simp_rw [TestFunction.lineDerivOp_apply]
  rw [h₁.integral_lineDeriv_smul_eq_neg_integral_smul,
    h₂.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul, pow_succ, mul_neg_one, neg_smul]

/-- *Peeling off the first direction.* If {lean}`u₁` is the weak derivative of {lean}`u` in
direction {lean}`w`, an iterated weak derivative of {lean}`u` along {forward_lean}`Fin.cons w v` is
an iterated weak derivative of {lean}`u₁` along {lean}`v`. No intermediate derivatives along
{lean}`v` are required. -/
theorem HasWeakIteratedLineDerivOn.of_cons {u₁ u₂ : E → F} {w : E}
    (h₂ : HasWeakIteratedLineDerivOn μ Ω u u₂ (Fin.cons w v))
    (h₁ : HasWeakLineDerivOn μ Ω u u₁ w) :
    HasWeakIteratedLineDerivOn μ Ω u₁ u₂ v := by
  refine ⟨h₂.completeSpace, h₁.locallyIntegrableOn_deriv, h₂.locallyIntegrableOn_deriv,
    fun φ => ?_⟩
  have h := h₂.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ
  rw [iteratedLineDerivOp_succ_left, Fin.cons_zero, Fin.tail_cons] at h
  simp_rw [TestFunction.lineDerivOp_apply] at h
  rw [h₁.integral_lineDeriv_smul_eq_neg_integral_smul, pow_succ, mul_neg_one, neg_smul] at h
  exact neg_injective h

/-- A continuous real-linear map commutes with iterated weak differentiation. -/
theorem HasWeakIteratedLineDerivOn.clm_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [OpensMeasurableSpace E]
    (h : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (L : F →L[ℝ] G) :
    HasWeakIteratedLineDerivOn μ Ω (fun x => L (u x)) (fun x => L (u' x)) v := by
  have := h.completeSpace
  refine ⟨‹CompleteSpace G›, L.locallyIntegrableOn_comp h.locallyIntegrableOn,
    L.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv, fun φ => ?_⟩
  calc ∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • L (u x) ∂μ
      = L (∫ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x • u x ∂μ) := by
        rw [← L.integral_comp_comm ((∂^{v} φ).integrable_smul h.locallyIntegrableOn)]
        simp
    _ = L ((-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • u' x ∂μ) := by
        rw [h.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ]
    _ = (-1 : ℝ) ^ n • ∫ x, (φ : E → ℝ) x • L (u' x) ∂μ := by
        rw [map_smul, ← L.integral_comp_comm (φ.integrable_smul h.locallyIntegrableOn_deriv)]
        simp

/-- *An iterated weak derivative followed by a weak directional one.* If {lean}`u₁` is the weak
derivative of {lean}`u` along {lean}`v` and {lean}`u₂` is the weak derivative of {lean}`u₁` in the
direction {lean}`w`, then {lean}`u₂` is the weak derivative of {lean}`u` along
{forward_lean}`Fin.snoc v w`. -/
theorem HasWeakIteratedLineDerivOn.snoc {u₁ u₂ : E → F} {w : E}
    (h₁ : HasWeakIteratedLineDerivOn μ Ω u u₁ v) (h₂ : HasWeakLineDerivOn μ Ω u₁ u₂ w) :
    HasWeakIteratedLineDerivOn μ Ω u u₂ (Fin.snoc v w) := by
  refine ⟨h₂.completeSpace, h₁.locallyIntegrableOn, h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last,
    h₁.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul]
  simp_rw [TestFunction.lineDerivOp_apply]
  rw [h₂.integral_lineDeriv_smul_eq_neg_integral_smul, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- *Peeling off the last direction.* If {lean}`u₁` is the weak derivative of {lean}`u` along
{lean}`v` and {lean}`u₂` is the weak derivative of {lean}`u` along {forward_lean}`Fin.snoc v w`,
then {lean}`u₂` is the weak derivative of {lean}`u₁` in the direction {lean}`w`. This is the
converse of {name}`TauCeti.HasWeakIteratedLineDerivOn.snoc`. -/
theorem HasWeakIteratedLineDerivOn.hasWeakLineDerivOn_of_snoc {u₁ u₂ : E → F} {w : E}
    (h₁ : HasWeakIteratedLineDerivOn μ Ω u u₁ v)
    (h₂ : HasWeakIteratedLineDerivOn μ Ω u u₂ (Fin.snoc v w)) :
    HasWeakLineDerivOn μ Ω u₁ u₂ w := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨h₂.completeSpace, h₁.locallyIntegrableOn_deriv,
    h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  have e₁ := h₁.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul (∂_{w} φ)
  have e₂ := h₂.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ
  rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last, e₁, pow_succ, mul_neg_one,
    neg_smul, ← smul_neg] at e₂
  simpa only [TestFunction.lineDerivOp_apply] using
    smul_right_injective F (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) e₂

/-- *The order of the directions does not matter.* An iterated weak derivative along {lean}`v` is
one along every reordering $`v \circ \sigma`. -/
theorem HasWeakIteratedLineDerivOn.comp_perm (h : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (σ : Equiv.Perm (Fin n)) : HasWeakIteratedLineDerivOn μ Ω u u' (v ∘ σ) := by
  have := h.completeSpace
  refine (hasWeakIteratedLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).2
    fun φ hφ hφc hφs => ?_
  simp_rw [hφ.contDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness_le (by simp) v σ]
  exact (hasWeakIteratedLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h φ
    hφ hφc hφs

/-- Reordering the directions does not change the iterated weak derivative. -/
@[simp]
theorem hasWeakIteratedLineDerivOn_comp_perm_iff (σ : Equiv.Perm (Fin n)) :
    HasWeakIteratedLineDerivOn μ Ω u u' (v ∘ σ) ↔ HasWeakIteratedLineDerivOn μ Ω u u' v :=
  ⟨fun h => by simpa [Function.comp_assoc] using h.comp_perm σ.symm, fun h => h.comp_perm σ⟩

/-- Weak differentiation along {lean}`v` commutes with multiplication by a scalar. -/
theorem HasWeakIteratedLineDerivOn.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (h : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (c : 𝕜) : HasWeakIteratedLineDerivOn μ Ω (c • u) (c • u') v := by
  refine ⟨h.completeSpace, fun x hx => (h.locallyIntegrableOn x hx).smul c,
    fun x hx => (h.locallyIntegrableOn_deriv x hx).smul c, fun φ => ?_⟩
  simp only [Pi.smul_apply, smul_comm _ c, integral_smul,
    h.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ]

/-- Weak differentiation along {lean}`v` commutes with negation. -/
theorem HasWeakIteratedLineDerivOn.neg (h : HasWeakIteratedLineDerivOn μ Ω u u' v) :
    HasWeakIteratedLineDerivOn μ Ω (-u) (-u') v := by
  simpa only [neg_one_smul] using h.const_smul (-1 : ℝ)

/-- The zero function has iterated weak derivative $`0` along every family of directions. -/
@[simp]
theorem hasWeakIteratedLineDerivOn_zero [CompleteSpace F] :
    HasWeakIteratedLineDerivOn μ Ω (0 : E → F) (0 : E → F) v :=
  ⟨‹_›, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ => by simp⟩

end Defs

section Integrability

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- Weak differentiation along {lean}`v` is additive. -/
theorem HasWeakIteratedLineDerivOn.add {u₁ u₁' u₂ u₂' : E → F}
    (h₁ : HasWeakIteratedLineDerivOn μ Ω u₁ u₁' v) (h₂ : HasWeakIteratedLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakIteratedLineDerivOn μ Ω (u₁ + u₂) (u₁' + u₂') v := by
  refine ⟨h₁.completeSpace, h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn,
    h₁.locallyIntegrableOn_deriv.add h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  simp only [Pi.add_apply, smul_add]
  rw [integral_add ((∂^{v} φ).integrable_smul h₁.locallyIntegrableOn)
      ((∂^{v} φ).integrable_smul h₂.locallyIntegrableOn),
    integral_add (φ.integrable_smul h₁.locallyIntegrableOn_deriv)
      (φ.integrable_smul h₂.locallyIntegrableOn_deriv),
    h₁.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul,
    h₂.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul, smul_add]

/-- Weak differentiation along {lean}`v` is compatible with subtraction. -/
theorem HasWeakIteratedLineDerivOn.sub {u₁ u₁' u₂ u₂' : E → F}
    (h₁ : HasWeakIteratedLineDerivOn μ Ω u₁ u₁' v) (h₂ : HasWeakIteratedLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakIteratedLineDerivOn μ Ω (u₁ - u₂) (u₁' - u₂') v := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Finite sums commute with iterated weak differentiation. -/
theorem HasWeakIteratedLineDerivOn.sum {ι : Type*} [CompleteSpace F] {w w' : ι → E → F}
    (s : Finset ι) (h : ∀ i ∈ s, HasWeakIteratedLineDerivOn μ Ω (w i) (w' i) v) :
    HasWeakIteratedLineDerivOn μ Ω (fun x => ∑ i ∈ s, w i x)
      (fun x => ∑ i ∈ s, w' i x) v := by
  classical
  simp only [← Finset.sum_apply]
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasWeakIteratedLineDerivOn_zero
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- *Iterated weak derivatives along words in a basis give all of them.* Let {lean}`b` be a finite
basis of {lean}`E` and, for every word $`i : \operatorname{Fin}(n) \to \iota`, let $`g(i)` be the
weak derivative of {lean}`u` along the basis directions $`b \circ i`. Then for all directions
{lean}`v`, expanding each $`v(j)` in the basis gives the weak derivative of {lean}`u` along
{lean}`v`:

$`\partial^{v} u = \sum_i \bigl(\prod_j \operatorname{repr}_b(v(j))(i(j))\bigr) \cdot g(i)`, i.e.
{lean}`fun x => ∑ i, (∏ j, b.repr (v j) (i j)) • g i x`.

Local integrability of {lean}`u` is a separate hypothesis because it is not implied by the basis
words when {lean}`E` is trivial and $`n > 0`. -/
theorem _root_.Module.Basis.hasWeakIteratedLineDerivOn_of_forall {ι : Type*} [Fintype ι]
    [CompleteSpace F] (b : Module.Basis ι ℝ E) {g : (Fin n → ι) → E → F}
    (hu : LocallyIntegrableOn u Ω μ) (h : ∀ i, HasWeakIteratedLineDerivOn μ Ω u (g i) (b ∘ i))
    (v : Fin n → E) :
    HasWeakIteratedLineDerivOn μ Ω u (fun x => ∑ i, (∏ j, b.repr (v j) (i j)) • g i x) v := by
  classical
  have hloc : LocallyIntegrableOn (fun x => ∑ i, (∏ j, b.repr (v j) (i j)) • g i x) Ω μ := by
    exact locallyIntegrableOn_finsetSum Finset.univ fun i _ =>
      (h i).locallyIntegrableOn_deriv.smul (∏ j, b.repr (v j) (i j))
  refine ⟨‹_›, hu, hloc, fun φ => ?_⟩
  -- Expand the iterated derivative of the test function multilinearly in the basis.
  have hexp : ∀ x, (∂^{v} φ : 𝓓(Ω, ℝ)) x =
      ∑ i, (∏ j, b.repr (v j) (i j)) * (∂^{b ∘ i} φ : 𝓓(Ω, ℝ)) x := by
    intro x
    simp only [TestFunction.iteratedLineDerivOp_apply_eq_iteratedFDeriv]
    conv_lhs => rw [← funext fun j => b.sum_repr (v j)]
    rw [ContinuousMultilinearMap.map_sum]
    simp only [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Function.comp_def]
  simp_rw [hexp, Finset.sum_smul, Finset.smul_sum, mul_smul]
  simp_rw [smul_comm ((φ : E → ℝ) _)]
  rw [integral_finsetSum (f := fun i x => (∏ j, b.repr (v j) (i j)) •
      ((∂^{b ∘ i} φ : 𝓓(Ω, ℝ)) x • u x)) _
      fun i _ => ((∂^{b ∘ i} φ).integrable_smul hu).smul _,
    integral_finsetSum (f := fun i x => (∏ j, b.repr (v j) (i j)) • ((φ : E → ℝ) x • g i x)) _
      fun i _ => (φ.integrable_smul (h i).locallyIntegrableOn_deriv).smul _,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul, integral_smul, (h i).integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul,
    smul_comm]

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`u` by a function agreeing with it almost everywhere on {lean}`Ω` preserves its
iterated weak derivatives. -/
theorem HasWeakIteratedLineDerivOn.congr_ae {w : E → F} (h : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakIteratedLineDerivOn μ Ω w u' v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.congr hw, h.locallyIntegrableOn_deriv,
    fun φ => ?_⟩
  rw [← h.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hxΩ ((∂^{v} φ).tsupport_subset h'), zero_smul,
      zero_smul]

omit [OpensMeasurableSpace E] in
/-- Replacing {lean}`u'` by a function agreeing with it almost everywhere on {lean}`Ω` preserves the
iterated weak derivative. -/
theorem HasWeakIteratedLineDerivOn.congr_ae_deriv {w : E → F}
    (h : HasWeakIteratedLineDerivOn μ Ω u u' v) (hw : u' =ᵐ[μ.restrict Ω] w) :
    HasWeakIteratedLineDerivOn μ Ω u w v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.congr hw,
    fun φ => ?_⟩
  rw [h.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hxΩ (φ.tsupport_subset h'), zero_smul,
      zero_smul]

end Integrability

/-! ### Uniqueness -/

section Uniqueness

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  {u u' : E → F}

/-- *An iterated weak derivative is unique almost everywhere.* Two weak derivatives of {lean}`u`
along the same directions on {lean}`Ω` agree almost everywhere on {lean}`Ω`. -/
theorem HasWeakIteratedLineDerivOn.ae_eq {u₁' u₂' : E → F}
    (h₁ : HasWeakIteratedLineDerivOn μ Ω u u₁' v) (h₂ : HasWeakIteratedLineDerivOn μ Ω u u₂' v) :
    u₁' =ᵐ[μ.restrict Ω] u₂' := by
  have := h₁.completeSpace
  apply Distribution.ofFun_injective (n := ⊤)
    h₁.locallyIntegrableOn_deriv h₂.locallyIntegrableOn_deriv
  ext φ
  rw [Distribution.ofFun_apply h₁.locallyIntegrableOn_deriv,
    Distribution.ofFun_apply h₂.locallyIntegrableOn_deriv]
  exact smul_right_injective F (pow_ne_zero n (neg_ne_zero.2 one_ne_zero))
    ((h₁.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ).symm.trans
      (h₂.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul φ))

/-- An order-zero weak derivative of {lean}`u` is a function agreeing with {lean}`u` almost
everywhere on {lean}`Ω`. -/
theorem hasWeakIteratedLineDerivOn_fin_zero_iff (v : Fin 0 → E) :
    HasWeakIteratedLineDerivOn μ Ω u u' v ↔
      CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ u' =ᵐ[μ.restrict Ω] u :=
  ⟨fun h => ⟨h.completeSpace, h.locallyIntegrableOn,
      have := h.completeSpace
      h.ae_eq (hasWeakIteratedLineDerivOn_self h.locallyIntegrableOn v)⟩,
    fun ⟨_, hu, hu'⟩ => (hasWeakIteratedLineDerivOn_self hu v).congr_ae_deriv hu'.symm⟩

end Uniqueness

/-! ### Classical derivatives -/

section Classical

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *A $`C^n` function is weakly differentiable to order {lean}`n`*, with iterated weak derivative
along {lean}`v` its classical one {lean}`fun x => iteratedFDeriv ℝ n u x v`, for an additive Haar
measure {lean}`μ`. Only smoothness inside the open set {lean}`Ω` is used. -/
theorem _root_.ContDiffOn.hasWeakIteratedLineDerivOn_iteratedFDeriv {u : E → F}
    (hu : ContDiffOn ℝ n u Ω) (v : Fin n → E) :
    HasWeakIteratedLineDerivOn μ Ω u (fun x => iteratedFDeriv ℝ n u x v) v := by
  induction n generalizing u with
  | zero =>
    simpa using hasWeakIteratedLineDerivOn_self (μ := μ)
      (hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) v
  | succ n ih =>
    have hD : ContDiffOn ℝ n (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by simp)
    have h := HasWeakIteratedLineDerivOn.cons
      (hasWeakFDerivOn_iff.1 ((hu.of_le (by simp)).hasWeakFDerivOn_fderiv (μ := μ)) (v 0))
      (ih (hD.clm_apply contDiffOn_const) (Fin.tail v))
    rw [Fin.cons_self_tail] at h
    refine h.congr_ae_deriv (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => ?_)
    have hx' := Ω.isOpen.mem_nhds hx
    -- Rotate the directions so that `v 0` is differentiated last.
    have hrot : Fin.snoc (Fin.tail v) (v 0) = v ∘ finRotate (n + 1) := by
      rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
      rfl
    dsimp only
    rw [← (hu.contDiffAt hx').iteratedFDeriv_comp_perm_of_minSmoothness_le (by simp) v
        (finRotate (n + 1)), ← hrot, iteratedFDeriv_succ_apply_right, Fin.init_snoc,
      Fin.snoc_last]
    -- Evaluating at `v 0` commutes with `iteratedFDeriv`; both sides agree up to unfolding
    -- `ContinuousLinearMap.apply` and `ContinuousLinearMap.compContinuousMultilinearMap`.
    exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ F (v 0)).iteratedFDeriv_comp_left
      (hD.contDiffAt hx') le_rfl) (Fin.tail v)

end Classical

/-! ### Schwartz tests on the whole space -/

section Schwartz

open scoped ENNReal

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.HasTemperateGrowth] {u u' : E → F}

/-- *Schwartz tests detect iterated weak derivatives on the whole space.* For $`u \in L^p(\mu)` and
$`u' \in L^q(\mu)`, $`1 \le p, q \le \infty`, with {lean}`μ` of temperate growth on a
finite-dimensional space, {lean}`u'` is the weak derivative of {lean}`u` along {lean}`v` on the
whole space exactly when the integration-by-parts identity holds for every real Schwartz function.
No intermediate derivative is assumed to exist. -/
theorem hasWeakIteratedLineDerivOn_top_iff_schwartzMap [CompleteSpace F] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hu : MemLp u p μ) (hu' : MemLp u' q μ) :
    HasWeakIteratedLineDerivOn μ ⊤ u u' v ↔
      ∀ φ : 𝓢(E, ℝ), ∫ x, (∂^{v} φ) x • u x ∂μ = (-1 : ℝ) ^ n • ∫ x, φ x • u' x ∂μ := by
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  have hloc := (hu.locallyIntegrable hp).locallyIntegrableOn (⊤ : Opens E)
  have hloc' := (hu'.locallyIntegrable hq).locallyIntegrableOn (⊤ : Opens E)
  simp_rw [hasWeakIteratedLineDerivOn_iff hloc hloc',
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  refine ⟨fun h => SchwartzMap.dense_hasCompactSupport.induction
    (fun φ hφ => h φ (φ.smooth ⊤) hφ (by simp)) (isClosed_eq ?_ ?_),
    fun h φ hφ hφc _ => h (hφc.toSchwartzMap hφ)⟩
  · simp_rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    exact (hu.continuous_integral_schwartzMap_smul hp).comp (continuous_iteratedLineDerivOp v)
  · exact (hu'.continuous_integral_schwartzMap_smul hq).const_smul _

end Schwartz

end TauCeti
