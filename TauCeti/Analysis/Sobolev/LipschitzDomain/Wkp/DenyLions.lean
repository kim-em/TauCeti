/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Polynomial
public import Mathlib.Analysis.Normed.Group.Quotient
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.Wkp.DenyLions
import scripts.DocRoles

set_option doc.verso true

/-!
# The Deny–Lions lemma on bounded Lipschitz domains

Let $`\Omega` be a bounded open subset of a finite-dimensional real inner product space $`F`
satisfying the intrinsic Lipschitz-domain condition {name}`Set.IsLipschitzDomain` (for Ω as a set in
F, relative to E), let $`\mu` be an additive Haar measure on $`F` and let $`1 \le p \le \infty`.
Writing $`N` for the kernel of the highest weak derivative $`D^{m+1}` on $`W^{m+1,p}(\Omega)`, this
file proves the *Deny–Lions lemma*: $`N` is finite-dimensional, and the quotient norm on
$`W^{m+1,p}(\Omega) / N` is equivalent to the top seminorm,

$`\|D^{m+1} u\|_{L^p} \le \|[u]\| \le C \cdot \|D^{m+1} u\|_{L^p}`,

with a constant $`C` depending on $`\Omega`, $`\mu`, $`m` and $`p` but not on $`u`. Equivalently,
there is a continuous projection $`P` onto $`N` with
$`\|u - P u\|_{m+1,p} \le C \cdot \|D^{m+1} u\|_{L^p}`.

The statements about $`N` need no connectedness. On a preconnected
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)`, $`N` consists of the classes
of polynomials of total degree at most $`m`, which gives the classical form of the lemma: the
quotient norm modulo these polynomial classes and the descended top seminorm
{name}`TauCeti.Wkp.quotientSeminorm` at level $`m` are equivalent norms, and, when $`\Omega` is
moreover nonempty, a continuous linear projection onto the polynomials of degree at most $`m`
approximates $`u` to within a multiple of $`|u|_{m+1,p}`.

The proof combines the higher-order Rellich–Kondrachov theorem
{name}`TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomain` with the compactness form of
the lemma in {module}`TauCeti.Analysis.Sobolev.Wkp.DenyLions`. The constant is not explicit.

## Main declarations

* {forward}`TauCeti.Wkp.finiteDimensional_ker_iteratedGradientL_of_isLipschitzDomain`
* {forward}`TauCeti.Wkp.exists_projection_norm_sub_le_of_isLipschitzDomain`
* {forward}`TauCeti.Wkp.exists_norm_quotientMk_ker_le_of_isLipschitzDomain`
* {forward}`TauCeti.Wkp.exists_norm_le_quotientSeminorm_of_isLipschitzDomain`
* {forward}`TauCeti.Wkp.exists_polynomialProjection_norm_sub_le_of_isLipschitzDomain`

## References

* J. Deny, J.-L. Lions, _Les espaces du type de Beppo Levi_, Ann. Inst. Fourier 5 (1954),
  305–370, Chapitre III, §2, Théorème 2.1.
* P. G. Ciarlet, _The Finite Element Method for Elliptic Problems_, SIAM (2002), Theorem 3.1.1.
-/

public section

noncomputable section

namespace TauCeti

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}

/-- On a bounded Lipschitz domain with an additive Haar measure, the kernel of the highest weak
derivative on $`W^{m+1,p}(\Omega)` is finite-dimensional, for every $`1 \le p \le \infty`. -/
theorem finiteDimensional_ker_iteratedGradientL_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (m : ℕ) :
    FiniteDimensional ℝ (iteratedGradientL (mu := mu) (Omega := Ω) (p := p) m).ker :=
  finiteDimensional_ker_iteratedGradientL_of_isCompactOperator m
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb m)

/-- *The Deny–Lions lemma on Lipschitz domains, projection form.* Let {lean}`Ω` be a bounded
Lipschitz domain with an additive Haar measure, and $`1 \le p \le \infty`. There are a continuous
linear projection $`P` of $`W^{m+1,p}(\Omega)` onto the kernel of the highest weak derivative
$`D^{m+1}` and a constant $`C` with $`\|u - P u\| \le C \cdot \|D^{m+1} u\|` for every
$`u \in W^{m+1,p}(\Omega)`. -/
theorem exists_projection_norm_sub_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (m : ℕ) :
    ∃ (P : Wkp mu Ω p (m + 1) →L[ℝ] Wkp mu Ω p (m + 1)) (C : ℝ), 0 ≤ C ∧
      (∀ u, iteratedGradient m (P u) = 0) ∧ (∀ u, iteratedGradient m u = 0 → P u = u) ∧
      ∀ u, ‖u - P u‖ ≤ C * ‖iteratedGradient m u‖ :=
  exists_projection_norm_sub_le_of_isCompactOperator m
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb m)

/-- *The Deny–Lions lemma on Lipschitz domains.* Let {lean}`Ω` be a bounded Lipschitz domain with an
additive Haar measure, and $`1 \le p \le \infty`. The quotient norm of $`u \in W^{m+1,p}(\Omega)`
modulo the kernel of the highest weak derivative $`D^{m+1}` is bounded by a constant multiple of
$`\|D^{m+1} u\|`; together with
{name}`TauCeti.Wkp.norm_iteratedGradient_le_norm_quotientMk_of_le_ker`, the quotient norm and the
descended top seminorm are equivalent. -/
theorem exists_norm_quotientMk_ker_le_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Wkp mu Ω p (m + 1),
      ‖(Submodule.Quotient.mk u : Wkp mu Ω p (m + 1) ⧸
        (iteratedGradientL (mu := mu) (Omega := Ω) (p := p) m).ker)‖ ≤
        C * ‖iteratedGradient m u‖ :=
  exists_norm_quotientMk_ker_le_of_isCompactOperator m
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb m)

end General

/-! ### The Deny–Lions lemma modulo polynomials -/

section Polynomial

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- *The Deny–Lions lemma modulo polynomials on Lipschitz domains.* Let
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded, preconnected
Lipschitz domain with an additive Haar measure, and $`1 \le p \le \infty`. On the quotient of
$`W^{m+1,p}(\Omega)` by the polynomial classes of degree at most {lean}`m`, the quotient norm
$`\inf_q \|u - q\|` is bounded by a constant multiple of the descended top seminorm $`|u|_{m+1,p}`.
With {name}`TauCeti.Wkp.quotientSeminorm_le_norm`, the two are equivalent norms on the quotient. -/
theorem exists_norm_le_quotientSeminorm_of_isLipschitzDomain
    (hΩ : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hc : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι))) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Wkp mu Ω p (m + 1) ⧸ polynomialClasses (m + 1) m,
      ‖x‖ ≤ C * quotientSeminorm m x :=
  exists_norm_le_quotientSeminorm_of_isCompactOperator hc m
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb m)

/-- *The Deny–Lions lemma on Lipschitz domains, polynomial projection form.* Let
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a nonempty, bounded,
preconnected Lipschitz domain with an additive Haar measure, and $`1 \le p \le \infty`. There are a
continuous linear map $`\pi` from $`W^{m+1,p}(\Omega)` to the polynomial functions of total degree
at most {lean}`m`, which recovers every such polynomial from its Sobolev class, and a constant $`C`
such that the Sobolev class of $`\pi u` approximates $`u` with
$`\|u - \pi u\|_{m+1,p} \le C \cdot |u|_{m+1,p}`. -/
theorem exists_polynomialProjection_norm_sub_le_of_isLipschitzDomain
    (hΩ : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hc : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty) (m : ℕ) :
    ∃ (π : Wkp mu Ω p (m + 1) →L[ℝ] polynomialsDegLE ι m) (C : ℝ), 0 ≤ C ∧
      (∀ q, π (polynomialL hb (m + 1) m q) = q) ∧
      ∀ u, ‖u - polynomialL hb (m + 1) m (π u)‖ ≤ C * seminorm (m + 1) (m + 1) le_rfl u :=
  exists_polynomialProjection_norm_sub_le_of_isCompactOperator hb hc hne m
    (isCompactOperator_lowerOrderL_of_isLipschitzDomain hΩ hb m)

end Polynomial

end Wkp

end TauCeti
