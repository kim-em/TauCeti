/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Entire.Factorization
import Mathlib.Order.Northcott
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Ultra
import TauCeti.Data.Set.Card
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.GaussNorm.NearOne
import TauCeti.RingTheory.PowerSeries.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical Weierstrass products of entire power series

Over a complete ultrametric normed commutative ring $`R`, a family $`c : \iota \to R` defines a
convergent unconditional infinite product

$$`\prod_{i} (1 - c_i X)`

in the Gauss topology of {name}`PowerSeries.IsEntire.subring` of $`R` if and only if $`c` tends to
$`0` along the cofinite filter; the forward implication needs no completeness hypothesis on
$`R`, since the degree-$`1` coefficients of the finite partial products recover $`-\sum_i c_i`.
When $`c \to 0` cofinitely, evaluating $`\prod_i (1 - c_i X)` at any element $`b` of a complete
normed commutative $`R`-algebra with bounded scalar action gives the unconditional product
$`\prod_i (1 - c_i \bullet b)`.

Specialising to a complete ultrametric normed field $`K` and a family $`\alpha : \iota \to K` with
$`\|\alpha i\| \to \infty` cofinitely yields the canonical Weierstrass product
$`\prod_i (1 - \alpha_i^{-1} X)`. When every $`\alpha i` is nonzero, splitting this product at the
finite set $`s` of indices with $`\|\alpha i\| \le r` exhibits its normalised Weierstrass
preparation {name}`TauCeti.PowerSeries.IsDiscPreparation` on every closed disc of radius $`r \ge 0`:
the polynomial factor is $`\prod_{i \in s} (1 - \alpha_i^{-1} X)` of degree $`|s|`, and the
remaining tail product is restricted at $`r` with Gauss distance strictly below $`1` from $`1`. In
consequence, in every complete normed field extension $`L` of $`K`, the multiplicity of each
$`x \in L` as a zero of the infinite product is the number of indices $`i` with
$`\operatorname{algebraMap}_{K,L}(\alpha(i)) = x`, the zero multiset on $`\{x \in L : \|x\| \le r\}`
is the multiset image of $`s`, and the zeros in $`L` are precisely the images of the $`\alpha i`.
Allowing a power of $`X` for a zero at $`0` constructs a nonzero entire series with any prescribed
multiplicity function $`m : K \to \mathbb{N}` whose support meets every closed disc in a finite set.

Conversely, over an algebraically closed complete ultrametric normed field $`K`, every entire power
series $`f` with constant coefficient $`1` is the unconditional {name}`HasProd` of the factors
$`1 - \alpha_i^{-1} X` along any family $`\alpha : \iota \to K` listing each zero of $`f` as many
times as its multiplicity, and admits a countable such indexing; this also evaluates pointwise at
any element of a complete normed commutative $`K`-algebra with bounded scalar action. This upgrades
the radius-filtered disc-subproduct convergence of
{name}`PowerSeries.IsEntire.tendsto_polynomialHom_prod_zeroMultiset` to an enumeration-independent
unconditional infinite product in {name}`PowerSeries.IsEntire.subring` of $`K`.

## Main results

* {forward}`TauCeti.PowerSeries.IsEntire.multipliable_polynomialHom_one_sub_C_mul_X_iff` (with
  {forward (full := TauCeti.PowerSeries.IsEntire.tendsto_cofinite_zero_of_multipliable_polynomialHom_one_sub_C_mul_X)}`tendsto_cofinite_zero_of_multipliable_polynomialHom_one_sub_C_mul_X`
  and
  {forward (full := TauCeti.PowerSeries.IsEntire.multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero)}`multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero`):
  unconditional convergence of $`\prod_i (1 - c_i X)` in {name}`PowerSeries.IsEntire.subring` of
  $`R` iff $`c \to 0` cofinitely.
* {forward}`TauCeti.PowerSeries.IsEntire.constantCoeff_tprod_one_sub_polynomialHom_C_mul_X`,
  {forward}`TauCeti.PowerSeries.IsEntire.hasProd_evalAt_tprod_polynomialHom_one_sub_C_mul_X`,
  {forward}`TauCeti.PowerSeries.IsEntire.gaussNorm_tprod_polynomialHom_one_sub_C_mul_X_sub_one_le`,
  and
  {forward}`TauCeti.PowerSeries.IsEntire.gaussNorm_tprod_polynomialHom_one_sub_C_mul_X_sub_one_lt`:
  constant coefficient, pointwise evaluation, and closed/strict Gauss-norm bounds for
  $`\prod_i (1 - c_i X)`.
* {forward}`TauCeti.PowerSeries.IsEntire.multipliable_polynomialHom_one_sub_C_inv_mul_X` and
  {forward}`TauCeti.PowerSeries.IsEntire.multipliable_polynomialHom_one_sub_C_inv_mul_X_iff`:
  unconditional convergence of $`\prod_i (1 - \alpha_i^{-1} X)` from $`\|\alpha i\| \to \infty`
  cofinitely.
* {forward}`TauCeti.PowerSeries.IsEntire.isDiscPreparation_tprod_polynomialHom_one_sub_C_inv_mul_X`:
  splitting $`\prod_i (1 - \alpha_i^{-1} X)` at $`\|\alpha i\| \le r` gives its normalised
  Weierstrass disc preparation at every radius $`r \ge 0`.
* {forward}`TauCeti.PowerSeries.IsEntire.order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X`,
  {forward}`TauCeti.PowerSeries.IsEntire.zeroMultiset_tprod_polynomialHom_one_sub_C_inv_mul_X` and
  {forward}`TauCeti.PowerSeries.IsEntire.evalAt_tprod_polynomialHom_one_sub_C_inv_mul_X_eq_zero_iff`:
  Taylor-order multiplicities, closed-disc zero multisets, and zeros of the canonical product in
  every complete normed field extension.
* {forward}`TauCeti.PowerSeries.IsEntire.exists_isEntire_order_taylor_eq`,
  {forward}`TauCeti.PowerSeries.IsEntire.exists_isEntire_constantCoeff_eq_one_order_taylor_eq` and
  {forward}`TauCeti.PowerSeries.IsEntire.existsUnique_isEntire_constantCoeff_eq_one_order_taylor_eq`:
  existence of a nonzero entire series for any multiplicity function $`m` whose support meets every
  closed disc in a finite set; existence with constant coefficient $`1` when additionally
  $`m(0) = 0`; and uniqueness with constant coefficient $`1` when $`K` is also algebraically closed.
* {forward}`PowerSeries.IsEntire.hasProd_polynomialHom_one_sub_C_inv_mul_X`,
  {forward}`PowerSeries.IsEntire.exists_countable_hasProd_polynomialHom_one_sub_C_inv_mul_X` and
  {forward}`PowerSeries.IsEntire.hasProd_evalAt_one_sub_inv_smul`: over an algebraically closed
  complete ultrametric field, every entire series with constant coefficient $`1` is the
  unconditional {name}`HasProd` over any multiplicity-accurate enumeration of its zeros, admits a
  countable such enumeration, and evaluates pointwise as $`\prod_i (1 - \alpha_i^{-1} \bullet b)`.

## References

* M. Lazard, _Les zéros d'une fonction analytique d'une variable sur un corps valué complet_,
  Publications Mathématiques de l'IHÉS 14 (1962), §4, in particular (4.13).
* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, second edition,
  Chapter IV §4.
-/

public section

open Filter
open scoped Topology PowerSeries

namespace TauCeti.PowerSeries.IsEntire

local instance instFactRadiusPos (r : Set.Ioi (0 : ℝ)) : Fact (0 < (r : ℝ)) := ⟨r.property⟩

section NormedCommRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- The norm on the closed disc of positive radius {lean}`r` of the linear monomial $`c X` is at
most $`\|c\| \cdot r`. -/
private theorem norm_restrict_polynomialHom_C_mul_X_le (r : Set.Ioi (0 : ℝ)) (c : R) :
    ‖restrict r (_root_.PowerSeries.IsEntire.polynomialHom (Polynomial.C c * Polynomial.X))‖ ≤
      ‖c‖ * (r : ℝ) := by
  rw [TauCeti.PowerSeries.norm_eq_gaussNorm, coe_restrict,
    _root_.PowerSeries.IsEntire.coe_polynomialHom, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X]
  have heq : (_root_.PowerSeries.C c * _root_.PowerSeries.X : R⟦X⟧) =
      (1 - _root_.PowerSeries.C (-c) * _root_.PowerSeries.X) - 1 := by
    rw [map_neg, neg_mul, sub_neg_eq_add, add_sub_cancel_left]
  rw [heq, TauCeti.PowerSeries.gaussNorm_one_sub_C_mul_X_sub_one (-c) r.property.le, norm_neg]

/-- *Necessary condition for multipliability of $`1 - c_i X`.* Over an ultrametric normed
commutative ring, if the linear factors $`1 - c_i X` are unconditionally multipliable in the Gauss
topology of entire series, then {lean}`c` tends to $`0` along the cofinite filter. Neither
completeness nor multiplicativity of the norm is needed: multiplying any constant-one partial
product by $`1 - c_i X` changes its degree-$`1` coefficient by $`-c_i`. -/
theorem tendsto_cofinite_zero_of_multipliable_polynomialHom_one_sub_C_mul_X {ι : Type*}
    {c : ι → R} (hm : Multipliable fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X)) :
    Tendsto c cofinite (𝓝 0) := by
  classical
  set g : ι → _root_.PowerSeries.IsEntire.subring R := fun i ↦
    _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X)
  set a : Finset ι → R := fun s ↦
    _root_.PowerSeries.coeff 1 ((∏ j ∈ s, g j : _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧)
  have hstep : ∀ (s : Finset ι) {i : ι}, i ∉ s → a s - a (insert i s) = c i := by
    intro s i hi
    dsimp only [a]
    set F : R⟦X⟧ := ((∏ j ∈ s, g j : _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧)
    have hF0 : _root_.PowerSeries.coeff 0 F = 1 := by
      rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [F, g, map_prod]
    have hins : ((∏ j ∈ insert i s, g j : _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) =
        F - _root_.PowerSeries.C (c i) * (_root_.PowerSeries.X * F) := by
      rw [Finset.prod_insert hi, Subring.coe_mul]
      simp only [g, _root_.PowerSeries.IsEntire.coe_polynomialHom, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      ring
    simp only [hins, map_sub, _root_.PowerSeries.coeff_C_mul,
      _root_.PowerSeries.coeff_succ_X_mul 0, hF0, mul_one, sub_sub_cancel]
  set L : R :=
    _root_.PowerSeries.coeff 1 ((∏' j, g j : _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧)
  have ha : Tendsto a atTop (𝓝 L) :=
    ((uniformContinuous_coeff (R := R) 1).continuous.tendsto _).comp hm.hasProd
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  obtain ⟨s₀, hs₀⟩ := Filter.mem_atTop_sets.mp (ha (Metric.ball_mem_nhds L (half_pos hε)))
  refine s₀.finite_toSet.subset fun i hi ↦ ?_
  by_contra his₀
  have h1 : dist (a s₀) L < ε / 2 := Metric.mem_ball.mp (hs₀ s₀ le_rfl)
  have h2 : dist (a (insert i s₀)) L < ε / 2 :=
    Metric.mem_ball.mp (hs₀ (insert i s₀) (Finset.subset_insert i s₀))
  have hci : dist (c i) 0 < ε := by
    rw [dist_zero_right, ← hstep s₀ his₀, ← dist_eq_norm]
    exact (dist_triangle_right _ _ L).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  exact hi hci

/-- *Sufficient condition for multipliability of $`1 - c_i X`.* Over a complete ultrametric normed
commutative ring, if {lean}`c` tends to $`0` along the cofinite filter, then the linear factors
$`1 - c_i X` are unconditionally multipliable in {lean}`PowerSeries.IsEntire.subring R`. -/
theorem multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero [CompleteSpace R]
    {ι : Type*} {c : ι → R} (hc : Tendsto c cofinite (𝓝 0)) :
    Multipliable fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X) := by
  refine multipliable_iff.mpr fun r ↦ ?_
  have heq : (fun i ↦ restrict r (_root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (c i) * Polynomial.X))) =
      fun i ↦ 1 - restrict r (_root_.PowerSeries.IsEntire.polynomialHom
        (Polynomial.C (c i) * Polynomial.X)) := by
    ext i
    rw [map_sub, map_one, map_sub, map_one]
  rw [heq]
  refine IsUltrametricDist.multipliable_one_sub_of_tendsto_cofinite_zero ?_
  refine squeeze_zero_norm (fun i ↦ norm_restrict_polynomialHom_C_mul_X_le r (c i)) ?_
  simpa using hc.norm.mul_const (r : ℝ)

/-- *Multipliability criterion for canonical linear factors.* Over a complete ultrametric normed
commutative ring, $`\prod_i (1 - c_i X)` converges unconditionally in the Gauss topology of entire
series if and only if {lean}`c` tends to $`0` along the cofinite filter. -/
theorem multipliable_polynomialHom_one_sub_C_mul_X_iff [CompleteSpace R] {ι : Type*}
    {c : ι → R} :
    Multipliable (fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X)) ↔
      Tendsto c cofinite (𝓝 0) :=
  ⟨tendsto_cofinite_zero_of_multipliable_polynomialHom_one_sub_C_mul_X,
    multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero⟩

/-- The infinite product $`\prod_i (1 - c_i X)` in {lean}`PowerSeries.IsEntire.subring R` (in
{tactic}`simp`-normal form
$`\prod_i (1 - \operatorname{polynomialHom}(C(c_i)) \cdot \operatorname{polynomialHom}(X))`) always
has constant coefficient $`1` (both when it converges and, through the {name}`tprod` default $`1`,
when it does not). -/
@[simp]
theorem constantCoeff_tprod_one_sub_polynomialHom_C_mul_X {ι : Type*} (c : ι → R) :
    _root_.PowerSeries.constantCoeff
      ((∏' i, (1 - _root_.PowerSeries.IsEntire.polynomialHom (Polynomial.C (c i)) *
        _root_.PowerSeries.IsEntire.polynomialHom Polynomial.X) :
          _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) = 1 := by
  by_cases hm : Multipliable fun i ↦
      1 - _root_.PowerSeries.IsEntire.polynomialHom (Polynomial.C (c i)) *
        _root_.PowerSeries.IsEntire.polynomialHom Polynomial.X
  · rw [constantCoeff_tprod hm]
    simp
  · rw [tprod_eq_one_of_not_multipliable hm]
    simp

omit [IsUltrametricDist R] in
/-- The underlying formal power series of $`\operatorname{polynomialHom}(1 - C(c) \cdot X)` is
$`1 - C(c) \cdot X`. -/
private theorem coe_polynomialHom_one_sub_C_mul_X (c : R) :
    ((_root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C c * Polynomial.X) :
      _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) =
      1 - _root_.PowerSeries.C c * _root_.PowerSeries.X := by
  simp

/-- *Pointwise evaluation of a Weierstrass product.* Over a complete ultrametric normed commutative
ring {lean}`R`, if $`c \to 0` along the cofinite filter, then at every element {lean}`b` of a
complete normed commutative {lean}`R`-algebra with bounded scalar action, evaluating
$`\prod_i (1 - c_i X)` gives the unconditional product $`\prod_i (1 - c_i \bullet b)`. -/
theorem hasProd_evalAt_tprod_polynomialHom_one_sub_C_mul_X
    [CompleteSpace R] {A ι : Type*} [NormedCommRing A] [Algebra R A] [IsBoundedSMul R A]
    [CompleteSpace A] {c : ι → R} (hc : Tendsto c cofinite (𝓝 0)) (b : A) :
    HasProd (fun i ↦ 1 - c i • b)
      (((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
        (1 - Polynomial.C (c i) * Polynomial.X) :
          _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧).evalAt b) := by
  have hprod := evalAt_hasProd
    (multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero hc).hasProd b
  exact hprod.congr_fun fun i ↦ by
    rw [coe_polynomialHom_one_sub_C_mul_X, _root_.PowerSeries.evalAt_one_sub_C_mul_X]

/-- *Closed Gauss-norm bound for a Weierstrass product.* When every $`c_i` satisfies
$`\|c_i\| \cdot r \le B` ($`0 \le r`, $`0 \le B \le 1`), the infinite product $`\prod_i (1 - c_i X)`
is within $`\le B` of $`1` in the Gauss norm at radius {lean}`r` (both when it converges and, via
the {name}`tprod` default $`1`, when it does not). -/
theorem gaussNorm_tprod_polynomialHom_one_sub_C_mul_X_sub_one_le {ι : Type*} {c : ι → R}
    {r B : ℝ} (hr : 0 ≤ r) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hle : ∀ i, ‖c i‖ * r ≤ B) :
    (((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (c i) * Polynomial.X) :
        _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) - 1).gaussNorm norm r ≤ B := by
  by_cases hm : Multipliable fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X)
  · refine gaussNorm_sub_one_le_of_hasProd hm.hasProd hr hB0 hB1 fun i ↦ ?_
    rw [coe_polynomialHom_one_sub_C_mul_X,
      TauCeti.PowerSeries.gaussNorm_one_sub_C_mul_X_sub_one (c i) hr]
    exact hle i
  · rw [tprod_eq_one_of_not_multipliable hm, OneMemClass.coe_one, sub_self,
      _root_.PowerSeries.gaussNorm_zero norm r norm_zero]
    exact hB0

/-- *Strict Gauss-norm bound for a Weierstrass product.* When every $`c_i` satisfies
$`\|c_i\| \cdot r < B` ($`0 \le r`, $`0 < B \le 1`), the infinite product $`\prod_i (1 - c_i X)` is
within $`< B` of $`1` in the Gauss norm at radius {lean}`r` (both when it converges and, via the
{name}`tprod` default $`1`, when it does not). -/
theorem gaussNorm_tprod_polynomialHom_one_sub_C_mul_X_sub_one_lt {ι : Type*} {c : ι → R}
    {r B : ℝ} (hr : 0 ≤ r) (hB0 : 0 < B) (hB1 : B ≤ 1) (hlt : ∀ i, ‖c i‖ * r < B) :
    (((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (c i) * Polynomial.X) :
        _root_.PowerSeries.IsEntire.subring R) : R⟦X⟧) - 1).gaussNorm norm r < B := by
  by_cases hm : Multipliable fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (c i) * Polynomial.X)
  · refine gaussNorm_sub_one_lt_of_hasProd hm.hasProd hr hB0 hB1 fun i ↦ ?_
    rw [coe_polynomialHom_one_sub_C_mul_X,
      TauCeti.PowerSeries.gaussNorm_one_sub_C_mul_X_sub_one (c i) hr]
    exact hlt i
  · rw [tprod_eq_one_of_not_multipliable hm, OneMemClass.coe_one, sub_self,
      _root_.PowerSeries.gaussNorm_zero norm r norm_zero]
    exact hB0

end NormedCommRing

section NormedField

universe u
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- A finite product of factors $`1 - \alpha_i^{-1} X` over nonzero roots $`\alpha_i` lying in
$`\{\|x\| \le r\}` ($`r > 0`) has degree {lean}`s.card` and is distinguished of degree
{lean}`s.card` at {lean}`r`. -/
private theorem isDistinguished_prod_one_sub_C_inv_mul_X {ι : Type*} (s : Finset ι) {α : ι → K}
    (hα0 : ∀ i ∈ s, α i ≠ 0) {r : ℝ} (hr0 : 0 < r) (hs : ∀ i ∈ s, ‖α i‖ ≤ r) :
    (∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)).natDegree = s.card ∧
      TauCeti.PowerSeries.IsDistinguished r s.card
        ((∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) : Polynomial K) : K⟦X⟧) := by
  classical
  have hc0 : ∏ i ∈ s, (-α i)⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ inv_ne_zero (neg_ne_zero.mpr (hα0 i hi))
  have hPeq := Polynomial.prod_one_sub_C_inv_mul_X_eq_C_mul_prod_X_sub_C s hα0
  have hQmon : ∀ i ∈ s, (Polynomial.X - Polynomial.C (α i)).Monic :=
    fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  refine ⟨?_, ?_⟩
  · rw [hPeq, Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_prod_of_monic _ _ hQmon]
    simp
  · have hQdist : TauCeti.PowerSeries.IsDistinguished r s.card
        ((∏ i ∈ s, (Polynomial.X - Polynomial.C (α i)) : Polynomial K) : K⟦X⟧) := by
      have hcard : ((s.val.map α).filter (‖·‖ ≤ r)).card = s.card := by
        rw [Multiset.filter_eq_self.mpr fun a ha ↦ ?_, Multiset.card_map, Finset.card_val]
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
        exact hs i hi
      have hmprod : ((s.val.map α).map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          ∏ i ∈ s, (Polynomial.X - Polynomial.C (α i)) := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
      simpa only [hcard, hmprod] using
        TauCeti.PowerSeries.isDistinguished_multiset_prod_X_sub_C hr0 (s.val.map α)
    rw [hPeq, Polynomial.coe_mul, Polynomial.coe_C, ← zero_add s.card]
    simpa only [_root_.PowerSeries.monomial_zero_eq_C_apply] using
      (TauCeti.PowerSeries.isDistinguished_monomial hr0 hc0 0).mul hQdist hr0 (norm_mul _ _)

/-- *Multipliability of the canonical Weierstrass product.* Over a complete ultrametric normed field
{lean}`K`, if $`\|\alpha i\| \to \infty` along the cofinite filter, then the canonical factors
$`1 - \alpha_i^{-1} X` are unconditionally multipliable in {lean}`PowerSeries.IsEntire.subring K`.
-/
theorem multipliable_polynomialHom_one_sub_C_inv_mul_X [CompleteSpace K] {ι : Type*}
    {α : ι → K} (hα : Tendsto (fun i ↦ ‖α i‖) cofinite atTop) :
    Multipliable fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :=
  multipliable_polynomialHom_one_sub_C_mul_X_of_tendsto_cofinite_zero
    (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hα))

/-- *Multipliability criterion for nonzero prescribed zeros.* Over a complete ultrametric normed
field {lean}`K`, for a family $`\alpha : \iota \to K` of nonzero elements,
$`\prod_i (1 - \alpha_i^{-1} X)` converges unconditionally in {lean}`PowerSeries.IsEntire.subring K`
if and only if $`\|\alpha i\| \to \infty` cofinitely. -/
theorem multipliable_polynomialHom_one_sub_C_inv_mul_X_iff [CompleteSpace K] {ι : Type*}
    {α : ι → K} (hα0 : ∀ i, α i ≠ 0) :
    Multipliable (fun i ↦
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)) ↔
      Tendsto (fun i ↦ ‖α i‖) cofinite atTop := by
  rw [multipliable_polynomialHom_one_sub_C_mul_X_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp h)⟩
  have hgt : Tendsto (fun i ↦ ‖(α i)⁻¹‖) cofinite (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using h.norm) (.of_forall fun i ↦ norm_pos_iff.mpr (inv_ne_zero (hα0 i)))
  simpa only [Pi.inv_def, norm_inv, inv_inv] using hgt.inv_tendsto_nhdsGT_zero

/-- *Normalised Weierstrass disc preparation of the canonical product.* Let $`\alpha : \iota \to K`
be a family of nonzero elements of a complete ultrametric normed field {lean}`K` with
$`\|\alpha i\| \to \infty` cofinitely, and let {lean}`s` be the finite set of indices with
$`\|\alpha i\| \le r` for a radius $`r \ge 0`. Splitting the canonical product
$`\prod_i (1 - \alpha_i^{-1} X)` into the finite polynomial $`\prod_{i \in s} (1 - \alpha_i^{-1} X)`
and the complementary infinite product exhibits its normalised preparation on the closed disc of
radius {lean}`r` in degree {lean}`s.card`. -/
theorem isDiscPreparation_tprod_polynomialHom_one_sub_C_inv_mul_X [CompleteSpace K] {ι : Type*}
    {α : ι → K} (hα : Tendsto (fun i ↦ ‖α i‖) cofinite atTop) (hα0 : ∀ i, α i ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) {s : Finset ι} (hs : ∀ i, i ∈ s ↔ ‖α i‖ ≤ r) :
    TauCeti.PowerSeries.IsDiscPreparation r s.card
      ((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
        (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :
          _root_.PowerSeries.IsEntire.subring K) : K⟦X⟧)
      (∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X))
      ((∏' i : ↑((s : Set ι)ᶜ), _root_.PowerSeries.IsEntire.polynomialHom
        (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :
          _root_.PowerSeries.IsEntire.subring K) : K⟦X⟧) := by
  classical
  set F : _root_.PowerSeries.IsEntire.subring K :=
    ∏' i, _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
  set U : _root_.PowerSeries.IsEntire.subring K :=
    ∏' i : ↑((s : Set ι)ᶜ),
      _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
  let φ : ι → _root_.PowerSeries.IsEntire.subring K := fun i ↦
    _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
  have hmU : Multipliable (fun j : ↑((s : Set ι)ᶜ) ↦ φ j) :=
    multipliable_polynomialHom_one_sub_C_inv_mul_X
      (hα.comp Subtype.val_injective.tendsto_cofinite)
  have hmul : (F : K⟦X⟧) =
      ((∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) : Polynomial K) : K⟦X⟧) *
        (U : K⟦X⟧) := by
    have hval := congrArg Subtype.val (((s.hasProd φ).mul_compl hmU.hasProd).tprod_eq)
    rw [Subring.coe_mul, ← map_prod, _root_.PowerSeries.IsEntire.coe_polynomialHom] at hval
    exact hval
  rcases hr.eq_or_lt with rfl | hr0
  · have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (norm_pos_iff.mpr (hα0 i)).not_ge ((hs i).mp hi)
    have hUF : (U : K⟦X⟧) = (F : K⟦X⟧) := by simpa [hs0, Polynomial.coe_one] using hmul.symm
    rw [hUF, hs0, Finset.card_empty, Finset.prod_empty]
    exact TauCeti.PowerSeries.isDiscPreparation_zero (by simp [F])
  · obtain ⟨hPdeg, hPdist⟩ := isDistinguished_prod_one_sub_C_inv_mul_X s (fun i _ ↦ hα0 i) hr0
      fun i hi ↦ (hs i).mp hi
    have hP0 : (∏ i ∈ s, (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    have hUent : (U : K⟦X⟧).IsEntire := _root_.PowerSeries.IsEntire.mem_subring.mp U.property
    have hUlt : ((U : K⟦X⟧) - 1).gaussNorm norm r < 1 :=
      gaussNorm_tprod_polynomialHom_one_sub_C_mul_X_sub_one_lt hr0.le zero_lt_one le_rfl
        fun j ↦ by
        have hj : r < ‖α j.val‖ := lt_of_not_ge (mt (hs j.val).mpr j.property)
        rw [norm_inv, inv_mul_lt_iff₀ (hr0.trans hj), mul_one]
        exact hj
    have hU0 : _root_.PowerSeries.constantCoeff (U : K⟦X⟧) = 1 := by simp [U]
    have hUdist : TauCeti.PowerSeries.IsDistinguished r 0 (U : K⟦X⟧) :=
      (TauCeti.PowerSeries.gaussNorm_sub_one_lt_one_iff hr0 (hUent.isRestricted r) hU0).mp hUlt
    refine ⟨?_, hPdeg, hP0, hUent.isRestricted r, hU0, hUlt, hmul⟩
    rw [hmul, ← add_zero s.card]
    exact hPdist.mul hUdist hr0 (norm_mul _ _)

/-- *Multiplicities of zeros of the canonical product.* Let $`\alpha : \iota \to K` be a family of
nonzero elements of a complete ultrametric normed field {lean}`K` with $`\|\alpha i\| \to \infty`
cofinitely. In every complete normed field extension {lean}`L` of {lean}`K`, the multiplicity of any
$`x \in L` as a zero of $`\prod_i (1 - \alpha_i^{-1} X)` (the order of its Taylor translate at
{lean}`x`) is the cardinality of the fiber {lean}`{i : ι | algebraMap K L (α i) = x}`. -/
theorem order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X [CompleteSpace K]
    {ι L : Type*} [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    {α : ι → K} (hα : Tendsto (fun i ↦ ‖α i‖) cofinite atTop) (hα0 : ∀ i, α i ≠ 0) (x : L) :
    (_root_.PowerSeries.taylor x (_root_.PowerSeries.map (algebraMap K L)
      ((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
        (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :
          _root_.PowerSeries.IsEntire.subring K) : K⟦X⟧))).order =
      {i : ι | algebraMap K L (α i) = x}.encard := by
  classical
  set r : ℝ := max ‖x‖ 1
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx : ‖x‖ ≤ r := le_max_left _ _
  have hfin : {i : ι | ‖α i‖ ≤ r}.Finite := by
    simpa only [not_lt] using eventually_cofinite.mp (hα.eventually_gt_atTop r)
  set s : Finset ι := hfin.toFinset
  have hs : ∀ i, i ∈ s ↔ ‖α i‖ ≤ r := fun i ↦ hfin.mem_toFinset
  set F : _root_.PowerSeries.IsEntire.subring K :=
    ∏' i, _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
  have hF0 : (F : K⟦X⟧) ≠ 0 := by
    intro h
    have h1 : _root_.PowerSeries.constantCoeff (F : K⟦X⟧) = 1 := by simp [F]
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hFent : (F : K⟦X⟧).IsEntire := _root_.PowerSeries.IsEntire.mem_subring.mp F.property
  have hdisc := isDiscPreparation_tprod_polynomialHom_one_sub_C_inv_mul_X hα hα0 hr0.le hs
  rw [(hFent.isRestricted r).order_taylor_eq_count_zeroMultiset hr0 hF0 hx,
    hdisc.zeroMultiset_eq_roots_map hr0,
    Polynomial.prod_one_sub_C_inv_mul_X_eq_C_mul_prod_X_sub_C s fun i _ ↦ hα0 i,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  have hc0 : algebraMap K L (∏ i ∈ s, (-α i)⁻¹) ≠ 0 :=
    (map_ne_zero _).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (neg_ne_zero.mpr (hα0 i)))
  have hmap_lin : (∏ i ∈ s, (Polynomial.X - Polynomial.C (α i)).map (algebraMap K L)) =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (algebraMap K L (α i))) := by simp
  rw [hmap_lin, Polynomial.roots_C_mul_prod_X_sub_C s _ hc0, Multiset.count_map]
  have hset : {i : ι | algebraMap K L (α i) = x} =
      ↑(s.filter fun i ↦ x = algebraMap K L (α i)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hs, @eq_comm L _ x]
    exact ⟨fun h ↦ ⟨by rw [← norm_algebraMap' L (α i), ← h]; exact hx, h⟩, fun h ↦ h.2⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_def, Finset.filter_val]

/-- *Zero multiset of the canonical product on a closed disc.* Let $`\alpha : \iota \to K` be a
family of nonzero elements of a complete ultrametric normed field {lean}`K` with
$`\|\alpha i\| \to \infty` cofinitely, and let {lean}`s` be the finite set of indices with
$`\|\alpha i\| \le r` (for any real {lean}`r`, including $`r \le 0`). In every complete normed field
extension {lean}`L` of {lean}`K`, the zero multiset of $`\prod_i (1 - \alpha_i^{-1} X)` on the
closed disc of radius {lean}`r` is the multiset image of {lean}`s` under {lean}`algebraMap K L ∘ α`.
-/
theorem zeroMultiset_tprod_polynomialHom_one_sub_C_inv_mul_X [CompleteSpace K]
    {ι L : Type*} [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    {α : ι → K} (hα : Tendsto (fun i ↦ ‖α i‖) cofinite atTop) (hα0 : ∀ i, α i ≠ 0)
    {r : ℝ} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ ‖α i‖ ≤ r) :
    (((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :
        _root_.PowerSeries.IsEntire.subring K) : K⟦X⟧)).zeroMultiset r L =
      s.val.map fun i ↦ algebraMap K L (α i) := by
  classical
  refine _root_.PowerSeries.zeroMultiset_eq_of_order_taylor_eq (fun z hz ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_algebraMap']
    exact (hs i).mp hi
  · rw [order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X hα hα0 x, Multiset.count_map]
    have hset : {i : ι | algebraMap K L (α i) = x} =
        ↑(s.filter fun i ↦ x = algebraMap K L (α i)) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, hs, @eq_comm L _ x]
      exact ⟨fun h ↦ ⟨by rw [← norm_algebraMap' L (α i), ← h]; exact hx, h⟩, fun h ↦ h.2⟩
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_def, Finset.filter_val]

/-- *Zeros of the canonical product in a field extension.* Let $`\alpha : \iota \to K` be a family
of nonzero elements of a complete ultrametric normed field {lean}`K` with $`\|\alpha i\| \to \infty`
cofinitely. In every complete normed field extension {lean}`L` of {lean}`K`, a point $`x : L` is a
zero of $`\prod_i (1 - \alpha_i^{-1} X)` if and only if
$`x = \operatorname{algebraMap}_{K,L}(\alpha(i))` for some $`i`. -/
theorem evalAt_tprod_polynomialHom_one_sub_C_inv_mul_X_eq_zero_iff [CompleteSpace K]
    {ι L : Type*} [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    {α : ι → K} (hα : Tendsto (fun i ↦ ‖α i‖) cofinite atTop) (hα0 : ∀ i, α i ≠ 0) (x : L) :
    (((∏' i, _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X) :
        _root_.PowerSeries.IsEntire.subring K) : K⟦X⟧)).evalAt x = 0 ↔
      ∃ i, algebraMap K L (α i) = x := by
  rw [← _root_.PowerSeries.evalAt_map_algebraMap (S := L),
    ← _root_.PowerSeries.constantCoeff_taylor,
    ← _root_.PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,
    order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X hα hα0 x, ne_eq, Set.encard_eq_zero]
  exact Set.ne_empty_iff_nonempty.trans Set.nonempty_def

/-- *Enumeration-independent unconditional Weierstrass product.* Let {lean}`f` be an entire power
series with constant coefficient $`1` over an algebraically closed complete ultrametric normed field
{lean}`K`. For any indexing type {lean}`ι` and any family $`\alpha : \iota \to K` listing each point
$`x : K` as many times as the multiplicity of {lean}`f` at $`x` (the order of its Taylor translate),
the factors $`1 - \alpha_i^{-1} X` have unconditional product {lean}`f` in
{lean}`PowerSeries.IsEntire.subring K`. -/
theorem _root_.PowerSeries.IsEntire.hasProd_polynomialHom_one_sub_C_inv_mul_X
    [CompleteSpace K] [IsAlgClosed K] {f : K⟦X⟧} (hf : f.IsEntire)
    (h0 : _root_.PowerSeries.constantCoeff f = 1) {ι : Type*} {α : ι → K}
    (hα : ∀ x : K, {i : ι | α i = x}.encard = (_root_.PowerSeries.taylor x f).order) :
    HasProd (fun i ↦ _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C (α i)⁻¹ * Polynomial.X))
      ⟨f, _root_.PowerSeries.IsEntire.mem_subring.mpr hf⟩ := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h0
  have hα0 : ∀ i, α i ≠ 0 := by
    intro i hi
    have h1 : (1 : ℕ∞) ≤ (_root_.PowerSeries.taylor 0 f).order := by
      rw [← hα 0]
      exact Set.one_le_encard_iff_nonempty.mpr ⟨i, hi⟩
    have h0' : (_root_.PowerSeries.taylor 0 f).order = 0 := by
      simp [_root_.PowerSeries.order_eq_zero_iff_constantCoeff_ne_zero, h0]
    rw [h0'] at h1
    exact absurd h1 (by decide)
  have hgrow : Tendsto (fun i ↦ ‖α i‖) cofinite atTop :=
    hf.tendsto_norm_cofinite_atTop_of_encard_le_order_taylor (L := K) hf0 fun i ↦ by
      rw [Algebra.algebraMap_self, _root_.PowerSeries.map_id, id_eq, hα (α i)]
  have hm := multipliable_polynomialHom_one_sub_C_inv_mul_X hgrow
  set G : _root_.PowerSeries.IsEntire.subring K :=
    ∏' i, _root_.PowerSeries.IsEntire.polynomialHom (1 - Polynomial.C (α i)⁻¹ * Polynomial.X)
  have hGeq : f = (G : K⟦X⟧) := by
    refine hf.eq_of_order_taylor_eq (_root_.PowerSeries.IsEntire.mem_subring.mp G.property) h0
      (by simp [G]) fun x ↦ ?_
    have hord := order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X (L := K) hgrow hα0 x
    simp only [Algebra.algebraMap_self, _root_.PowerSeries.map_id, id_eq] at hord
    exact (hα x).symm.trans hord.symm
  have hsub : G = ⟨f, _root_.PowerSeries.IsEntire.mem_subring.mpr hf⟩ := Subtype.ext hGeq.symm
  exact hsub ▸ hm.hasProd

/-- *Existence of a countable canonical Weierstrass product.* Over an algebraically closed complete
ultrametric normed field {lean}`K`, every entire power series {lean}`f` with constant coefficient
$`1` admits a countable family $`\alpha : \iota \to K` of nonzero elements listing the zeros of
{lean}`f` with their multiplicities such that $`\prod_i (1 - \alpha_i^{-1} X)` converges
unconditionally to {lean}`f` in {lean}`PowerSeries.IsEntire.subring K`. -/
theorem _root_.PowerSeries.IsEntire.exists_countable_hasProd_polynomialHom_one_sub_C_inv_mul_X
    [CompleteSpace K] [IsAlgClosed K] {f : K⟦X⟧} (hf : f.IsEntire)
    (h0 : _root_.PowerSeries.constantCoeff f = 1) :
    ∃ (ι : Type u) (_ : Countable ι) (α : ι → K), (∀ i, α i ≠ 0) ∧
      (∀ x : K, {i : ι | α i = x}.encard = (_root_.PowerSeries.taylor x f).order) ∧
      HasProd (fun i ↦ _root_.PowerSeries.IsEntire.polynomialHom
        (1 - Polynomial.C (α i)⁻¹ * Polynomial.X))
        ⟨f, _root_.PowerSeries.IsEntire.mem_subring.mpr hf⟩ := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h0
  have hcnt : {x : K | f.evalAt x = 0}.Countable := by
    simpa only [Algebra.algebraMap_self, _root_.PowerSeries.map_id, id_eq] using
      hf.countable_setOf_evalAt_eq_zero (L := K) hf0
  have : Countable {x : K | f.evalAt x = 0} := hcnt.to_subtype
  let ι : Type u :=
    Σ x : {x : K | f.evalAt x = 0}, Fin (_root_.PowerSeries.taylor x.val f).order.toNat
  let α : ι → K := fun p ↦ p.1.val
  have hα0 : ∀ i, α i ≠ 0 := by
    rintro ⟨⟨x, hx⟩, _⟩ rfl
    have hx0 : f.evalAt (0 : K) = 0 := hx
    rw [_root_.PowerSeries.evalAt_at_zero, Algebra.algebraMap_self_apply, h0] at hx0
    exact one_ne_zero hx0
  have hα : ∀ x : K, {i : ι | α i = x}.encard = (_root_.PowerSeries.taylor x f).order := by
    intro x
    by_cases hx : f.evalAt x = 0
    · have hfib : {i : ι | α i = x} = {i : ι | i.1 = ⟨x, hx⟩} := by
        ext i
        simp [α, Subtype.ext_iff]
      rw [hfib, Set.encard_setOf_sigma_fst_eq, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, ENat.natCast_toNat_eq_self.mpr (hf.order_taylor_ne_top hf0 x)]
    · have hemp : {i : ι | α i = x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        hx (hi ▸ i.1.property)
      have hord : (_root_.PowerSeries.taylor x f).order = 0 := by
        by_contra hne
        exact hx ((_root_.PowerSeries.constantCoeff_taylor x f).symm.trans
          (_root_.PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hne))
      rw [hemp, Set.encard_empty, hord]
  exact ⟨ι, inferInstance, α, hα0, hα, hf.hasProd_polynomialHom_one_sub_C_inv_mul_X h0 hα⟩

/-- *Existence of an entire series with prescribed zero divisor (normalised at $`0`).* Given
$`m : K \to \mathbb{N}` with {lean}`m 0 = 0` whose support meets every closed disc in a finite set,
there exists an entire series over {lean}`K` with constant coefficient $`1` whose Taylor order at
each $`x : K` is $`m(x)`. -/
theorem exists_isEntire_constantCoeff_eq_one_order_taylor_eq
    [CompleteSpace K] {m : K → ℕ} (hm : ∀ r : ℝ, {x | ‖x‖ ≤ r ∧ m x ≠ 0}.Finite)
    (hm0 : m 0 = 0) :
    ∃ f : K⟦X⟧, f.IsEntire ∧ _root_.PowerSeries.constantCoeff f = 1 ∧
      ∀ x : K, (_root_.PowerSeries.taylor x f).order = m x := by
  let ι := Σ x : K, Fin (m x)
  have hα : ∀ p : ι, p.fst ≠ 0 := by
    rintro ⟨x, hx⟩ rfl
    rw [hm0] at hx
    exact Fin.elim0 hx
  have hfin : Tendsto (fun p : ι ↦ ‖p.fst‖) cofinite atTop := by
    rw [← northcott_iff_tendsto, northcott_iff]
    intro r
    refine Set.Finite.of_finite_fibers Sigma.fst ?_ fun x _ ↦ ?_
    · refine (hm r).subset ?_
      rintro x ⟨⟨y, hy⟩, hle, rfl⟩
      exact ⟨hle, Nat.ne_of_gt (Fin.pos hy)⟩
    · rw [← Set.range_sigmaMk]
      exact (Set.finite_range _).inter_of_right _
  set F : _root_.PowerSeries.IsEntire.subring K :=
    ∏' p : ι, _root_.PowerSeries.IsEntire.polynomialHom
      (1 - Polynomial.C p.fst⁻¹ * Polynomial.X)
  refine ⟨F, _root_.PowerSeries.IsEntire.mem_subring.mp F.property, by simp [F], fun x ↦ ?_⟩
  have hord := order_taylor_tprod_polynomialHom_one_sub_C_inv_mul_X (L := K) hfin hα x
  simp only [Algebra.algebraMap_self, _root_.PowerSeries.map_id, id_eq, RingHom.id_apply] at hord
  rw [hord, Set.encard_setOf_sigma_fst_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- *Existence of an entire series with prescribed zero divisor.* Given $`m : K \to \mathbb{N}`
whose support meets every closed disc in a finite set, there exists a nonzero entire series over
{lean}`K` whose Taylor order at every $`x : K` is $`m(x)`. -/
theorem exists_isEntire_order_taylor_eq [CompleteSpace K] {m : K → ℕ}
    (hm : ∀ r : ℝ, {x | ‖x‖ ≤ r ∧ m x ≠ 0}.Finite) :
    ∃ f : K⟦X⟧, f.IsEntire ∧ f ≠ 0 ∧ ∀ x : K, (_root_.PowerSeries.taylor x f).order = m x := by
  classical
  let m' : K → ℕ := Function.update m 0 0
  have hm' : ∀ r : ℝ, {x | ‖x‖ ≤ r ∧ m' x ≠ 0}.Finite := fun r ↦
    (hm r).subset fun x ⟨hx, hne⟩ ↦ ⟨hx, by
      by_cases hx0 : x = 0
      · simp [m', hx0] at hne
      · simpa [m', hx0] using hne⟩
  obtain ⟨g, hg, hg0, hord⟩ :=
    exists_isEntire_constantCoeff_eq_one_order_taylor_eq hm' (by simp [m'])
  refine ⟨_root_.PowerSeries.X ^ m 0 * g, (_root_.PowerSeries.isEntire_X.pow _).mul hg,
    mul_ne_zero (pow_ne_zero _ _root_.PowerSeries.X_ne_zero) ?_, fun x ↦ ?_⟩
  · rintro rfl
    simp at hg0
  · rw [(_root_.PowerSeries.isEntire_X.pow _).taylor_mul hg x, _root_.PowerSeries.order_mul,
      _root_.PowerSeries.order_taylor_X_pow, hord x]
    by_cases hx : x = 0 <;> simp [m', hx]

/-- *Unique normalised entire series with prescribed zeros.* Over an algebraically closed complete
ultrametric normed field, there is a unique entire series with constant coefficient $`1` and a given
multiplicity function $`m : K \to \mathbb{N}` with {lean}`m 0 = 0` whose support meets every closed
disc in a finite set. -/
theorem existsUnique_isEntire_constantCoeff_eq_one_order_taylor_eq
    [CompleteSpace K] [IsAlgClosed K] {m : K → ℕ}
    (hm : ∀ r : ℝ, {x | ‖x‖ ≤ r ∧ m x ≠ 0}.Finite) (hm0 : m 0 = 0) :
    ∃! f : K⟦X⟧, f.IsEntire ∧ _root_.PowerSeries.constantCoeff f = 1 ∧
      ∀ x : K, (_root_.PowerSeries.taylor x f).order = m x := by
  obtain ⟨f, hf, hf0, hord⟩ :=
    exists_isEntire_constantCoeff_eq_one_order_taylor_eq hm hm0
  refine ⟨f, ⟨hf, hf0, hord⟩, fun g ⟨hg, hg0, hord'⟩ ↦
    hg.eq_of_order_taylor_eq hf hg0 hf0 fun x ↦ (hord' x).trans (hord x).symm⟩

/-- *Pointwise unconditional product expansion of an entire series.* Over an algebraically closed
complete ultrametric normed field {lean}`K`, for any entire series {lean}`f` with constant
coefficient $`1`, any indexing $`\alpha : \iota \to K` of its zeros with multiplicity, and any
element {lean}`b` of a complete normed commutative {lean}`K`-algebra with bounded scalar action,
$`f(b) = \prod_i (1 - \alpha_i^{-1} \bullet b)` unconditionally. -/
theorem _root_.PowerSeries.IsEntire.hasProd_evalAt_one_sub_inv_smul [CompleteSpace K]
    [IsAlgClosed K] {A ι : Type*} [NormedCommRing A] [Algebra K A] [IsBoundedSMul K A]
    [CompleteSpace A] {f : K⟦X⟧} (hf : f.IsEntire) (h0 : _root_.PowerSeries.constantCoeff f = 1)
    {α : ι → K} (hα : ∀ x : K, {i : ι | α i = x}.encard = (_root_.PowerSeries.taylor x f).order)
    (b : A) :
    HasProd (fun i ↦ 1 - (α i)⁻¹ • b) (f.evalAt b) := by
  have hprod := evalAt_hasProd (hf.hasProd_polynomialHom_one_sub_C_inv_mul_X h0 hα) b
  exact hprod.congr_fun fun i ↦ by
    simp [_root_.PowerSeries.evalAt_one_sub_C_mul_X]

end NormedField

end TauCeti.PowerSeries.IsEntire
