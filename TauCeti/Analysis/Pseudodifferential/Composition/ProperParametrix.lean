/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Composition.ProperSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Properly supported parametrices

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` with values in continuous $`\mathbb{C}`-linear
maps from $`V` to $`W`. A parametrix symbol $`b` of $`a`
({name}`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`) inverts $`a` on the level
of formal compositions, $`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`. Turning it into an
operator identity needs the composition symbol of
$`\operatorname{Op}(b) \circ \operatorname{Op}(a)`, and $`b \# a` is only defined when $`a` has
compact spatial support; this is why the local parametrix
{name}`TauCeti.Symbol.isSmoothing_sharp_sub_ofSpatial` first cuts $`a` off in the position. This
file removes that restriction with properly supported operators. Replacing $`b` by a symbol $`q` of
finite propagation that differs from it by a smoothing symbol
({name}`TauCeti.Symbol.exists_isSmoothing_sub_and_hasNearDiagonalKernel`), the composition symbol
{name}`TauCeti.Symbol.properSharp` of $`q` and $`a` of
$`\operatorname{Op}(q) \circ \operatorname{Op}(a)` exists for every $`a`,
and it is $`1` up to a smoothing symbol. So $`\operatorname{Op}(q)` is a *properly supported left
parametrix* of $`\operatorname{Op}(a)` on all of $`\mathbb{R}^n`:

$`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u`, with $`r` smoothing,

for every Schwartz function $`u` such that $`\operatorname{Op}(a) u` has compact support, with no
condition on the spatial support of $`a` and no uniformity of the symbol estimates in the position.
When $`a` has finite propagation as well, the same $`q` is a right parametrix, and both remainders
have finite propagation: $`\operatorname{Op}(q)` is a *two-sided properly supported parametrix*,
with properly supported smoothing remainders, on the compactly supported Schwartz functions.

## Main results

* {forward}`TauCeti.Symbol.isSmoothing_properSharp_sub_iff_left`,
  {forward}`TauCeti.Symbol.isSmoothing_properSharp_sub_iff_right`: a symbol of finite propagation is
  a left (right) parametrix symbol exactly when its composition symbol with $`a` is $`1` up to a
  smoothing symbol.
* {forward}`TauCeti.Symbol.IsEllipticAbove.exists_hasNearDiagonalKernel_isSmoothing_properSharp_sub`:
  a symbol elliptic above some radius has, for every $`\varepsilon > 0`, a parametrix symbol of
  propagation at most $`\varepsilon` whose composition symbols with $`a` on both sides are $`1` up
  to smoothing symbols.
* {forward}`TauCeti.Symbol.quantizeSchwartzValue_quantizeSchwartzValue_eq_add`: the operator
  identity $`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u` with $`r`
  equal to {name}`TauCeti.Symbol.properSharp` of $`q` and $`a` (with $`hq`) minus $`1` behind the
  parametrix statements.
* {forward}`TauCeti.Symbol.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_of_isAsymptoticSum`:
  a left parametrix symbol yields a properly supported left parametrix.
* {forward}`TauCeti.Symbol.IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add`:
  *the properly supported left parametrix* of an elliptic symbol.
* {forward (full := TauCeti.Symbol.IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_and_eq_add)}`Symbol.IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_and_eq_add`:
  *the two-sided properly supported parametrix* of a properly supported elliptic symbol.
* {forward}`TauCeti.ClassicalSymbol.IsElliptic.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add`:
  the properly supported left parametrix of an elliptic classical symbol, with no radius of
  invertibility uniform in the position.
* {forward}`TauCeti.Symbol.isSmoothing_sub_of_isSmoothing_properSharp_sub`: properly supported left
  and right parametrices agree modulo smoothing symbols.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_, September 2008,
  Lecture I, (1.21)–(1.28) and (4.1)–(4.6).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open Filter

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m ε ε' : ℝ}

/-! ### Parametrix symbols of finite propagation -/

/-- *Left parametrix symbols of finite propagation.* A symbol {lean}`b` of order $`-m` and finite
propagation is a left parametrix symbol of {lean}`a`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, exactly when the composition symbol
{lean}`b.properSharp hb a` of $`\operatorname{Op}(b) \circ \operatorname{Op}(a)` is $`1` up to a
smoothing symbol. No condition on the spatial support of {lean}`a` is needed. -/
theorem isSmoothing_properSharp_sub_iff_left {a : Symbol n V W m} {b : Symbol n W V (-m)}
    (hb : b.HasNearDiagonalKernel ε) :
    (b.properSharp hb a - inclusion (neg_add_cancel m).ge (const (.id ℂ V))).IsSmoothing ↔
      IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k) (inclusion (by simp) (const (.id ℂ V)))
        (b.sharpTerm a) :=
  ((isAsymptoticSum_properSharp hb a).isAsymptoticSum_inclusion_iff_isSmoothing_sub
    (tendsto_atBot_add_const_left atTop (-m + m)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) _ _ _).symm

/-- *Right parametrix symbols of finite propagation.* For a symbol {lean}`a` of order {lean}`m` and
finite propagation, a symbol {lean}`b` of order $`-m` is a right parametrix symbol of {lean}`a`,
$`1 \sim \sum_k \operatorname{sharpTerm}(a, b, k)`, exactly when the composition symbol
{lean}`a.properSharp ha b` of $`\operatorname{Op}(a) \circ \operatorname{Op}(b)` is $`1` up to a
smoothing symbol. No condition on the spatial support of {lean}`b` is needed. -/
theorem isSmoothing_properSharp_sub_iff_right {a : Symbol n V W m} (ha : a.HasNearDiagonalKernel ε)
    {b : Symbol n W V (-m)} :
    (a.properSharp ha b - inclusion (add_neg_cancel m).ge (const (.id ℂ W))).IsSmoothing ↔
      IsAsymptoticSum (m := fun k : ℕ ↦ m + -m - k) (inclusion (by simp) (const (.id ℂ W)))
        (a.sharpTerm b) :=
  ((isAsymptoticSum_properSharp ha b).isAsymptoticSum_inclusion_iff_isSmoothing_sub
    (tendsto_atBot_add_const_left atTop (m + -m)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) _ _ _).symm

/-- *Uniqueness of properly supported parametrices.* A left parametrix {lean}`q` of finite
propagation and a right parametrix {lean}`q'` of a symbol {lean}`a` of finite propagation, in the
sense that {lean}`q.properSharp hq a` minus $`1` and {lean}`a.properSharp ha q'` minus $`1` are
smoothing, differ by a smoothing symbol. -/
theorem isSmoothing_sub_of_isSmoothing_properSharp_sub {a : Symbol n V W m}
    (ha : a.HasNearDiagonalKernel ε) {q q' : Symbol n W V (-m)} {δ : ℝ}
    (hq : q.HasNearDiagonalKernel δ)
    (hL : (q.properSharp hq a - inclusion (neg_add_cancel m).ge (const (.id ℂ V))).IsSmoothing)
    (hR : (a.properSharp ha q' - inclusion (add_neg_cancel m).ge (const (.id ℂ W))).IsSmoothing) :
    (q - q').IsSmoothing :=
  isSmoothing_sub_of_isAsymptoticSum_sharpTerm ((isSmoothing_properSharp_sub_iff_left hq).1 hL)
    ((isSmoothing_properSharp_sub_iff_right ha).1 hR)

/-- *Elliptic symbols have parametrix symbols of finite propagation.* If {lean}`a` is elliptic above
some radius, then for every $`\varepsilon > 0` there is a symbol $`q` of order $`-m` and propagation
at most {lean}`ε` such that the composition symbol {name}`TauCeti.Symbol.properSharp` of $`q` and
$`a` of $`\operatorname{Op}(q) \circ \operatorname{Op}(a)` is $`1` up to a smoothing symbol, and so
is the composition symbol {name}`TauCeti.Symbol.properSharp` of $`a` and $`q` of
$`\operatorname{Op}(a) \circ \operatorname{Op}(q)`
whenever {lean}`a` has finite propagation. -/
theorem IsEllipticAbove.exists_hasNearDiagonalKernel_isSmoothing_properSharp_sub
    {a : Symbol n V W m} {R : ℝ} (ha : a.IsEllipticAbove R) (hε : 0 < ε) :
    ∃ q : Symbol n W V (-m), ∃ hq : q.HasNearDiagonalKernel ε,
      (q.properSharp hq a - inclusion (neg_add_cancel m).ge (const (.id ℂ V))).IsSmoothing ∧
      ∀ ε' (ha' : a.HasNearDiagonalKernel ε'),
        (a.properSharp ha' q - inclusion (add_neg_cancel m).ge (const (.id ℂ W))).IsSmoothing := by
  obtain ⟨b, hbL, hbR⟩ := ha.exists_isAsymptoticSum_sharpTerm
  obtain ⟨q, hqb, hq⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel b hε
  exact ⟨q, hq, (isSmoothing_properSharp_sub_iff_left hq).2
    (isAsymptoticSum_sharpTerm_of_isSmoothing_sub_left hbL hqb), fun _ ha' ↦
    (isSmoothing_properSharp_sub_iff_right ha').2
      (isAsymptoticSum_sharpTerm_of_isSmoothing_sub_right hbR hqb)⟩

/-! ### The operator identities -/

/-- *The parametrix identity.* If {lean}`q` has finite propagation and $`\operatorname{Op}(a) u` has
compact support, then $`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u`
for the symbol $`r` equal to {lean}`q.properSharp hq a` minus $`1`, which is smoothing when
{lean}`q` is a left parametrix symbol of {lean}`a`
({name}`TauCeti.Symbol.isSmoothing_properSharp_sub_iff_left`). -/
theorem quantizeSchwartzValue_quantizeSchwartzValue_eq_add {μ μ' : ℝ} {a : Symbol n V W μ}
    {q : Symbol n W V μ'} (hq : q.HasNearDiagonalKernel ε) (h : 0 ≤ μ' + μ)
    {u : SchwartzMap (CoordinateSpace n) V}
    (hu : HasCompactSupport (quantizeSchwartzValue a.coefficient u)) (x : CoordinateSpace n) :
    quantizeSchwartzValue q.coefficient (hu.toSchwartzMap (a.contDiff_quantizeSchwartzValue u)) x =
      u x + quantizeSchwartzValue
        (q.properSharp hq a - inclusion h (const (.id ℂ V))).coefficient u x := by
  rw [← quantizeSchwartzValue_properSharp_of_hasCompactSupport hq a hu x,
    ← sub_add_cancel (q.properSharp hq a).coefficient (inclusion h (const (.id ℂ V))).coefficient,
    ← coefficient_sub, quantizeSchwartzValue_coefficient_add, add_comm, coefficient_inclusion,
    funext (coefficient_const (n := n) (.id ℂ V)), quantizeSchwartzValue_id]

/-- *The properly supported left parametrix of a left parametrix symbol.* Let {lean}`b` be a left
parametrix symbol of a symbol {lean}`a` of order {lean}`m`,
$`1 \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, with no condition on the spatial support of
{lean}`a`. For every $`\varepsilon > 0` there are a symbol $`q` of order $`-m` and propagation at
most {lean}`ε` and a smoothing symbol $`r` with

$`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u`

for every Schwartz function $`u` such that $`\operatorname{Op}(a) u` has compact support. -/
theorem exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_of_isAsymptoticSum
    {a : Symbol n V W m} {b : Symbol n W V (-m)}
    (hb : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k) (inclusion (by simp) (const (.id ℂ V)))
      (b.sharpTerm a)) (hε : 0 < ε) :
    ∃ q : Symbol n W V (-m), q.HasNearDiagonalKernel ε ∧
      ∃ r : Symbol n V V (-m + m), r.IsSmoothing ∧
      ∀ (u : SchwartzMap (CoordinateSpace n) V)
        (hu : HasCompactSupport (quantizeSchwartzValue a.coefficient u)) (x : CoordinateSpace n),
        quantizeSchwartzValue q.coefficient
          (hu.toSchwartzMap (a.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue r.coefficient u x := by
  obtain ⟨q, hqb, hq⟩ := exists_isSmoothing_sub_and_hasNearDiagonalKernel b hε
  exact ⟨q, hq, _, (isSmoothing_properSharp_sub_iff_left hq).2
    (isAsymptoticSum_sharpTerm_of_isSmoothing_sub_left hb hqb),
    fun u hu x ↦ quantizeSchwartzValue_quantizeSchwartzValue_eq_add hq _ hu x⟩

/-- *The properly supported left parametrix.* Let {lean}`a` be a symbol of order {lean}`m` elliptic
above some radius, with no condition on its spatial support. For every $`\varepsilon > 0` there are
a symbol $`q` of order $`-m` and propagation at most {lean}`ε` and a smoothing symbol $`r` with

$`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u`

for every Schwartz function $`u` such that $`\operatorname{Op}(a) u` has compact support. -/
theorem IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add
    {a : Symbol n V W m} {R : ℝ} (ha : a.IsEllipticAbove R) (hε : 0 < ε) :
    ∃ q : Symbol n W V (-m), q.HasNearDiagonalKernel ε ∧
      ∃ r : Symbol n V V (-m + m), r.IsSmoothing ∧
      ∀ (u : SchwartzMap (CoordinateSpace n) V)
        (hu : HasCompactSupport (quantizeSchwartzValue a.coefficient u)) (x : CoordinateSpace n),
        quantizeSchwartzValue q.coefficient
          (hu.toSchwartzMap (a.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue r.coefficient u x := by
  obtain ⟨b, hb, -⟩ := ha.exists_isAsymptoticSum_sharpTerm
  exact exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_of_isAsymptoticSum hb hε

/-- *The two-sided properly supported parametrix.* Let {lean}`a` be a symbol of order {lean}`m`
elliptic above some radius and of propagation at most $`\varepsilon' \ge 0`, so that
$`\operatorname{Op}(a)` is properly supported. For every $`\varepsilon > 0` there are a symbol $`q`
of order $`-m` and propagation at most {lean}`ε` and smoothing symbols $`r` and $`r'` of propagation
at most $`\varepsilon + \varepsilon'` with

$`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u` and
$`\operatorname{Op}(a)(\operatorname{Op}(q) v) = v + \operatorname{Op}(r') v`

for all compactly supported Schwartz functions $`u` and $`v`. -/
theorem IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_and_eq_add
    {a : Symbol n V W m} {R : ℝ} (ha : a.IsEllipticAbove R) (ha' : a.HasNearDiagonalKernel ε')
    (hε' : 0 ≤ ε') (hε : 0 < ε) :
    ∃ q : Symbol n W V (-m), ∃ hq : q.HasNearDiagonalKernel ε,
      ∃ r : Symbol n V V (-m + m), r.IsSmoothing ∧ r.HasNearDiagonalKernel (ε + ε') ∧
      ∃ r' : Symbol n W W (m + -m), r'.IsSmoothing ∧ r'.HasNearDiagonalKernel (ε + ε') ∧
      (∀ (u : SchwartzMap (CoordinateSpace n) V) (hu : HasCompactSupport u)
        (x : CoordinateSpace n),
        quantizeSchwartzValue q.coefficient
            ((ha'.hasCompactSupport_quantizeSchwartzValue hu).toSchwartzMap
              (a.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue r.coefficient u x) ∧
      ∀ (v : SchwartzMap (CoordinateSpace n) W) (hv : HasCompactSupport v)
        (x : CoordinateSpace n),
        quantizeSchwartzValue a.coefficient
            ((hq.hasCompactSupport_quantizeSchwartzValue hv).toSchwartzMap
              (q.contDiff_quantizeSchwartzValue v)) x =
          v x + quantizeSchwartzValue r'.coefficient v x := by
  obtain ⟨q, hq, hL, hR⟩ := ha.exists_hasNearDiagonalKernel_isSmoothing_properSharp_sub hε
  have hpos : 0 < ε + ε' := by linarith
  exact ⟨q, hq, _, hL,
    (hq.properSharp ha').sub ((hasNearDiagonalKernel_const _ hpos).inclusion _), _,
    hR ε' ha', ((ha'.properSharp hq).mono (add_comm ε' ε).le).sub
      ((hasNearDiagonalKernel_const _ hpos).inclusion _),
    fun u hu x ↦ quantizeSchwartzValue_quantizeSchwartzValue_eq_add hq _ _ x,
    fun v hv x ↦ quantizeSchwartzValue_quantizeSchwartzValue_eq_add ha' _ _ x⟩

end Symbol

namespace ClassicalSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m ε : ℝ}

/-- *The properly supported left parametrix of an elliptic classical symbol.* If the principal
symbol of a classical symbol {lean}`a` of order {lean}`m` is invertible at every nonzero frequency,
then for every $`\varepsilon > 0` there are a symbol $`q` of order $`-m` and propagation at most
{lean}`ε` and a smoothing symbol $`r` with
$`\operatorname{Op}(q)(\operatorname{Op}(a) u) = u + \operatorname{Op}(r) u` for every Schwartz
function $`u` such that $`\operatorname{Op}(a) u` has compact support. Unlike
{name}`TauCeti.Symbol.IsEllipticAbove.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add`, no
radius beyond which $`a(x, \xi)` is invertible at all positions is needed. -/
theorem IsElliptic.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add
    {a : ClassicalSymbol n V W m} (ha : a.IsElliptic) (hε : 0 < ε) :
    ∃ q : Symbol n W V (-m), q.HasNearDiagonalKernel ε ∧
      ∃ r : Symbol n V V (-m + m), r.IsSmoothing ∧
      ∀ (u : SchwartzMap (CoordinateSpace n) V)
        (hu : HasCompactSupport (quantizeSchwartzValue a.toSymbol.coefficient u))
        (x : CoordinateSpace n),
        quantizeSchwartzValue q.coefficient
          (hu.toSchwartzMap (a.toSymbol.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue r.coefficient u x := by
  obtain ⟨b, hb⟩ := ha.exists_isAsymptoticSum_sharpTerm_left
  exact Symbol.exists_hasNearDiagonalKernel_quantizeSchwartzValue_eq_add_of_isAsymptoticSum hb hε

end ClassicalSymbol

end TauCeti
