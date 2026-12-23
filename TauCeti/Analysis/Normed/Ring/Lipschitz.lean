/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Topology.MetricSpace.Equicontinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz constants of multiplication and commutators in seminormed rings

In a nonunital seminormed ring $`A`, left and right multiplication by a fixed element $`a : A` are
$`\|a\|_+`-Lipschitz ({forward}`TauCeti.lipschitzWith_mul_left` and
{forward}`TauCeti.lipschitzWith_mul_right`), specializing {name}`lipschitzWith_smul` via
{name}`NonUnitalSeminormedRing.isBoundedSMul` and
{name}`NonUnitalSeminormedRing.isBoundedSMulOpposite` (and dual to
{name}`antilipschitzWith_mul_left` and {name}`antilipschitzWith_mul_right` for strictly
multiplicative norms). Subtracting the two gives a $`(2 \cdot \|a\|_+)`-Lipschitz bound for the
commutator map $`b \mapsto a \cdot b - b \cdot a`
({forward}`TauCeti.lipschitzWith_commutator_left`). Along any filter eventually contained in the
closed unit ball, and more generally along any filter eventually bounded in norm by $`K`, left and
right multiplication are eventually $`K`-Lipschitz
({forward}`TauCeti.eventually_lipschitzWith_mul_left` and
{forward}`TauCeti.eventually_lipschitzWith_mul_right`), and the commutator maps
$`a \mapsto e \cdot a - a \cdot e` are eventually $`(2 \cdot K)`-Lipschitz
({forward}`TauCeti.eventually_lipschitzWith_commutator_left`), so commutator convergence to $`0`
extends from a subset $`sA` to $`\operatorname{closure}(sA)`
({forward}`TauCeti.tendsto_commutator_of_mem_closure`). Similarly, left and right approximate-unit
convergence $`e \cdot y \to y` and $`y \cdot e \to y` extend from a subset $`s` to
$`\operatorname{closure}(s)` ({forward}`TauCeti.tendsto_mul_right_of_mem_closure` and
{forward}`TauCeti.tendsto_mul_left_of_mem_closure`). In particular, $`e \cdot h \to h` extends to
$`e \cdot x \to x` for every $`x \in \operatorname{closure}(h \cdot A)`, and $`h \cdot e \to h` to
$`x \cdot e \to x` for every $`x \in \operatorname{closure}(A \cdot h)`
({forward}`TauCeti.tendsto_mul_right_of_mem_closure_range_mul_left` and
{forward}`TauCeti.tendsto_mul_left_of_mem_closure_range_mul_right`); for a strictly positive element
$`h` of a C⋆-algebra these closures are the whole algebra.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {A : Type*} [NonUnitalSeminormedRing A]

/-- Left multiplication $`(a \cdot \cdot)` in a seminormed ring is {lean}`‖a‖₊`-Lipschitz. -/
theorem lipschitzWith_mul_left (a : A) : LipschitzWith ‖a‖₊ (a * ·) := fun x y => by
  simpa only [smul_eq_mul] using lipschitzWith_smul a x y

/-- Right multiplication $`(\cdot \cdot a)` in a seminormed ring is {lean}`‖a‖₊`-Lipschitz. -/
theorem lipschitzWith_mul_right (a : A) : LipschitzWith ‖a‖₊ (· * a) := fun x y => by
  simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, MulOpposite.nnNorm_op] using
    lipschitzWith_smul (MulOpposite.op a) x y

/-- Taking the commutator $`b \mapsto a \cdot b - b \cdot a` with a fixed left factor {lean}`a` in a
seminormed ring is {lean}`(2 * ‖a‖₊)`-Lipschitz. -/
theorem lipschitzWith_commutator_left (a : A) :
    LipschitzWith (2 * ‖a‖₊) (fun b => a * b - b * a) :=
  two_mul ‖a‖₊ ▸ (lipschitzWith_mul_left a).sub (lipschitzWith_mul_right a)

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K`, then the
left-multiplication maps $`(e \cdot \cdot)` are eventually {lean}`K`-Lipschitz along {lean}`l`. -/
theorem eventually_lipschitzWith_mul_left {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith K (e * ·) :=
  hnorm.mono fun e he => (lipschitzWith_mul_left e).weaken he

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K`, then the
right-multiplication maps $`(\cdot \cdot e)` are eventually {lean}`K`-Lipschitz along {lean}`l`. -/
theorem eventually_lipschitzWith_mul_right {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith K (· * e) :=
  hnorm.mono fun e he => (lipschitzWith_mul_right e).weaken he

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K`, then the commutator
maps $`a \mapsto e \cdot a - a \cdot e` are eventually $`(2 \cdot K)`-Lipschitz along {lean}`l`. -/
theorem eventually_lipschitzWith_commutator_left {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) :
    ∀ᶠ e in l, LipschitzWith (2 * K) (fun a => e * a - a * e) :=
  hnorm.mono fun e he => (lipschitzWith_commutator_left e).weaken (by gcongr)

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K` and $`e \cdot y \to y`
for $`y` in a subset {lean}`s`, then $`e \cdot x \to x` for every {lean}`x ∈ closure s`. -/
theorem tendsto_mul_right_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {s : Set A} (hs : ∀ y ∈ s, Tendsto (· * y) l (𝓝 y)) {x : A} (hx : x ∈ closure s) :
    Tendsto (· * x) l (𝓝 x) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_mul_left hnorm) continuousWithinAt_id hs hx

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K` and $`y \cdot e \to y`
for $`y` in a subset {lean}`s`, then $`x \cdot e \to x` for every {lean}`x ∈ closure s`. -/
theorem tendsto_mul_left_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {s : Set A} (hs : ∀ y ∈ s, Tendsto (y * ·) l (𝓝 y)) {x : A} (hx : x ∈ closure s) :
    Tendsto (x * ·) l (𝓝 x) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_mul_right hnorm) continuousWithinAt_id hs hx

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K` and $`e \cdot h \to h`,
then $`e \cdot x \to x` for every $`x \in \operatorname{closure}(h \cdot A)`. -/
theorem tendsto_mul_right_of_mem_closure_range_mul_left {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) {h : A} (hh : Tendsto (· * h) l (𝓝 h)) {x : A}
    (hx : x ∈ closure (Set.range (h * ·))) :
    Tendsto (· * x) l (𝓝 x) :=
  tendsto_mul_right_of_mem_closure hnorm (by
    rintro _ ⟨b, rfl⟩
    simpa only [mul_assoc] using hh.mul_const b) hx

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K` and $`h \cdot e \to h`,
then $`x \cdot e \to x` for every $`x \in \operatorname{closure}(A \cdot h)`. -/
theorem tendsto_mul_left_of_mem_closure_range_mul_right {l : Filter A} {K : ℝ≥0}
    (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K) {h : A} (hh : Tendsto (h * ·) l (𝓝 h)) {x : A}
    (hx : x ∈ closure (Set.range (· * h))) :
    Tendsto (x * ·) l (𝓝 x) :=
  tendsto_mul_left_of_mem_closure hnorm (by
    rintro _ ⟨b, rfl⟩
    simpa only [mul_assoc] using hh.const_mul b) hx

/-- If elements along a filter {lean}`l` eventually satisfy $`\|e\|_+ \le K` and commutators
$`e \cdot b - b \cdot e` tend to $`0` for $`b` in a subset {lean}`sA`, then
$`e \cdot a - a \cdot e \to 0` for every {lean}`a ∈ closure sA`. -/
theorem tendsto_commutator_of_mem_closure {l : Filter A} {K : ℝ≥0} (hnorm : ∀ᶠ e in l, ‖e‖₊ ≤ K)
    {sA : Set A} (hcomm : ∀ b ∈ sA, Tendsto (fun e => e * b - b * e) l (𝓝 0))
    {a : A} (ha : a ∈ closure sA) :
    Tendsto (fun e => e * a - a * e) l (𝓝 0) :=
  tendsto_of_mem_closure_of_lipschitzWith
    (eventually_lipschitzWith_commutator_left hnorm)
    continuousWithinAt_const hcomm ha

end TauCeti
