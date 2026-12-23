/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Analysis.Convex.MonotoneSet
public import Mathlib.Analysis.Asymptotics.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The subdifferential and conjugate-subgradient reciprocity

Let $`E` and $`F` be real vector spaces paired by $`B`, an $`\mathbb{R}`-linear map from $`E` to the
$`\mathbb{R}`-linear maps from $`F` to $`\mathbb{R}`, written $`\langle x, y\rangle = B(x, y)`, and
let $`f : E \to \operatorname{EReal}`. A point $`y : F` is a _subgradient_ of $`f` at $`x` when
$`f(x)` is finite and the affine function $`x' \mapsto f(x) + \langle x' - x, y\rangle` lies below
$`f` everywhere; the set of subgradients is the _subdifferential_ $`\partial f(x)`. It is empty
wherever $`f` is infinite.

The subdifferential is characterised by equality in the Fenchel–Young inequality:
$`y \in \partial f(x)` exactly when $`f(x) + f^\star(y) = \langle x, y\rangle`, where $`f^\star` is
the Legendre–Fenchel conjugate of {module}`TauCeti.Analysis.Convex.Conjugate.Basic`. Equivalently,
$`x` maximises $`x' \mapsto \langle x', y\rangle - f(x')`. Since the equality is symmetric in
$`(f, x)` and $`(f^\star, y)` up to the biconjugate, it gives the _conjugate-subgradient
reciprocity_: $`y \in \partial f(x)` implies $`x \in \partial f^\star(y)` (for the transposed
pairing), and the converse holds at every point where $`f^{\star\star}(x) = f(x)`, which is in
particular the case whenever $`\partial f(x)` is nonempty. Almost nothing here needs $`f` convex:
the subdifferential of an arbitrary extended-real function is defined by the same inequality, it is
a closed convex subset of $`F` for any topology in which the functionals $`B(x)` are continuous, and
it is monotone. Convexity of $`f` enters only to make the set of points at which a fixed $`y` is a
subgradient convex.

## Main definitions

* {forward}`TauCeti.subdifferential` applied to $`B`, $`f` and $`x` — the set of $`y : F` with
  $`f(x)` finite and $`f x + B (x' - x) y \le f x'` for every $`x'`.
* {forward}`TauCeti.subgradientImage` applied to $`B`, $`f` and $`s` — the subgradient image
  $`\bigcup x \in s, \partial f(x)` of a set $`s`.

## Main statements

* {forward}`TauCeti.add_legendreTransformToReal_eq_inner_iff_mem_subdifferential` is the
  Fenchel–Young equality in the real representative, and
  {forward}`IsMaxOn.legendreTransformToReal_eq` computes that representative at a maximizer of the
  tilted objective.

* {forward}`TauCeti.mem_subdifferential_iff_forall_sub_le` — a subgradient at $`x` is a $`y` for
  which $`x` maximises $`x' \mapsto B x' y - f x'`, and
  {forward}`TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq` — *the Fenchel–Young equality
  characterisation* $`y \in \partial f(x) \iff f(x) + f^\star(y) = B(x, y)`;
* {forward}`TauCeti.mem_subdifferential_coe_iff` — for a real-valued $`f` the finiteness condition
  is automatic and membership is the subgradient inequality, and
  {forward}`TauCeti.mem_subdifferential_iff_forall_toReal_add_le` is the same statement between real
  representatives for an $`f` that is never {lean}`(⊥ : EReal)`, whose forward direction is
  {forward}`TauCeti.toReal_add_le_toReal_of_mem_subdifferential`;
* {forward}`TauCeti.subdifferential_coe_const_mul` —
  $`\partial(c \cdot g)(x) = c \cdot \partial g(x)` for $`c > 0` and a real function $`g`, for every
  pairing;
* {forward}`TauCeti.mem_subdifferential_ite_iff` — for a real function extended by
  {lean}`(⊤ : EReal)` off $`\Omega`, a subgradient at a point of $`\Omega` is a $`y` satisfying the
  subgradient inequality on $`\Omega`;
* {forward}`TauCeti.mem_subdifferential_add_affine_iff` and
  {forward}`TauCeti.subgradientImage_add_affine` — adding the affine function $`z \mapsto B z q + c`
  translates subdifferentials and subgradient images by $`q`, and
  {forward}`TauCeti.convex_epigraph_add_affine_iff` — it preserves convexity of the real epigraph;
* {forward}`TauCeti.apply_le_apply_of_mem_subdifferential` — the subdifferential is monotone, and
  {forward}`TauCeti.isMonotoneSet_subdifferential` — its graph is a monotone set;
* {forward}`StrictConvexOn.eq_of_mem_subdifferential` — a strictly convex function has disjoint
  subdifferentials at distinct points;
* {forward}`TauCeti.convex_subdifferential` and {forward}`TauCeti.isClosed_subdifferential` — the
  subdifferential is convex, and closed for a topology making every $`B(x)` continuous;
* {forward}`TauCeti.convex_setOf_mem_subdifferential` — for a convex $`f`, the points at which a
  fixed $`y` is a subgradient form a convex set;
* {forward}`TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential` —
  *conjugate-subgradient reciprocity*: $`y \in \partial f(x)` implies $`x \in \partial f^\star(y)`;
* {forward}`TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential` —
  $`f^{\star\star}(x) = f(x)` wherever $`f` has a subgradient;
* {forward}`TauCeti.mem_subdifferential_fenchelConjugate_iff` — where $`f^{\star\star}(x) = f(x)`,
  the two subgradient relations are equivalent;
* {forward}`TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le` — a subgradient $`y` of $`f` at
  $`x` is a subgradient of $`g^\star` for every $`g \ge f^\star` agreeing with $`f^\star` at $`y`.

## References

* R. T. Rockafellar, _Convex Analysis_, Princeton Mathematical Series 28, 1970, §23, in
  particular Theorem 23.5 and Corollary 23.5.1.
* I. Ekeland and R. Témam, _Convex Analysis and Variational Problems_, Classics in Applied
  Mathematics 28, SIAM 1999, Chapter I, §5.
-/

public section

noncomputable section

namespace TauCeti

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The subdifferential of {lean}`f : E → EReal` at {lean}`x` with respect to the pairing {lean}`B`:
the set of $`y : F` such that {lean}`f x` is finite and $`f x + B (x' - x) y \le f x'` for every
$`x'`. It is empty wherever {lean}`f` takes an infinite value. -/
def subdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (x : E) : Set F :=
  {y | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + (B (x' - x) y : EReal) ≤ f x'}

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F} {r : ℝ}

/-- The defining condition for a subgradient. -/
@[simp]
theorem mem_subdifferential_iff :
    y ∈ subdifferential B f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x', f x + (B (x' - x) y : EReal) ≤ f x' :=
  Iff.rfl

/-- A function has a subgradient at {lean}`x` only if it does not take the value {lean}`(⊥ : EReal)`
there. -/
theorem ne_bot_of_mem_subdifferential (h : y ∈ subdifferential B f x) : f x ≠ ⊥ :=
  h.1

/-- A function has a subgradient at {lean}`x` only if it does not take the value {lean}`(⊤ : EReal)`
there. -/
theorem ne_top_of_mem_subdifferential (h : y ∈ subdifferential B f x) : f x ≠ ⊤ :=
  h.2.1

/-- The subgradient inequality. -/
theorem add_le_of_mem_subdifferential (h : y ∈ subdifferential B f x) (x' : E) :
    f x + (B (x' - x) y : EReal) ≤ f x' :=
  h.2.2 x'

/-- A function with a subgradient somewhere never takes the value {lean}`(⊥ : EReal)`: the affine
minorant through the subgradient is real everywhere. -/
theorem apply_ne_bot_of_mem_subdifferential (h : y ∈ subdifferential B f x) (x' : E) :
    f x' ≠ ⊥ := by
  intro hx'
  have h' := add_le_of_mem_subdifferential B h x'
  rw [hx', le_bot_iff, EReal.add_eq_bot_iff] at h'
  exact h'.elim (ne_bot_of_mem_subdifferential B h) (EReal.coe_ne_bot _)

/-- The subdifferential is empty where the function takes the value {lean}`(⊥ : EReal)`. -/
theorem subdifferential_eq_empty_of_eq_bot (h : f x = ⊥) : subdifferential B f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy => ne_bot_of_mem_subdifferential B hy h

/-- The subdifferential is empty where the function takes the value {lean}`(⊤ : EReal)`. -/
theorem subdifferential_eq_empty_of_eq_top (h : f x = ⊤) : subdifferential B f x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy => ne_top_of_mem_subdifferential B hy h

/-- For a real-valued function, a subgradient is a {lean}`y` satisfying the subgradient inequality.
-/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side, so this lemma
-- fails the `simpNF` linter.
theorem mem_subdifferential_coe_iff (f : E → ℝ) :
    y ∈ subdifferential B (fun x => (f x : EReal)) x ↔ ∀ x', f x + B (x' - x) y ≤ f x' := by
  simp only [mem_subdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- A subgradient of a real-valued function is a linear tilt for which the point is a
global minimizer. -/
theorem mem_subdifferential_coe_iff_isMinOn_sub (f : E → ℝ) :
    y ∈ subdifferential B (fun z => (f z : EReal)) x ↔
      IsMinOn (fun z => f z - B z y) Set.univ x := by
  rw [mem_subdifferential_coe_iff, isMinOn_iff]
  simp only [map_sub, LinearMap.sub_apply, Set.mem_univ, forall_const]
  constructor <;> intro h z <;> have := h z <;> linarith

open scoped Pointwise in
/-- For $`c > 0` the subgradients of $`c \cdot g` at {lean}`x`, for any pairing, are the
{lean}`c`-multiples of the subgradients of {lean}`g` at {lean}`x`. -/
theorem subdifferential_coe_const_mul {c : ℝ} (hc : 0 < c) (g : E → ℝ) (x : E) :
    subdifferential B (fun z => ((c * g z : ℝ) : EReal)) x =
      c • subdifferential B (fun z => (g z : EReal)) x := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_subdifferential_coe_iff,
    mem_subdifferential_coe_iff]
  refine forall_congr' fun z => ?_
  have h : c * (g x + B (z - x) (c⁻¹ • y)) = c * g x + B (z - x) y := by
    rw [map_smul, smul_eq_mul, mul_add, mul_inv_cancel_left₀ hc.ne']
  rw [← h, mul_le_mul_iff_right₀ hc]

/-- For a real function {lean}`u` extended by {lean}`(⊤ : EReal)` off {lean}`Ω`, a subgradient at a
point $`x \in \Omega` is a {lean}`y` satisfying the subgradient inequality
$`u x + B (x' - x) y \le u x'` at every $`x' \in \Omega`. -/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side.
theorem mem_subdifferential_ite_iff {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (hx : x ∈ Ω) :
    y ∈ subdifferential B (fun x => if x ∈ Ω then (u x : EReal) else ⊤) x ↔
      ∀ x' ∈ Ω, u x + B (x' - x) y ≤ u x' := by
  simp only [mem_subdifferential_iff, hx, ite_true, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h x' hx' => by
    simpa only [hx', ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff] using h x',
    fun h x' => ?_⟩
  by_cases hx' : x' ∈ Ω
  · simpa only [hx', ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff] using h x' hx'
  · simp [hx']

/-- If {lean}`f` never takes the value {lean}`(⊥ : EReal)` and is finite at {lean}`x`, then
{lean}`y` is a subgradient at {lean}`x` exactly when the subgradient inequality holds between real
representatives at every point of the effective domain. -/
theorem mem_subdifferential_iff_forall_toReal_add_le (hbot : ∀ x', f x' ≠ ⊥) (hx : f x ≠ ⊤) :
    y ∈ subdifferential B f x ↔
      ∀ x', f x' ≠ ⊤ → (f x).toReal + B (x' - x) y ≤ (f x').toReal := by
  have key : ∀ x', f x' ≠ ⊤ →
      (f x + B (x' - x) y ≤ f x' ↔ (f x).toReal + B (x' - x) y ≤ (f x').toReal) := fun x' hx' => by
    conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hx' (hbot x')]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mem_subdifferential_iff]
  refine ⟨fun h x' hx' => (key x' hx').1 (h.2.2 x'), fun h => ⟨hbot x, hx, fun x' => ?_⟩⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [hx']
    exact le_top
  exact (key x' hx').2 (h x' hx')

/-- The subgradient inequality between real representatives: if $`y \in \partial f(x)` and
{lean}`f x'` is finite, then {lean}`(f x).toReal + B (x' - x) y ≤ (f x').toReal`. -/
theorem toReal_add_le_toReal_of_mem_subdifferential (h : y ∈ subdifferential B f x) {x' : E}
    (hx' : f x' ≠ ⊤) : (f x).toReal + B (x' - x) y ≤ (f x').toReal :=
  (mem_subdifferential_iff_forall_toReal_add_le B (apply_ne_bot_of_mem_subdifferential B h)
    (ne_top_of_mem_subdifferential B h)).1 h x' hx'

/-- *Subgradients are monotone.* If $`y_1 \in \partial f(x_1)` and $`y_2 \in \partial f(x_2)`, then
{lean}`B (x₂ - x₁) y₁ ≤ B (x₂ - x₁) y₂`; for the inner product this is the monotonicity
$`\langle x_2 - x_1, y_2 - y_1\rangle \ge 0` of the subdifferential. -/
theorem apply_le_apply_of_mem_subdifferential {x₁ x₂ : E} {y₁ y₂ : F}
    (h₁ : y₁ ∈ subdifferential B f x₁) (h₂ : y₂ ∈ subdifferential B f x₂) :
    B (x₂ - x₁) y₁ ≤ B (x₂ - x₁) y₂ := by
  have hbot := apply_ne_bot_of_mem_subdifferential B h₁
  have e₁ := (mem_subdifferential_iff_forall_toReal_add_le B hbot
    (ne_top_of_mem_subdifferential B h₁)).1 h₁ x₂ (ne_top_of_mem_subdifferential B h₂)
  have e₂ := (mem_subdifferential_iff_forall_toReal_add_le B hbot
    (ne_top_of_mem_subdifferential B h₂)).1 h₂ x₁ (ne_top_of_mem_subdifferential B h₁)
  rw [← neg_sub x₂ x₁, map_neg, LinearMap.neg_apply] at e₂
  linarith

/-- The graph $`\{(x, y) \mid y \in \partial f(x)\}` of the subdifferential of any extended-real
function is a monotone set for the pairing {lean}`B`. -/
theorem isMonotoneSet_subdifferential {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    IsMonotoneSet B {p : E × F | p.2 ∈ subdifferential B f p.1} :=
  isMonotoneSet_iff.2 fun p hp q hq ↦ by
    rw [map_sub (B (p.1 - q.1)), sub_nonneg]
    exact apply_le_apply_of_mem_subdifferential B hq hp

/-- *Strict convexity separates subdifferentials.* If {lean}`f` is strictly convex on {lean}`s`, two
points of {lean}`s` at which {lean}`f` has a common subgradient coincide: the subdifferentials of
{lean}`f` at distinct points of {lean}`s` are disjoint. -/
theorem _root_.StrictConvexOn.eq_of_mem_subdifferential {s : Set E} {f : E → ℝ}
    (hf : StrictConvexOn ℝ s f) {x₁ x₂ : E} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (h₁ : y ∈ subdifferential B (fun x => (f x : EReal)) x₁)
    (h₂ : y ∈ subdifferential B (fun x => (f x : EReal)) x₂) : x₁ = x₂ := by
  -- A common subgradient `y` makes `x₁` and `x₂` minimisers of the strictly convex `f - B · y`.
  have hmin {x₀ : E} (h : y ∈ subdifferential B (fun x => (f x : EReal)) x₀) :
      IsMinOn (f - ⇑(B.flip y)) s x₀ := fun x _ => by
    have := (mem_subdifferential_coe_iff B f).1 h x
    simp only [map_sub, LinearMap.sub_apply] at this
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, LinearMap.flip_apply]
    linarith
  exact (hf.sub_concaveOn ((B.flip y).concaveOn hf.1)).eq_of_isMinOn (hmin h₁) (hmin h₂) hx₁ hx₂

/-! ### Subgradient images -/

/-- The _subgradient image_ $`\partial f(s) = \bigcup x \in s, \partial f(x)` of a set {lean}`s`
with respect to the pairing {lean}`B`: the set of all subgradients of {lean}`f` at points of
{lean}`s`. -/
def subgradientImage (f : E → EReal) (s : Set E) : Set F :=
  ⋃ x ∈ s, subdifferential B f x

/-- A point of the subgradient image is a subgradient at some point of the set. -/
@[simp]
theorem mem_subgradientImage_iff {s : Set E} :
    y ∈ subgradientImage B f s ↔ ∃ x ∈ s, y ∈ subdifferential B f x := by
  simp only [subgradientImage, Set.mem_iUnion, exists_prop]

/-- The subgradient image is monotone in the set. -/
@[gcongr]
theorem subgradientImage_mono {s t : Set E} (h : s ⊆ t) :
    subgradientImage B f s ⊆ subgradientImage B f t :=
  Set.biUnion_subset_biUnion_left h

/-- The subgradient image of the empty set is empty. -/
@[simp]
theorem subgradientImage_empty : subgradientImage B f ∅ = ∅ :=
  Set.biUnion_empty _

/-- The subgradient image of a singleton is the subdifferential at that point. -/
@[simp]
theorem subgradientImage_singleton (x : E) : subgradientImage B f {x} = subdifferential B f x :=
  Set.biUnion_singleton _ _

/-- The subgradient image of a union is the union of the subgradient images. -/
@[simp]
theorem subgradientImage_union (s t : Set E) :
    subgradientImage B f (s ∪ t) = subgradientImage B f s ∪ subgradientImage B f t :=
  Set.biUnion_union s t _

/-- The subgradient image of an indexed union is the union of the subgradient images. -/
@[simp]
theorem subgradientImage_iUnion {ι : Sort*} (s : ι → Set E) :
    subgradientImage B f (⋃ i, s i) = ⋃ i, subgradientImage B f (s i) :=
  Set.biUnion_iUnion s _

/-! ### Subgradients and the conjugate -/

/-- When {lean}`f x = r` is real, {lean}`y` is a subgradient at {lean}`x` exactly when {lean}`x`
maximises $`x' \mapsto B x' y - f x'`, whose value at {lean}`x` is {lean}`B x y - r`. -/
theorem mem_subdifferential_iff_forall_sub_le (hr : f x = r) :
    y ∈ subdifferential B f x ↔
      ∀ x', (B x' y : EReal) - f x' ≤ ((B x y - r : ℝ) : EReal) := by
  rw [mem_subdifferential_iff, hr]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' => ?_
  rw [EReal.coe_sub_le_comm, ← EReal.coe_add, ← EReal.coe_sub, map_sub, LinearMap.sub_apply]
  have h : r + (B x' y - B x y) = B x' y - (B x y - r) := by ring
  rw [h]

/-- At a subgradient, the conjugate is given by the Fenchel–Young equality
$`f^\star(y) = B(x, y) - f(x)`. -/
theorem fenchelConjugate_eq_of_mem_subdifferential (h : y ∈ subdifferential B f x) :
    fenchelConjugate B f y = (B x y : EReal) - f x := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨(f x).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h)
      (ne_bot_of_mem_subdifferential B h)).symm⟩
  refine le_antisymm (fenchelConjugate_le B fun x' => ?_) (sub_le_fenchelConjugate B f x y)
  rw [hr, ← EReal.coe_sub]
  exact (mem_subdifferential_iff_forall_sub_le B hr).1 h x'

/-- A minimizer of a linearly tilted real function computes its extended-real conjugate. -/
theorem _root_.IsMinOn.fenchelConjugate_coe_eq {h : E → ℝ} {A : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hx : IsMinOn (fun z ↦ h z - A z y) Set.univ x) :
    fenchelConjugate A (fun z ↦ (h z : EReal)) y = ((A x y - h x : ℝ) : EReal) := by
  rw [EReal.coe_sub]
  exact fenchelConjugate_eq_of_mem_subdifferential A
    ((mem_subdifferential_coe_iff_isMinOn_sub A h).2 hx)

/-- *The Fenchel–Young equality characterisation of subgradients*: $`y \in \partial f(x)` exactly
when $`f(x) + f^\star(y) = B(x, y)`. The equality forces both {lean}`f x` and $`f^\star(y)` to be
finite. -/
theorem mem_subdifferential_iff_add_fenchelConjugate_eq :
    y ∈ subdifferential B f x ↔ f x + fenchelConjugate B f y = (B x y : EReal) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
      ⟨(f x).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B h)
        (ne_bot_of_mem_subdifferential B h)).symm⟩
    rw [fenchelConjugate_eq_of_mem_subdifferential B h, hr, ← EReal.coe_sub, ← EReal.coe_add,
      add_sub_cancel]
  · intro h
    have hbot : f x ≠ ⊥ := fun hx => by
      rw [hx, EReal.bot_add] at h
      exact EReal.coe_ne_bot _ h.symm
    have htop : f x ≠ ⊤ := fun hx => by
      rw [hx] at h
      rcases eq_or_ne (fenchelConjugate B f y) ⊥ with hy | hy
      · rw [hy, EReal.add_bot] at h
        exact EReal.coe_ne_bot _ h.symm
      · rw [EReal.top_add_of_ne_bot hy] at h
        exact EReal.coe_ne_top _ h.symm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hF : fenchelConjugate B f y = ((B x y - r : ℝ) : EReal) := by
      rw [hr] at h
      rw [EReal.coe_sub, ← h, EReal.add_sub_cancel_left]
    exact (mem_subdifferential_iff_forall_sub_le B hr).2 fun x' =>
      hF ▸ sub_le_fenchelConjugate B f x' y

/-- On the subdifferential graph, $`f^\star(y)` is finite. -/
theorem fenchelConjugate_ne_top_of_mem_subdifferential (h : y ∈ subdifferential B f x) :
    fenchelConjugate B f y ≠ ⊤ := by
  rw [fenchelConjugate_eq_of_mem_subdifferential B h,
    ← EReal.coe_toReal (ne_top_of_mem_subdifferential B h) (ne_bot_of_mem_subdifferential B h),
    ← EReal.coe_sub]
  exact EReal.coe_ne_top _

/-- On the subdifferential graph, the Fenchel–Young equality holds between the real representatives
of {lean}`f x` and $`f^\star(y)`:
$`\operatorname{toReal}(f(x)) + \operatorname{toReal}(f^\star(y)) = B(x, y)`. -/
theorem toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    (f x).toReal + (fenchelConjugate B f y).toReal = B x y := by
  have hF := fenchelConjugate_eq_of_mem_subdifferential B h
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential B h) (ne_bot_of_mem_subdifferential B h),
    ← EReal.coe_sub] at hF
  rw [hF, EReal.toReal_coe]
  ring

/-! ### Convexity and closedness -/

/-- Where {lean}`f x = r` is real, the subdifferential is the intersection over $`x'` of the affine
constraints $`r + B (x' - x) y \le f x'`. -/
theorem subdifferential_eq_iInter (hr : f x = r) :
    subdifferential B f x = ⋂ x', {y | ((r + B (x' - x) y : ℝ) : EReal) ≤ f x'} := by
  ext y
  simp only [mem_subdifferential_iff, hr, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, Set.mem_iInter, Set.mem_ofPred_eq, EReal.coe_add]

/-- The subdifferential is a convex set: it is an intersection of half-spaces, or empty. -/
theorem convex_subdifferential (f : E → EReal) (x : E) : Convex ℝ (subdifferential B f x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [subdifferential_eq_empty_of_eq_bot B hbot]
    exact convex_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [subdifferential_eq_empty_of_eq_top B htop]
    exact convex_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [subdifferential_eq_iInter B hr]
  refine convex_iInter fun x' => ?_
  generalize f x' = z
  induction z with
  | bot =>
    simp only [le_bot_iff, EReal.coe_ne_bot, Set.ofPred_false]
    exact convex_empty
  | coe s =>
    simp only [EReal.coe_le_coe_iff, ← le_sub_iff_add_le']
    exact convex_halfSpace_le (B (x' - x)).isLinear (s - r)
  | top =>
    simp only [le_top, Set.ofPred_true]
    exact convex_univ

/-- For a convex {lean}`f`, the set of points at which {lean}`y` is a subgradient is convex: it is
the set of minimisers of the convex function $`x \mapsto f x - B x y`. -/
theorem convex_setOf_mem_subdifferential (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (y : F) :
    Convex ℝ {x | y ∈ subdifferential B f x} := by
  intro x₁ h₁ x₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  have hbot := apply_ne_bot_of_mem_subdifferential B h₁
  have ht₁ := ne_top_of_mem_subdifferential B h₁
  have ht₂ := ne_top_of_mem_subdifferential B h₂
  -- By convexity, `f` lies below the chord at the convex combination.
  have hz : f (a • x₁ + b • x₂) ≤ ((a * (f x₁).toReal + b * (f x₂).toReal : ℝ) : EReal) := by
    simpa using hf (x := (x₁, (f x₁).toReal)) (y := (x₂, (f x₂).toReal))
      (by simp [EReal.coe_toReal ht₁ (hbot x₁)]) (by simp [EReal.coe_toReal ht₂ (hbot x₂)])
      ha hb hab
  have hzt : f (a • x₁ + b • x₂) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hz
  have hzr := EReal.toReal_le_toReal hz (hbot _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hzr
  -- The subgradient inequality at the combination is the combination of those at `x₁`, `x₂`.
  refine (mem_subdifferential_iff_forall_toReal_add_le B hbot hzt).2 fun x' hx' => ?_
  have e₁ := (mem_subdifferential_iff_forall_toReal_add_le B hbot ht₁).1 h₁ x' hx'
  have e₂ := (mem_subdifferential_iff_forall_toReal_add_le B hbot ht₂).1 h₂ x' hx'
  have hlin : B (x' - (a • x₁ + b • x₂)) y = a * B (x' - x₁) y + b * B (x' - x₂) y := by
    have : x' - (a • x₁ + b • x₂) = a • (x' - x₁) + b • (x' - x₂) := by
      conv_lhs => rw [← one_smul ℝ x', ← hab, add_smul]
      simp only [smul_sub]
      abel
    simp [this]
  have hsplit : (f x').toReal = a * (f x').toReal + b * (f x').toReal := by
    rw [← add_mul, hab, one_mul]
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left e₁ ha, mul_le_mul_of_nonneg_left e₂ hb]

/-- The subdifferential is closed for every topology on {lean}`F` in which each functional
{lean}`B x` is continuous: it is an intersection of closed half-spaces, or empty. -/
theorem isClosed_subdifferential [TopologicalSpace F] (hB : ∀ x, Continuous (B x))
    (f : E → EReal) (x : E) : IsClosed (subdifferential B f x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [subdifferential_eq_empty_of_eq_bot B hbot]
    exact isClosed_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [subdifferential_eq_empty_of_eq_top B htop]
    exact isClosed_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [subdifferential_eq_iInter B hr]
  exact isClosed_iInter fun x' =>
    isClosed_le (continuous_coe_real_ereal.comp (continuous_const.add (hB _))) continuous_const

end

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F}

/-! ### Adding an affine function -/

/-- Adding the affine function $`z \mapsto B z q + c` to {lean}`f` translates its subdifferential by
{lean}`q`. -/
-- Not `@[simp]`: `mem_subdifferential_iff` already rewrites the left-hand side.
theorem mem_subdifferential_add_affine_iff (q : F) (c : ℝ) :
    y ∈ subdifferential B (fun z => f z + ((B z q + c : ℝ) : EReal)) x ↔
      y - q ∈ subdifferential B f x := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · simp [hbot]
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · simp [htop]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [mem_subdifferential_iff, hr, ← EReal.coe_add, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' => ?_
  generalize f x' = z
  induction z with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    simp only [map_sub, LinearMap.sub_apply]
    constructor <;> intro h <;> linarith

/-- Adding the affine function $`z \mapsto B z q + c` to {lean}`f` translates its subgradient images
by {lean}`q`; the right-hand side is written as a preimage under $`y \mapsto y - q`. -/
theorem subgradientImage_add_affine (q : F) (c : ℝ) (s : Set E) :
    subgradientImage B (fun z => f z + ((B z q + c : ℝ) : EReal)) s =
      (· - q) ⁻¹' subgradientImage B f s := by
  ext y
  simp only [mem_subgradientImage_iff, Set.mem_preimage, mem_subdifferential_add_affine_iff]

/-- Adding the affine function $`z \mapsto B z q + c` to {lean}`f` preserves convexity of the real
epigraph, in both directions. -/
theorem convex_epigraph_add_affine_iff (q : F) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + ((B p.1 q + c : ℝ) : EReal) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  -- The forward implication, for every function and affine function.
  have key (g : E → EReal) (q : F) (c : ℝ) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) :
      Convex ℝ {p : E × ℝ | g p.1 + ((B p.1 q + c : ℝ) : EReal) ≤ p.2} := by
    let L : E × ℝ →ₗ[ℝ] E × ℝ :=
      (LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ - B.flip q ∘ₗ LinearMap.fst ℝ E ℝ)
    convert (hg.translate_preimage_right ((0 : E), -c)).linear_preimage L using 1
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, Prod.fst_add, zero_add, Prod.snd_add,
      LinearMap.prod_apply, LinearMap.coe_fst, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, L]
    rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    congr! 2
    ring
  refine ⟨fun h => ?_, key f q c⟩
  convert key (fun z => f z + ((B z q + c : ℝ) : EReal)) (-q) (-c) h using 4 with p
  induction f p.1 with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_add, map_neg, EReal.coe_eq_coe_iff]
    ring

/-! ### Conjugate-subgradient reciprocity -/

/-- *Conjugate-subgradient reciprocity.* If {lean}`y` is a subgradient of {lean}`f` at {lean}`x`,
then {lean}`x` is a subgradient of the conjugate $`f^\star` at {lean}`y`, for the transposed
pairing. -/
theorem mem_subdifferential_fenchelConjugate_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    x ∈ subdifferential B.flip (fenchelConjugate B f) y := by
  have htop := ne_top_of_mem_subdifferential B h
  have hy : fenchelConjugate B f y ≠ ⊥ := fenchelConjugate_ne_bot B htop y
  have hy' := fenchelConjugate_ne_top_of_mem_subdifferential B h
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, LinearMap.flip_apply]
  -- Fenchel–Young for `f⋆` gives `≥`; the biconjugate inequality `f⋆⋆ ≤ f` gives `≤`.
  refine le_antisymm ?_ (le_add_fenchelConjugate B.flip hy
    (fenchelConjugate_ne_bot B.flip hy' x))
  calc fenchelConjugate B f y + fenchelConjugate B.flip (fenchelConjugate B f) x
      ≤ fenchelConjugate B f y + f x :=
        add_le_add le_rfl (fenchelConjugate_flip_fenchelConjugate_le B f x)
    _ = (B x y : EReal) := by
        rw [add_comm, ← mem_subdifferential_iff_add_fenchelConjugate_eq]
        exact h

/-- Wherever {lean}`f` has a subgradient, {lean}`f` agrees with its biconjugate. -/
theorem fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential
    (h : y ∈ subdifferential B f x) :
    fenchelConjugate B.flip (fenchelConjugate B f) x = f x := by
  have hx := mem_subdifferential_fenchelConjugate_of_mem_subdifferential B h
  have h₁ := (mem_subdifferential_iff_add_fenchelConjugate_eq B).1 h
  have h₂ := (mem_subdifferential_iff_add_fenchelConjugate_eq B.flip).1 hx
  rw [LinearMap.flip_apply, ← h₁, add_comm (f x)] at h₂
  obtain ⟨t, ht⟩ : ∃ t : ℝ, fenchelConjugate B f y = t :=
    ⟨(fenchelConjugate B f y).toReal, (EReal.coe_toReal (ne_top_of_mem_subdifferential B.flip hx)
      (ne_bot_of_mem_subdifferential B.flip hx)).symm⟩
  rw [ht] at h₂
  calc fenchelConjugate B.flip (fenchelConjugate B f) x
      = (t : EReal) + fenchelConjugate B.flip (fenchelConjugate B f) x - t :=
        EReal.add_sub_cancel_left.symm
    _ = (t : EReal) + f x - t := by rw [h₂]
    _ = f x := EReal.add_sub_cancel_left

/-- *Conjugate-subgradient reciprocity*, both ways: at a point where {lean}`f` agrees with its
biconjugate, {lean}`x` is a subgradient of $`f^\star` at {lean}`y` exactly when {lean}`y` is a
subgradient of {lean}`f` at {lean}`x`. -/
theorem mem_subdifferential_fenchelConjugate_iff
    (hx : fenchelConjugate B.flip (fenchelConjugate B f) x = f x) :
    x ∈ subdifferential B.flip (fenchelConjugate B f) y ↔ y ∈ subdifferential B f x := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq,
    mem_subdifferential_iff_add_fenchelConjugate_eq, hx, LinearMap.flip_apply, add_comm]

end

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {x : E} {y : F}

/-- *Subgradients survive raising the conjugate away from them.* Let $`g \ge f^\star` agree with
$`f^\star` at {lean}`y`. If $`y \in \partial f(x)`, then {lean}`y` is also a subgradient at
{lean}`x` of the conjugate $`g^\star` (for the transposed pairing), which lies below {lean}`f` and
agrees with {lean}`f` at {lean}`x`. Taking $`g = f^\star` on a set $`K \ni y` and $`g = \top` off it
gives a function below {lean}`f` that keeps the slope {lean}`y`; on a Hilbert space with $`K` closed
and convex, all its slopes lie in $`K`
({name (scope := "TauCeti.Analysis.Convex.FenchelMoreau")}`TauCeti.subdifferential_fenchelConjugate_subset_of_eq_top`).
-/
theorem mem_subdifferential_fenchelConjugate_flip_of_le {g : F → EReal}
    (hg : fenchelConjugate B f ≤ g) (hgy : g y ≤ fenchelConjugate B f y)
    (h : y ∈ subdifferential B f x) :
    y ∈ subdifferential B (fenchelConjugate B.flip g) x := by
  -- Reciprocity needs `F` to be a group; every real module is one.
  let : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℝ
  -- Reciprocity gives `x ∈ ∂f⋆(y)`; raising `f⋆` to `g` away from `y` keeps this subgradient.
  have h' := mem_subdifferential_fenchelConjugate_of_mem_subdifferential B h
  have hx : x ∈ subdifferential B.flip g y := by
    rw [mem_subdifferential_iff, le_antisymm hgy (hg y)]
    exact ⟨h'.1, h'.2.1, fun y' => (h'.2.2 y').trans (hg y')⟩
  simpa using mem_subdifferential_fenchelConjugate_of_mem_subdifferential B.flip hx

end

section InnerProduct

open Set
open scoped InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ}

/-- At any point of finite conjugate value, equality in real Fenchel–Young is equivalent to
membership in the convex subdifferential of the original function. -/
theorem add_legendreTransformToReal_eq_inner_iff_mem_subdifferential {p q : E}
    (hq : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤) :
    H p + legendreTransformToReal H q = ⟪p, q⟫_ℝ ↔
      q ∈ subdifferential (innerₗ E) (fun x ↦ (H x : EReal)) p := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq, ← coe_legendreTransformToReal hq,
    ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff]

/-- A maximizer of the tilted objective computes the real Legendre transform. -/
theorem _root_.IsMaxOn.legendreTransformToReal_eq {p q : E}
    (hp : IsMaxOn (fun x ↦ ⟪x, q⟫_ℝ - H x) univ p) :
    legendreTransformToReal H q = ⟪p, q⟫_ℝ - H p := by
  have hp' : IsMinOn (fun x ↦ H x - innerₗ E x q) univ p := by
    simpa only [innerₗ_apply_apply, neg_sub] using hp.neg
  rw [legendreTransformToReal_apply, hp'.fenchelConjugate_coe_eq, innerₗ_apply_apply,
    EReal.toReal_coe]

end InnerProduct

section SubdifferentialNhds

open Filter
open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommMonoid F]
  [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {x : E}

variable (B) in
/-- The filter of pairs $`(x', y')`, with $`y'` a subgradient of {lean}`f : E → EReal` at $`x'` for
the pairing {lean}`B`, as $`x'` tends to {lean}`x`: the restriction of
{lean}`comap Prod.fst (𝓝 x) = 𝓝 x ×ˢ ⊤` to the graph of the subdifferential. Asymptotic statements
about the subdifferential near {lean}`x`, such as its first-order expansion
$`p_2 - y - A(p_1 - x) = o(p_1 - x)` along {lean}`subdifferentialNhds B f x`, are
{name}`Asymptotics.IsLittleO` statements along this filter. -/
def subdifferentialNhds (f : E → EReal) (x : E) : Filter (E × F) :=
  comap Prod.fst (𝓝 x) ⊓ 𝓟 {p | p.2 ∈ subdifferential B f p.1}

theorem subdifferentialNhds_def :
    subdifferentialNhds B f x = comap Prod.fst (𝓝 x) ⊓ 𝓟 {p | p.2 ∈ subdifferential B f p.1} :=
  (rfl)

theorem eventually_subdifferentialNhds {P : E × F → Prop} :
    (∀ᶠ p in subdifferentialNhds B f x, P p) ↔
      ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', P (x', y') := by
  simp only [subdifferentialNhds, eventually_inf_principal, eventually_comap,
    Set.mem_ofPred_eq]
  refine eventually_congr (Eventually.of_forall fun x' => ⟨fun h y' hy' => h _ rfl hy',
    fun h p hp hp' => ?_⟩)
  subst hp
  exact h _ hp'

theorem mem_subdifferentialNhds_iff {s : Set (E × F)} :
    s ∈ subdifferentialNhds B f x ↔ ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', (x', y') ∈ s :=
  eventually_subdifferentialNhds

theorem eventually_mem_subdifferentialNhds :
    ∀ᶠ p in subdifferentialNhds B f x, p.2 ∈ subdifferential B f p.1 :=
  mem_inf_of_right (mem_principal_self _)

/-- A map {lean}`h` tends to {lean}`subdifferentialNhds B f x` along {lean}`l` exactly when its
first coordinate tends to {lean}`x` and its second coordinate is eventually a subgradient of
{lean}`f` at the first. -/
theorem tendsto_subdifferentialNhds_iff {α : Type*} {l : Filter α} {h : α → E × F} :
    Tendsto h l (subdifferentialNhds B f x) ↔
      Tendsto (fun a => (h a).1) l (𝓝 x) ∧ ∀ᶠ a in l, (h a).2 ∈ subdifferential B f (h a).1 := by
  rw [subdifferentialNhds_def, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  rfl

theorem tendsto_fst_subdifferentialNhds : Tendsto Prod.fst (subdifferentialNhds B f x) (𝓝 x) :=
  (tendsto_subdifferentialNhds_iff.1 tendsto_id).1

/-- If {lean}`u` tends to {lean}`x` along {lean}`l` and $`g(a)` is eventually a subgradient of
{lean}`f` at $`u(a)`, then $`a \mapsto (u a, g a)` tends to {lean}`subdifferentialNhds B f x`. -/
theorem tendsto_subdifferentialNhds {α : Type*} {l : Filter α} {u : α → E} {g : α → F}
    (hu : Tendsto u l (𝓝 x)) (hg : ∀ᶠ a in l, g a ∈ subdifferential B f (u a)) :
    Tendsto (fun a => (u a, g a)) l (subdifferentialNhds B f x) :=
  tendsto_subdifferentialNhds_iff.2 ⟨hu, hg⟩

end SubdifferentialNhds

section SubdifferentialNhdsNormed

open Filter
open scoped Topology

variable {E F G : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
  [SeminormedAddCommGroup G] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f : E → EReal} {x : E}

/-- A function {lean}`g` of the pairs $`(x', y')` is $`o(\|x' - x\|)` along
{lean}`subdifferentialNhds B f x` exactly when, for every $`\varepsilon > 0`, every subgradient
$`y'` of {lean}`f` at every point $`x'` close enough to {lean}`x` satisfies
$`\|g(x', y')\| \le \varepsilon \|x' - x\|`. -/
theorem isLittleO_subdifferentialNhds_iff {g : E × F → G} :
    g =o[subdifferentialNhds B f x] (fun p => p.1 - x) ↔
      ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ subdifferential B f x', ‖g (x', y')‖ ≤ ε * ‖x' - x‖ := by
  simp only [Asymptotics.isLittleO_iff, eventually_subdifferentialNhds]

end SubdifferentialNhdsNormed

end TauCeti

end

end
