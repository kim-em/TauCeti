/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Local and Ruelle stability

Let $`W` be a set of points and $`\varphi` a function on points. A function $`h` on the finite
subsets of $`\alpha`, such as the unnormalised density of a finite point process in the window $`W`,
is _locally stable_ on $`W` with bound $`\varphi` if adding a point $`\xi \in W` to a configuration
$`x \subseteq W` multiplies $`h` by at most $`\varphi \xi`:
$`h(x \cup \{\xi\}) \le \varphi(\xi) \cdot h(x)`. It is _Ruelle stable_ on $`W` with bound
$`\varphi` if $`h(x) \le a \cdot \prod_{\xi \in x} \varphi(\xi)` for a constant $`a` and all
$`x \subseteq W` (Møller and Waagepetersen, Definition 6.2 and (6.10)). With $`\varphi` integrable
these bounds make $`h` integrable against the Poisson law of the window, which is how the densities
of the Strauss, multiscale and area-interaction processes are shown to be normalisable.

The values lie in a commutative monoid whose multiplication is monotone, such as $`\mathbb{R}\ge0`,
$`\mathbb{R}\ge0\infty` or any linearly ordered commutative monoid with zero; heredity also needs
$`0` to be the least element, and the statements involving the Papangelou intensity need a linearly
ordered group with zero, such as $`\mathbb{R}\ge0`.

## Main results

* {forward}`TauCeti.Probability.IsLocallyStable`, {forward}`TauCeti.Probability.IsRuelleStable`:
  local and Ruelle stability on a window.
* {forward}`TauCeti.Probability.IsLocallyStable.le_mul_prod`: a locally stable $`h` satisfies
  $`h(x) \le h(\emptyset) \cdot \prod_{\xi \in x} \varphi(\xi)` on $`W`, so it is Ruelle stable with
  constant $`h \emptyset` ({forward}`TauCeti.Probability.IsLocallyStable.isRuelleStable`).
* {forward}`TauCeti.Probability.IsLocallyStable.ne_zero`: a locally stable function is hereditary on
  $`W`.
* {forward}`TauCeti.Probability.IsLocallyStable.papangelou_le`: its Papangelou intensity satisfies
  $`\operatorname{papangelou}(h, x, \xi) \le \varphi(\xi)` for $`x \subseteq W` and
  $`\xi \in W \setminus x`.
* {forward}`TauCeti.Probability.IsHereditary.isLocallyStable_iff`: for a hereditary function, local
  stability is exactly the bound $`\operatorname{papangelou}(h, x, \xi) \le \varphi(\xi)` for
  $`x \subseteq W` and $`\xi \in W \setminus x`.
* {forward}`TauCeti.Probability.isLocallyStable_prod`,
  {forward}`TauCeti.Probability.isLocallyStable_pow_card`: the Poisson densities
  $`\prod_{\xi \in x} \varphi \xi` and $`\beta^n(x)` are locally stable, with equality.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.1.
* M. N. M. van Lieshout, _Theory of Spatial Statistics_, Chapman & Hall/CRC, 2019,
  Proposition 4.2.

A counterpart of these consequences of local stability, a lemma of that project, is
proved for real-valued functions in the module MSSS.GibbsPointProcesses.Finite.Reference of
https://github.com/bjbraams/lean-MSSS.
-/

public section

namespace TauCeti.Probability

variable {α M : Type*}

section Defs

/-- A function {lean}`h` on finite sets is _locally stable_ on {lean}`W` with bound {lean}`φ` if
adding a point $`\xi \in W` to a configuration $`x \subseteq W` not containing it multiplies
{lean}`h` by at most $`\varphi \xi`: $`h(x \cup \{\xi\}) \le \varphi(\xi) \cdot h(x)`. -/
def IsLocallyStable [DecidableEq α] [Mul M] [LE M] (W : Set α) (φ : α → M)
    (h : Finset α → M) : Prop :=
  ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → h (insert ξ x) ≤ φ ξ * h x

/-- A function {lean}`h` on finite sets is _Ruelle stable_ on {lean}`W` with bound {lean}`φ` if
$`h(x) \le a \cdot \prod_{\xi \in x} \varphi(\xi)` for some constant $`a` and every configuration
$`x \subseteq W`. -/
def IsRuelleStable [CommMonoid M] [LE M] (W : Set α) (φ : α → M) (h : Finset α → M) : Prop :=
  ∃ a : M, ∀ x : Finset α, (x : Set α) ⊆ W → h x ≤ a * ∏ ξ ∈ x, φ ξ

theorem isLocallyStable_def [DecidableEq α] [Mul M] [LE M] {W : Set α} {φ : α → M}
    {h : Finset α → M} :
    IsLocallyStable W φ h ↔
      ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → h (insert ξ x) ≤ φ ξ * h x :=
  Iff.rfl

theorem isRuelleStable_def [CommMonoid M] [LE M] {W : Set α} {φ : α → M} {h : Finset α → M} :
    IsRuelleStable W φ h ↔ ∃ a : M, ∀ x : Finset α, (x : Set α) ⊆ W → h x ≤ a * ∏ ξ ∈ x, φ ξ :=
  Iff.rfl

/-- Ruelle stability passes to a smaller window. -/
theorem IsRuelleStable.subset [CommMonoid M] [LE M] {W W' : Set α} {φ : α → M}
    {h : Finset α → M} (hR : IsRuelleStable W φ h) (hW : W' ⊆ W) : IsRuelleStable W' φ h := by
  obtain ⟨a, ha⟩ := hR
  exact ⟨a, fun x hx ↦ ha x (hx.trans hW)⟩

/-- Local stability passes to a smaller window. -/
theorem IsLocallyStable.subset [DecidableEq α] [Mul M] [LE M] {W W' : Set α} {φ : α → M}
    {h : Finset α → M} (hls : IsLocallyStable W φ h) (hW : W' ⊆ W) : IsLocallyStable W' φ h :=
  fun x hx ξ hξ hξx ↦ hls x (hx.trans hW) ξ (hW hξ) hξx

end Defs

section Preorder

variable [CommMonoid M] [Preorder M] [DecidableEq α]

/-- The product $`\prod_{\xi \in x} \varphi \xi`, the shape of the density of a Poisson process, is
locally stable with bound {lean}`φ`, with equality. -/
theorem isLocallyStable_prod (W : Set α) (φ : α → M) :
    IsLocallyStable W φ (fun x ↦ ∏ ξ ∈ x, φ ξ) := fun _ _ _ _ hξx ↦
  (Finset.prod_insert hξx).le

/-- The function $`\beta^n(x)` is locally stable with the constant bound {lean}`β`, with equality.
-/
theorem isLocallyStable_pow_card (W : Set α) (β : M) :
    IsLocallyStable W (fun _ ↦ β) (fun x : Finset α ↦ β ^ x.card) := by
  simpa only [Finset.prod_const] using isLocallyStable_prod W fun _ ↦ β

end Preorder

section OrderedMonoid

variable [CommMonoid M] [Preorder M] [MulLeftMono M] {W : Set α} {φ ψ : α → M}
  {h k : Finset α → M}

section RuelleStable

/-- Ruelle stability passes to a bound that is larger on {lean}`W`. -/
theorem IsRuelleStable.mono (hR : IsRuelleStable W φ h) (hφ : ∀ ξ ∈ W, φ ξ ≤ ψ ξ) :
    IsRuelleStable W ψ h := by
  obtain ⟨a, ha⟩ := hR
  refine ⟨a, fun x hx ↦ (ha x hx).trans ?_⟩
  gcongr with ξ hξ
  exact hφ ξ (hx hξ)

/-- A product of Ruelle stable functions is Ruelle stable, with the product bound. -/
theorem IsRuelleStable.mul (hh : IsRuelleStable W φ h) (hk : IsRuelleStable W ψ k) :
    IsRuelleStable W (φ * ψ) (h * k) := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨b, hb⟩ := hk
  refine ⟨a * b, fun x hx ↦ ?_⟩
  rw [Pi.mul_apply, Finset.prod_congr rfl fun ξ _ ↦ Pi.mul_apply φ ψ ξ, Finset.prod_mul_distrib,
    mul_mul_mul_comm]
  exact mul_le_mul' (ha x hx) (hb x hx)

end RuelleStable

variable [DecidableEq α]

section LocallyStable

/-- Local stability passes to a bound that is larger on {lean}`W`. -/
theorem IsLocallyStable.mono (hls : IsLocallyStable W φ h) (hφ : ∀ ξ ∈ W, φ ξ ≤ ψ ξ) :
    IsLocallyStable W ψ h :=
  fun x hx ξ hξ hξx ↦ (hls x hx ξ hξ hξx).trans (by gcongr; exact hφ ξ hξ)

/-- A product of locally stable functions is locally stable, with the product bound. -/
theorem IsLocallyStable.mul (hh : IsLocallyStable W φ h) (hk : IsLocallyStable W ψ k) :
    IsLocallyStable W (φ * ψ) (h * k) := fun x hx ξ hξ hξx ↦ by
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (hh x hx ξ hξ hξx) (hk x hx ξ hξ hξx)

/-- A constant multiple of a locally stable function is locally stable, with the same bound. -/
theorem IsLocallyStable.const_mul (hls : IsLocallyStable W φ h) (c : M) :
    IsLocallyStable W φ (fun x ↦ c * h x) := fun x hx ξ hξ hξx ↦
  calc c * h (insert ξ x) ≤ c * (φ ξ * h x) := by gcongr; exact hls x hx ξ hξ hξx
    _ = φ ξ * (c * h x) := mul_left_comm _ _ _

/-- A locally stable function is bounded by its value at a subconfiguration {lean}`y` times the
bound at the remaining points: $`h(x) \le h(y) \cdot \prod_{\xi \in x \setminus y} \varphi(\xi)` for
$`y \subseteq x \subseteq W`. -/
theorem IsLocallyStable.le_mul_prod_sdiff (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) : h x ≤ h y * ∏ ξ ∈ x \ y, φ ξ := by
  -- Add the points of `d = x \ y` to `y` one at a time.
  suffices key : ∀ d : Finset α, Disjoint d y → ((d ∪ y : Finset α) : Set α) ⊆ W →
      h (d ∪ y) ≤ h y * ∏ ξ ∈ d, φ ξ by
    simpa only [Finset.sdiff_union_of_subset hyx] using
      key (x \ y) Finset.sdiff_disjoint (by rwa [Finset.sdiff_union_of_subset hyx])
  intro d
  induction d using Finset.induction_on with
  | empty => simp
  | insert a d had ih =>
    intro hdy hW
    rw [Finset.insert_union] at hW ⊢
    rw [Finset.prod_insert had, mul_left_comm]
    have hW' : ((d ∪ y : Finset α) : Set α) ⊆ W :=
      (Finset.coe_subset.2 (Finset.subset_insert a _)).trans hW
    have hay : a ∉ d ∪ y := by
      simp only [Finset.mem_union, not_or]
      exact ⟨had, Finset.disjoint_left.1 hdy (Finset.mem_insert_self a d)⟩
    refine (hls _ hW' a (hW (by simp)) hay).trans ?_
    gcongr
    exact ih (Finset.disjoint_of_subset_left (Finset.subset_insert a d) hdy) hW'

/-- A locally stable function is bounded by its value at {lean}`(∅ : Finset α)` times the bound at
the points: $`h(x) \le h(\emptyset) \cdot \prod_{\xi \in x} \varphi(\xi)` for $`x \subseteq W`. -/
theorem IsLocallyStable.le_mul_prod (hls : IsLocallyStable W φ h) {x : Finset α}
    (hxW : (x : Set α) ⊆ W) : h x ≤ h ∅ * ∏ ξ ∈ x, φ ξ := by
  simpa using hls.le_mul_prod_sdiff hxW (Finset.empty_subset x)

/-- A locally stable function is Ruelle stable with the same bound and the constant $`h \emptyset`.
-/
theorem IsLocallyStable.isRuelleStable (hls : IsLocallyStable W φ h) : IsRuelleStable W φ h :=
  ⟨h ∅, fun _ hx ↦ hls.le_mul_prod hx⟩

end LocallyStable

end OrderedMonoid

section MonoidWithZero

variable [CommMonoidWithZero M] [PartialOrder M] [MulLeftMono M] [IsBotZeroClass M]
  [DecidableEq α] {W : Set α} {φ : α → M} {h : Finset α → M}

/-- A locally stable function is hereditary on {lean}`W`: if {lean}`h x ≠ 0` for $`x \subseteq W`,
then {lean}`h y ≠ 0` for every $`y \subseteq x`. -/
theorem IsLocallyStable.ne_zero (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) (hx : h x ≠ 0) : h y ≠ 0 := fun hy ↦
  hx <| nonpos_iff_eq_zero.1 <| by simpa [hy] using hls.le_mul_prod_sdiff hxW hyx

/-- A locally stable function vanishes on every configuration in {lean}`W` containing one where it
vanishes. -/
theorem IsLocallyStable.eq_zero_of_subset (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) (hy : h y = 0) : h x = 0 :=
  not_not.mp fun hx ↦ hls.ne_zero hxW hyx hx hy

/-- A locally stable function that vanishes off the configurations in {lean}`W` is hereditary. -/
theorem IsLocallyStable.isHereditary (hls : IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set α) ⊆ W) : IsHereditary h :=
  isHereditary_def.2 fun x _ hyx hx ↦ hls.ne_zero (hW x hx) hyx hx

end MonoidWithZero

section GroupWithZero

variable [LinearOrderedCommGroupWithZero M] [DecidableEq α] {W : Set α} {φ : α → M}
  {h : Finset α → M}

/-- The Papangelou intensity of a locally stable function at a point {lean}`ξ ∈ W \ x`, for
$`x \subseteq W`, is at most the bound {lean}`φ ξ`. -/
theorem IsLocallyStable.papangelou_le (hls : IsLocallyStable W φ h) {x : Finset α}
    (hxW : (x : Set α) ⊆ W) {ξ : α} (hξ : ξ ∈ W) (hξx : ξ ∉ x) : papangelou h x ξ ≤ φ ξ := by
  by_cases hx : h x = 0
  · rw [papangelou_of_eq_zero hx]
    exact zero_le
  · rw [papangelou_def, div_le_iff₀ (pos_iff_ne_zero.2 hx)]
    exact hls x hxW ξ hξ hξx

/-- A hereditary function is locally stable on {lean}`W` with bound {lean}`φ` exactly when its
Papangelou intensity satisfies $`\operatorname{papangelou}(h, x, \xi) \le \varphi(\xi)` for every
$`x \subseteq W` and $`\xi \in W \setminus x`. -/
theorem IsHereditary.isLocallyStable_iff (hh : IsHereditary h) :
    IsLocallyStable W φ h ↔
      ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → papangelou h x ξ ≤ φ ξ := by
  refine ⟨fun hls x hx ξ hξ hξx ↦ hls.papangelou_le hx hξ hξx, fun hp x hx ξ hξ hξx ↦ ?_⟩
  rw [← hh.papangelou_mul]
  gcongr
  exact hp x hx ξ hξ hξx

end GroupWithZero

end TauCeti.Probability
