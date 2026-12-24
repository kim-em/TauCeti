/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit of a rotation of the circle

For a point $`a` of the circle $`\operatorname{AddCircle}(p)` of period $`p > 0`, the rotation
$`(a + \cdot)` moves a point $`x` along the forward orbit $`n \mapsto x + n \cdot a`,
$`n : \mathbb{N}`. This file records the elementary dichotomy for these orbits:

* if $`a` has infinite additive order, every forward orbit is dense, and the rotation is minimal:
  a nonempty closed set mapped into itself by $`(a + \cdot)` is the whole circle;
* if $`a` has finite additive order, the orbit of $`0` is finite. When $`a` is the class of a
  rational multiple $`q \cdot p` of the period, the orbit of $`0` is exactly the
  $`\operatorname{den}(q)`-torsion of the circle, so it has $`\operatorname{den}(q)` points; these
  purely algebraic counting statements,
  {name (scope := "TauCeti.Algebra.AddCircle")}`AddCircle.range_nsmul_coe_rat` and
  {name (scope := "TauCeti.Algebra.AddCircle")}`AddCircle.ncard_range_nsmul_coe_rat`, hold for a
  positive period in any linearly ordered field and live in
  {module -checked}`TauCeti.Algebra.AddCircle`, beside the torsion API they use.

In the language of rhythm, a pulse of period $`q \cdot p` played against a cycle of length $`p`
resolves after $`\operatorname{den}(q)` beats, while a pulse of irrational ratio to the cycle comes
arbitrarily close to every point of the cycle.

The dense case reduces to Mathlib's {name}`AddCircle.denseRange_zsmul_iff` through
{name}`denseRange_zsmul_iff_nsmul`, which says that in a compact group the forward multiples of a
point are dense exactly when all of its integer multiples are.

## Main statements

* {forward}`AddCircle.denseRange_nsmul_iff`: the $`\mathbb{N}`-orbit of $`a` is dense iff
  $`\operatorname{addOrderOf}(a) = 0`.
* {forward}`AddCircle.denseRange_add_nsmul_iff`: the same for the forward orbit of any point.
* {forward}`AddCircle.eq_univ_of_isClosed_of_mapsTo_add`: minimality of a rotation of infinite
  order.
* {forward}`AddCircle.denseRange_nsmul_xor_finite_range`: every $`\mathbb{N}`-orbit is dense or
  finite, and never both.
* {forward}`Irrational.exists_int_sub_nat_mul_mem_Ioo`: for irrational $`\alpha`, some positive
  multiple $`q \alpha` lies within any $`\varepsilon > 0` below an integer.

## References

* M. Einsiedler and T. Ward, _Ergodic Theory with a view towards Number Theory_, GTM 259,
  §1.1 (circle rotations and minimality of irrational rotations).
-/

public section

open Set
open scoped AddSubgroup

namespace AddCircle

section Real

variable {p : ℝ} [Fact (0 < p)] {a : AddCircle p}

/-- The $`\mathbb{N}`-orbit of a point of the circle is dense exactly when the point has infinite
additive order. This is the forward-orbit form of {name}`AddCircle.denseRange_zsmul_iff`. -/
theorem denseRange_nsmul_iff : DenseRange (· • a : ℕ → AddCircle p) ↔ addOrderOf a = 0 :=
  denseRange_zsmul_iff_nsmul.symm.trans denseRange_zsmul_iff

/-- The $`\mathbb{N}`-orbit of the class of a real number {lean}`x` is dense in the circle of period
{lean}`p` exactly when $`x / p` is irrational. This is the forward-orbit form of
{name}`AddCircle.denseRange_zsmul_coe_iff`. -/
theorem denseRange_nsmul_coe_iff {x : ℝ} :
    DenseRange (· • (x : AddCircle p) : ℕ → AddCircle p) ↔ Irrational (x / p) :=
  denseRange_zsmul_iff_nsmul.symm.trans denseRange_zsmul_coe_iff

/-- The forward orbit $`n \mapsto x + n \cdot a` of any point {lean}`x` under the rotation by
{lean}`a` is dense exactly when {lean}`a` has infinite additive order. -/
theorem denseRange_add_nsmul_iff (x : AddCircle p) :
    DenseRange (fun n : ℕ ↦ x + n • a) ↔ addOrderOf a = 0 := by
  have key (y : AddCircle p) {f : ℕ → AddCircle p} (hf : DenseRange f) :
      DenseRange (fun n ↦ y + f n) :=
    (Homeomorph.addLeft y).surjective.denseRange.comp hf (continuous_const.add continuous_id)
  rw [← denseRange_nsmul_iff]
  refine ⟨fun h ↦ ?_, key x⟩
  simpa using key (-x) h

/-- A rotation of the circle by a point of infinite order is minimal: a nonempty closed set which
the rotation maps into itself is the whole circle. -/
theorem eq_univ_of_isClosed_of_mapsTo_add (ha : addOrderOf a = 0) {s : Set (AddCircle p)}
    (hs : IsClosed s) (hne : s.Nonempty) (hmaps : MapsTo (a + ·) s s) : s = univ := by
  obtain ⟨x, hx⟩ := hne
  refine hs.dense_iff.mp (((denseRange_add_nsmul_iff x).mpr ha).mono ?_)
  rintro _ ⟨n, rfl⟩
  simpa [add_left_iterate, add_comm] using hmaps.iterate n hx

/-- The rhythmic dichotomy: the $`\mathbb{N}`-orbit of a point of the circle is either dense or
finite, and never both. It is dense for a point of infinite additive order and finite otherwise. -/
theorem denseRange_nsmul_xor_finite_range (a : AddCircle p) :
    Xor (DenseRange (· • a : ℕ → AddCircle p)) (range (· • a : ℕ → AddCircle p)).Finite := by
  rw [denseRange_nsmul_iff, ← AddSubmonoid.coe_multiples, finite_multiples,
    addOrderOf_eq_zero_iff]
  exact xor_not_left.mpr Iff.rfl

end Real

end AddCircle

/-- For irrational {lean}`α` and $`\varepsilon > 0`, some positive multiple $`q \alpha` lies less
than {lean}`ε` below an integer $`p`: $`0 < p - q \alpha < \varepsilon`. -/
theorem Irrational.exists_int_sub_nat_mul_mem_Ioo {α ε : ℝ} (hα : Irrational α) (hε : 0 < ε) :
    ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, (p : ℝ) - q * α ∈ Ioo 0 ε := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hd := (AddCircle.denseRange_nsmul_coe_iff (p := (1 : ℝ)) (x := α)).2 (by simpa using hα)
  have hU : IsOpen ((↑) '' Ioo (-min ε 1) 0 : Set (AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨q, y, hy, hyq⟩ :=
    hd.exists_mem_open hU ((nonempty_Ioo.2 (by simp [hε])).image _)
  rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff] at hyq
  obtain ⟨k, hk⟩ := hyq
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  have hy₁ : -min ε 1 < y := hy.1
  have hy₂ : y < 0 := hy.2
  refine ⟨q, Nat.pos_of_ne_zero fun hq ↦ ?_, -k, ?_, ?_⟩
  · subst hq
    have h₁ : (-1 : ℤ) < k := by
      have : (-1 : ℝ) < k := by rw [hk]; push_cast; linarith [min_le_right ε 1]
      exact_mod_cast this
    have h₂ : k < 0 := by
      have : (k : ℝ) < 0 := by rw [hk]; push_cast; linarith
      exact_mod_cast this
    omega
  · push_cast; linarith
  · push_cast; linarith [min_le_left ε 1]
