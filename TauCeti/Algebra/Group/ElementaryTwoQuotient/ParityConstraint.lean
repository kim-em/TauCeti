/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.TorsionImage
public import TauCeti.LinearAlgebra.LinearMap.JointConstraint
import scripts.DocRoles

set_option doc.verso true

/-!
# Parity constraints along the torsion-image filtration

Let $`A` be a commutative group with square quotient $`B = A / A^2` and torsion-image filtration
$`B_0 \subseteq B_1 \subseteq \cdots` ({name}`TauCeti.torsionImageFiltration`). For
$`\mathbb{F}_2`-linear maps $`a : V \to U` and $`s : V \to B`, the joint constraint map at level
$`t` is $`L_t : V \to U \times B / B_t`, given by {name}`LinearMap.jointConstraintMap` applied to
$`a`, $`s` and $`B_t`, $`v \mapsto (a(v), s(v) \bmod B_t)`.

This file follows $`L_t` along the filtration. Its kernels increase with $`t`; at $`t = 0` the
kernel is $`\ker a \sqcap \ker s` (by {tactic}`simp`, as $`B_0 = 0`), and once $`B_e = B` it is
$`\ker a`. When $`A` is torsion and $`s (v - v_0)` is the square class of $`b \in A`, the vector
$`v` lies in the translate $`v_0 + \ker L_t` exactly when $`a v = a v_0` and the obstruction
threshold of $`b` is at most $`t`. So the vectors in $`v_0 + \ker L_{t+1}` but not in
$`v_0 + \ker L_t` are those whose obstruction has threshold exactly $`t + 1`; when $`V` is
finite-dimensional their number is the difference of the rank counts of
{name}`LinearMap.ncard_vadd_ker_jointConstraintMap_sdiff`.

In fixed-fibre counts for central extensions (Wood, _Nonabelian Cohen–Lenstra moments_, Duke Math.
J. 168 (2019), §4.1, Proposition 4.1 and equation (6)), $`V = \mathbb{F}_2^N` is the space of degree
parities, $`a` is the class map to the abelianization and $`s` the lift-square map; for odd $`q > 1`
with $`v_2(q - 1) = t + 1`, the parities whose fibres have fixed points form $`v_0 + \ker L_t`
(compare {name}`TauCeti.exists_pow_sub_one_eq_pow_iff_obstructionThreshold_lt`).

## Main results

* {forward}`LinearMap.ker_jointConstraintMap_torsionImageFiltration_mono`: the kernels of $`L_t`
  increase with $`t`.
* {forward}`LinearMap.ker_jointConstraintMap_torsionImageFiltration_eq_ker`: the kernel at a level
  where the filtration is exhausted is $`\ker a`.
* {forward}`LinearMap.mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff`: membership in
  $`v_0 + \ker L_t` in terms of the obstruction threshold.
* {forward}`LinearMap.mem_vadd_ker_jointConstraintMap_torsionImageFiltration_sdiff_iff`: the vectors
  of $`v_0 + \ker L_{t+1}` outside $`v_0 + \ker L_t` are those of exact threshold $`t + 1`.
-/

public section

open TauCeti
open scoped Pointwise

namespace LinearMap

variable {A V U : Type*} [CommGroup A] [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U]
  [Module (ZMod 2) U] (a : V →ₗ[ZMod 2] U) (s : V →ₗ[ZMod 2] ElementaryTwoQuotient A)

/-- The kernels of the joint constraint maps $`L_t` along the torsion-image filtration increase
with $`t`. -/
theorem ker_jointConstraintMap_torsionImageFiltration_mono :
    Monotone fun t ↦ ker (a.jointConstraintMap s (torsionImageFiltration A t)) :=
  (ker_jointConstraintMap_mono a s).comp torsionImageFiltration_mono

/-- In a torsion group, if $`2^e` kills every element of $`2`-power order, then $`B_e = B` and
$`\ker L_e = \ker a`. -/
theorem ker_jointConstraintMap_torsionImageFiltration_eq_ker (hA : IsMulTorsion A) {e : ℕ}
    (he : ∀ (x : A) (k : ℕ), x ^ 2 ^ k = 1 → x ^ 2 ^ e = 1) :
    ker (a.jointConstraintMap s (torsionImageFiltration A e)) = ker a := by
  rw [torsionImageFiltration_eq_top hA he, ker_jointConstraintMap_top]

/-- *Surviving parities and the threshold.* In a torsion group {lean}`A`, if {lean}`s (v - v₀)` is
the square class of {lean}`b`, then $`v \in v_0 + \ker L_t` exactly when {lean}`a v = a v₀` and the
obstruction threshold of {lean}`b` is at most {lean}`t`. -/
theorem mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff (hA : IsMulTorsion A)
    {v₀ v : V} {b : A} (hb : s (v - v₀) = elementaryTwoQuotientMk b) (t : ℕ) :
    v ∈ v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A t)) : Set V) ↔
      a v = a v₀ ∧ obstructionThreshold b ≤ t := by
  rw [mem_vadd_ker_jointConstraintMap_iff, hb, obstructionThreshold_le_iff hA]

/-- *Exact thresholds.* In a torsion group {lean}`A`, if {lean}`s (v - v₀)` is the square class of
{lean}`b`, then {lean}`v` lies in $`v_0 + \ker L_{t+1}` but not in $`v_0 + \ker L_t` exactly when
{lean}`a v = a v₀` and the obstruction threshold of {lean}`b` is $`t + 1`. -/
theorem mem_vadd_ker_jointConstraintMap_torsionImageFiltration_sdiff_iff (hA : IsMulTorsion A)
    {v₀ v : V} {b : A} (hb : s (v - v₀) = elementaryTwoQuotientMk b) (t : ℕ) :
    v ∈ (v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A (t + 1))) : Set V)) \
        (v₀ +ᵥ (ker (a.jointConstraintMap s (torsionImageFiltration A t)) : Set V)) ↔
      a v = a v₀ ∧ obstructionThreshold b = t + 1 := by
  rw [Set.mem_sdiff, mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff a s hA hb,
    mem_vadd_ker_jointConstraintMap_torsionImageFiltration_iff a s hA hb]
  by_cases h : a v = a v₀
  · simp only [h, true_and]
    omega
  · simp [h]

end LinearMap
