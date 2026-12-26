/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import TauCeti.Algebra.Order.Floor.Ring

import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Neighbourhoods and the intervals between multiples of a step

For a step $`\delta > 0` in a linearly ordered field with an integer floor and an order-closed
topology, the closed intervals $`[\delta m, \delta (m + 1)]` with $`m \in \mathbb{Z}` through a
point $`x` cover a neighbourhood of $`x`: every point near $`x` shares one of these intervals with
$`x`.

A map $`G` on $`X \times K` which is periodic in the second coordinate near $`0`, in the sense that
$`G(y, t + 1) = G(y, t)` for $`t` slightly below $`0`, has a periodization
$`(y, t) \mapsto G(y, \operatorname{fract}(t))` which near every point $`z` is a translate
$`(y, t) \mapsto G(y, t - \lfloor z_2 \rfloor)` of $`G`. So the periodization inherits every local
property of $`G`, such as smoothness. More generally, if $`G (y, t + 1) = \psi (G (y, t))` near $`0`
for a permutation $`\psi` of the target, then the twisted periodization
$`(y, t) \mapsto \psi^{\lfloor t \rfloor}(G(y, \operatorname{fract}(t)))` is near $`z` the translate
of $`G` followed by $`\psi^{\lfloor z_2 \rfloor}`. Near points whose second coordinate lies in
$`(0, 1)`, any periodization agrees with $`G` itself.

Away from the natural numbers, the natural floor $`\lfloor \cdot \rfloor_+` is locally constant, and
just to the left of any point $`x` it equals $`\lceil x\rceil_+ - 1`.

## Main results

* {forward}`TauCeti.eventually_exists_int_mem_Icc_and_mem`: every point near $`x` lies in an
  interval $`[\delta m, \delta (m + 1)]` that contains $`x`.
* {forward}`TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`: near every point, the twisted
  periodization of a map with a twisted periodicity near $`0` is a translate of the map followed by
  a power of the twist.
* {forward}`TauCeti.apply_fract_snd_eventuallyEq`: near every point, the periodization of a map
  which is periodic near $`0` is a translate of the map.
* {forward}`TauCeti.apply_fract_snd_eventuallyEq_self`: near points whose second coordinate lies in
  $`(0, 1)`, a map read through {name}`Int.fract` of the second coordinate agrees with the map.
* {forward}`TauCeti.eventually_natFloor_eq`: $`\lfloor y\rfloor_+ = \lfloor x\rfloor_+` for all $`y`
  near a point $`x` which is not a natural number.
* {forward}`Nat.eventually_floor_eq_ceil_sub_one_nhdsLT`:
  $`\lfloor y\rfloor_+ = \lceil x\rceil_+ - 1` for all $`y` just left of $`x`.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
  [TopologicalSpace K] [OrderClosedTopology K] {δ : K}

/-- For a step $`\delta > 0`, every point near {lean}`x` shares an interval
$`[\delta m, \delta (m + 1)]`, $`m \in \mathbb{Z}`, with {lean}`x`. -/
theorem eventually_exists_int_mem_Icc_and_mem (hδ : 0 < δ) (x : K) :
    ∀ᶠ y in 𝓝 x, ∃ m : ℤ,
      x ∈ Icc (δ * m) (δ * (m + 1)) ∧ y ∈ Icc (δ * m) (δ * (m + 1)) := by
  have hm₁ : δ * ⌊x / δ⌋ ≤ x := (mem_Icc_mul_floor_div hδ x).1
  have hm₂ : x < δ * (⌊x / δ⌋ + 1) := by
    rw [mul_comm, ← div_lt_iff₀ hδ]
    exact Int.lt_floor_add_one _
  have hn₁ : δ * ((⌈x / δ⌉ - 1 : ℤ) : K) < x := by
    rw [mul_comm, ← lt_div_iff₀ hδ]
    push_cast
    linarith [Int.ceil_lt_add_one (x / δ)]
  have hn₂ : x ≤ δ * (((⌈x / δ⌉ - 1 : ℤ) : K) + 1) := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    push_cast
    linarith [Int.le_ceil (x / δ)]
  filter_upwards [Ioo_mem_nhds hn₁ hm₂] with y hy
  rcases le_total x y with hxy | hyx
  · exact ⟨⌊x / δ⌋, ⟨hm₁, hm₂.le⟩, hm₁.trans hxy, hy.2.le⟩
  · exact ⟨⌈x / δ⌉ - 1, ⟨hn₁.le, hn₂⟩, hy.1.le, hyx.trans hn₂⟩

/-- Near every point {lean}`z`, the twisted periodization
$`(y, t) \mapsto \psi^{\lfloor t \rfloor}(G(y, \operatorname{fract}(t)))` of a map {lean}`G` with
$`G (y, t + 1) = \psi (G (y, t))` for $`t` slightly below $`0`, where {lean}`ψ` is a permutation of
the target, is the map $`(y, t) \mapsto \psi^{\lfloor z_2 \rfloor}(G(y, t - \lfloor z_2 \rfloor))`.
-/
theorem apply_zpow_floor_fract_snd_eventuallyEq {X M : Type*} [TopologicalSpace X]
    {ψ : Equiv.Perm M} {G : X × K → M} {ε : K} (hε : 0 < ε)
    (hG : ∀ y {t : K}, -ε < t → t < 0 → G (y, t + 1) = ψ (G (y, t))) (z : X × K) :
    (fun w : X × K ↦ (ψ ^ ⌊w.2⌋) (G (w.1, Int.fract w.2))) =ᶠ[𝓝 z]
      fun w ↦ (ψ ^ ⌊z.2⌋) (G (w.1, w.2 - ⌊z.2⌋)) := by
  have hz₁ : z.2 < ⌊z.2⌋ + 1 := Int.lt_floor_add_one _
  have hz₀ : (⌊z.2⌋ : K) ≤ z.2 := Int.floor_le _
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hδε : min ε 1 ≤ ε := min_le_left _ _
  have hδ₁ : min ε 1 ≤ 1 := min_le_right _ _
  by_cases h : Int.fract z.2 = 0
  · -- At the seam `fract` jumps by `1` and the floor drops by `1`, which `ψ` compensates.
    rw [← Int.self_sub_floor, sub_eq_zero] at h
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (by linarith : (⌊z.2⌋ : K) - min ε 1 < z.2),
      (isOpen_lt continuous_snd continuous_const).mem_nhds
        (by linarith : z.2 < ⌊z.2⌋ + min ε 1)] with w hw₀ hw₁
    rcases le_or_gt (⌊z.2⌋ : K) w.2 with hw | hw
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw, by linarith⟩
      rw [h', h'']
    · have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋ - 1, by push_cast; ring⟩
      have h'' : ⌊w.2⌋ = ⌊z.2⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [h', h'', hG _ (by linarith) (by linarith), ← Equiv.Perm.mul_apply, ← zpow_add_one,
        sub_add_cancel]
  · -- Off the seam, the floor is locally constant and `fract` is a translation near `z`.
    have hz : (⌊z.2⌋ : K) < z.2 :=
      lt_of_le_of_ne hz₀ fun h' ↦ h (by rw [← Int.self_sub_floor]; linarith)
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz,
      (isOpen_lt continuous_snd continuous_const).mem_nhds hz₁] with w hw₀ hw₁
    have h' : Int.fract w.2 = w.2 - ⌊z.2⌋ :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊z.2⌋, by ring⟩
    have h'' : ⌊w.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hw₀.le, hw₁⟩
    rw [h', h'']

/-- Near every point {lean}`z`, the periodization $`(y, t) \mapsto G(y, \operatorname{fract}(t))` of
a map {lean}`G` which is periodic in its second coordinate near $`0` is the translate
$`(y, t) \mapsto G(y, t - \lfloor z_2 \rfloor)` of {lean}`G`. This is the case $`\psi = 1` of
{name}`TauCeti.apply_zpow_floor_fract_snd_eventuallyEq`.
-/
theorem apply_fract_snd_eventuallyEq {X M : Type*} [TopologicalSpace X] {G : X × K → M} {ε : K}
    (hε : 0 < ε) (hG : ∀ y {t : K}, -ε < t → t < 0 → G (y, t + 1) = G (y, t)) (z : X × K) :
    (fun w : X × K ↦ G (w.1, Int.fract w.2)) =ᶠ[𝓝 z] fun w ↦ G (w.1, w.2 - ⌊z.2⌋) := by
  simpa using apply_zpow_floor_fract_snd_eventuallyEq (ψ := 1) hε
    (fun y _ h₁ h₂ ↦ (hG y h₁ h₂).trans (Equiv.Perm.one_apply _).symm) z

omit [IsStrictOrderedRing K] in
/-- Near a point whose second coordinate lies in $`(0, 1)`, a map {lean}`G` read through the
fractional part {name}`Int.fract` of the second coordinate agrees with {lean}`G`. -/
theorem apply_fract_snd_eventuallyEq_self {X M : Type*} [TopologicalSpace X] {G : X × K → M}
    {z : X × K} (hz : z.2 ∈ Ioo (0 : K) 1) :
    (fun w : X × K ↦ G (w.1, Int.fract w.2)) =ᶠ[𝓝 z] G := by
  filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
  rw [Int.fract_eq_self.2 ⟨hw.1.le, hw.2⟩]

/-- Away from the natural numbers $`\lfloor \cdot \rfloor_+` is locally constant. -/
theorem eventually_natFloor_eq {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorSemiring R] [TopologicalSpace R] [OrderClosedTopology R] {x : R}
    (hx : ∀ n : ℕ, x ≠ n) : ∀ᶠ y in 𝓝 x, ⌊y⌋₊ = ⌊x⌋₊ := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · filter_upwards [Iio_mem_nhds hx0] with y hy
    rw [Nat.floor_of_nonpos hy.le, Nat.floor_of_nonpos hx0.le]
  · have hlt : (⌊x⌋₊ : R) < x := lt_of_le_of_ne (Nat.floor_le hx0) (hx _).symm
    filter_upwards [Ioo_mem_nhds hlt (Nat.lt_floor_add_one x)] with y hy
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.1.le)).mpr ⟨hy.1.le, hy.2⟩

end TauCeti

namespace Nat

open Filter Topology

/-- Just to the left of {lean}`x`, the integer part is $`\lceil x\rceil_+ - 1`. -/
theorem eventually_floor_eq_ceil_sub_one_nhdsLT {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] [TopologicalSpace R] [OrderClosedTopology R]
    (x : R) : ∀ᶠ y in 𝓝[<] x, ⌊y⌋₊ = ⌈x⌉₊ - 1 := by
  rcases le_or_gt x 0 with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Nat.floor_of_nonpos ((Set.mem_Iio.mp hy).le.trans hx), Nat.ceil_eq_zero.mpr hx]
  · have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
    have hm : ((⌈x⌉₊ - 1 : ℕ) : R) < x := by
      rw [Nat.cast_sub h1, Nat.cast_one, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one hx.le
    filter_upwards [Ioo_mem_nhdsLT hm] with y ⟨hy1, hy2⟩
    rw [Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy1.le)]
    refine ⟨hy1.le, ?_⟩
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    exact hy2.trans_le (Nat.le_ceil x)

end Nat
