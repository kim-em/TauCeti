/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalMixing
public import Mathlib.Topology.Homeomorph.Defs
import TauCeti.Topology.Maps.IsOpenMap
import Mathlib.Order.Filter.AtTopBot.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Factors, conjugates and iterates of topologically mixing maps

This file proves the structural properties of topological mixing
({name}`TauCeti.IsTopologicallyMixing`) used for maps and for the time-$`t` maps of flows.

## Main results

* {forward}`TauCeti.IsTopologicallyMixing.of_semiconj`: mixing passes to factors by continuous
  semiconjugacies with dense range, for instance continuous surjections;
  {forward}`TauCeti.isTopologicallyMixing_conj_iff` gives invariance under conjugacy by a
  homeomorphism.
* {forward}`TauCeti.IsTopologicallyMixing.iterate`: every iterate $`T^k` with $`k \ge 1` of a mixing
  map is mixing.
* {forward}`TauCeti.IsTopologicallyMixing.of_iterate`,
  {forward}`TauCeti.isTopologicallyMixing_iterate_iff`: for an open map $`T`, for instance a
  homeomorphism, mixing of one iterate $`T^k` with $`k \ge 1` gives mixing of $`T`. A time $`n` is
  $`q k + j` with $`j < k`, and {forward_lean}`T^[j] '' U` is again a nonempty open set, so finitely
  many applications of the mixing of $`T^k` cover all large $`n`.
* {forward}`TauCeti.IsTopologicallyMixing.of_iterate_of_continuous`,
  {forward}`TauCeti.isTopologicallyMixing_iterate_iff_of_continuous`: the same for a continuous map
  $`T`, applying the mixing of $`T^k` to $`U` and the nonempty open set {forward_lean}`T^[j] ⁻¹' V`
  instead.
-/

public section

namespace TauCeti

open Filter Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : X → X} {S : Y → Y}

/-- *Factors.* Topological mixing passes from {lean}`T` to {lean}`S` along a continuous map
{lean}`e` with dense range and $`e \circ T = S \circ e`, for instance a continuous surjection. -/
theorem IsTopologicallyMixing.of_semiconj {e : X → Y} (he : Continuous e)
    (hd : DenseRange e) (hc : Semiconj e T S) (h : IsTopologicallyMixing T) :
    IsTopologicallyMixing S := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  filter_upwards [isTopologicallyMixing_iff.1 h (hU.preimage he) (hd.exists_mem_open hU hU₀)
    (hV.preimage he) (hd.exists_mem_open hV hV₀)] with n ⟨_, ⟨x, hx, rfl⟩, hxV⟩
  exact ⟨e (T^[n] x), ⟨e x, hx, (hc.iterate_right n x).symm⟩, hxV⟩

/-- *Conjugacy invariance.* For a homeomorphism {lean}`e`, the conjugate {lean}`e ∘ T ∘ e.symm` is
topologically mixing if and only if {lean}`T` is. -/
theorem isTopologicallyMixing_conj_iff (e : X ≃ₜ Y) :
    IsTopologicallyMixing (e ∘ T ∘ e.symm) ↔ IsTopologicallyMixing T :=
  ⟨IsTopologicallyMixing.of_semiconj e.symm.continuous e.symm.surjective.denseRange fun y ↦ by simp,
    IsTopologicallyMixing.of_semiconj e.continuous e.surjective.denseRange fun x ↦ by simp⟩

/-- *Iterates.* For $`k \ge 1`, the iterate $`T^k` of a topologically mixing map is topologically
mixing. -/
theorem IsTopologicallyMixing.iterate (h : IsTopologicallyMixing T) {k : ℕ} (hk : 0 < k) :
    IsTopologicallyMixing T^[k] := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  filter_upwards [hlim.eventually (isTopologicallyMixing_iff.1 h hU hU₀ hV hV₀)] with n hn
  rwa [← iterate_mul]

/-- Mixing from the times $`k q + j`: if, for all nonempty open {lean}`U` and {lean}`V` and every
$`j < k`, $`T^{k q + j}(U)` meets {lean}`V` for all large $`q`, then {lean}`T` is topologically
mixing. -/
private theorem of_eventually_iterate_mul_add {k : ℕ} (hk : 0 < k)
    (h : ∀ ⦃U V : Set X⦄, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → ∀ j < k,
      ∀ᶠ q in atTop, (T^[k * q + j] '' U ∩ V).Nonempty) :
    IsTopologicallyMixing T := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 <| (Finset.eventually_all _).2 fun j hj ↦
    h hU hU₀ hV hV₀ j (Finset.mem_range.1 hj)
  filter_upwards [eventually_ge_atTop (Q * k)] with n hn
  simpa only [Nat.div_add_mod] using
    hQ (n / k) ((Nat.le_div_iff_mul_le hk).2 hn) (n % k) (Finset.mem_range.2 (Nat.mod_lt n hk))

/-- *Mixing from one iterate.* If {lean}`T` is an open map and $`T^k` is topologically mixing for
some $`k \ge 1`, then {lean}`T` is topologically mixing. -/
theorem IsTopologicallyMixing.of_iterate (hT : IsOpenMap T) {k : ℕ} (hk : 0 < k)
    (h : IsTopologicallyMixing T^[k]) : IsTopologicallyMixing T := by
  refine of_eventually_iterate_mul_add hk fun U V hU hU₀ hV hV₀ j _ ↦ ?_
  filter_upwards [isTopologicallyMixing_iff.1 h (hT.iterate j U hU) (hU₀.image _) hV hV₀] with q hq
  rwa [← image_comp, ← iterate_mul, ← iterate_add] at hq

/-- *Mixing from one iterate.* If {lean}`T` is continuous and $`T^k` is topologically mixing for
some $`k \ge 1`, then {lean}`T` is topologically mixing. -/
theorem IsTopologicallyMixing.of_iterate_of_continuous (hT : Continuous T) {k : ℕ} (hk : 0 < k)
    (h : IsTopologicallyMixing T^[k]) : IsTopologicallyMixing T := by
  refine of_eventually_iterate_mul_add hk fun U V hU hU₀ hV hV₀ j _ ↦ ?_
  obtain ⟨q, ⟨_, ⟨x, -, rfl⟩, hx⟩, hjq⟩ :=
    ((isTopologicallyMixing_iff.1 h hU hU₀ hV hV₀).and (eventually_ge_atTop j)).exists
  have hV' : (T^[j] ⁻¹' V).Nonempty := by
    refine ⟨T^[k * q - j] x, ?_⟩
    rwa [mem_preimage, ← iterate_add_apply, Nat.add_sub_cancel' (hjq.trans
      (Nat.le_mul_of_pos_left q hk)), iterate_mul]
  filter_upwards [isTopologicallyMixing_iff.1 h hU hU₀ ((hT.iterate j).isOpen_preimage V hV) hV']
    with q ⟨_, ⟨y, hy, rfl⟩, hyV⟩
  refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rwa [mem_preimage, ← iterate_mul, ← iterate_add_apply, add_comm] at hyV

/-- For an open map {lean}`T`, for instance a homeomorphism, and $`k \ge 1`, the iterate $`T^k` is
topologically mixing if and only if {lean}`T` is. -/
theorem isTopologicallyMixing_iterate_iff (hT : IsOpenMap T) {k : ℕ} (hk : 0 < k) :
    IsTopologicallyMixing T^[k] ↔ IsTopologicallyMixing T :=
  ⟨IsTopologicallyMixing.of_iterate hT hk, fun h ↦ h.iterate hk⟩

/-- For a continuous map {lean}`T` and $`k \ge 1`, the iterate $`T^k` is topologically mixing if and
only if {lean}`T` is. -/
theorem isTopologicallyMixing_iterate_iff_of_continuous (hT : Continuous T) {k : ℕ} (hk : 0 < k) :
    IsTopologicallyMixing T^[k] ↔ IsTopologicallyMixing T :=
  ⟨IsTopologicallyMixing.of_iterate_of_continuous hT hk, fun h ↦ h.iterate hk⟩

end TauCeti
