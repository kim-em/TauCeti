/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Complex.SlitPlane
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal domains of the Appell functions

The principal branches of Appell's $`F_1` and $`F_3` live on the set where neither $`1 - x` nor
$`1 - y` lies on $`(-\infty, 0]`, and that of $`F_2` on the set where $`1 - u x - v y` avoids
$`(-\infty, 0]` for all $`u, v \in [0, 1]`, the set on which the integrand of the Euler integral of
$`F_2` over the unit square has no singularity (DLMF 16.15.1–16.15.3; Matsumoto, §3.5). This file
defines both sets and proves their basic topology.

## Main definitions

* {forward}`Complex.appellDomain1`:
  $`\{(x, y) \mid 1 - x \in \operatorname{slitPlane} \land 1 - y \in \operatorname{slitPlane}\}`.
* {forward}`Complex.appellDomain2`:
  $`\{(x, y) \mid \forall u, v \in [0, 1],\ 1 - u x - v y \in \operatorname{slitPlane}\}`.

## Main results

* {forward}`Complex.isOpen_appellDomain1`, {forward}`Complex.starConvex_appellDomain1`,
  {forward}`Complex.isConnected_appellDomain1`:
  {forward (full := Complex.appellDomain1)}`appellDomain1` is open, star-shaped about $`0` and
  connected.
* {forward}`Complex.appellBidisc_subset_appellDomain1`,
  {forward}`Complex.appellSimplex_subset_appellDomain1`: the bidisc $`\max(\|x\|, \|y\|) < 1`, and
  hence the simplex $`\|x\| + \|y\| < 1`, lie in
  {forward (full := Complex.appellDomain1)}`appellDomain1`.
* {forward}`Complex.isOpen_appellDomain2`, {forward}`Complex.starConvex_appellDomain2`,
  {forward}`Complex.isConnected_appellDomain2`:
  {forward (full := Complex.appellDomain2)}`appellDomain2` is open, star-shaped about $`0` and
  connected.
* {forward}`Complex.appellSimplex_subset_appellDomain2`: the simplex $`\|x\| + \|y\| < 1` lies in
  {forward (full := Complex.appellDomain2)}`appellDomain2`.

So each principal domain contains the simplex, on which all three series converge.

## References

* NIST _Digital Library of Mathematical Functions_, Release 1.2.8, §§16.13–16.15,
  {url}`https://dlmf.nist.gov/16`.
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), _Encyclopedia of Special Functions: The Askey–Bateman Project_,
  Vol. II, Cambridge University Press, 2020, §3.5.

The openness of {forward (full := Complex.appellDomain2)}`appellDomain2` is adapted from B. Braams,
[bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/GeneralizedHypergeometric/Appell/EulerIntegrability.lean (the source's openness lemma for the
slit square).
-/

public section

open Set Topology

namespace Complex

/-- The principal domain of Appell's $`F_1` and $`F_3`: the pairs $`(x, y)` with $`1 - x` and
$`1 - y` off $`(-\infty, 0]`. -/
def appellDomain1 : Set (ℂ × ℂ) := {p | 1 - p.1 ∈ slitPlane ∧ 1 - p.2 ∈ slitPlane}

@[simp] theorem mem_appellDomain1 {p : ℂ × ℂ} :
    p ∈ appellDomain1 ↔ 1 - p.1 ∈ slitPlane ∧ 1 - p.2 ∈ slitPlane := Iff.rfl

/-- {name}`appellDomain1` is the square of the principal cut plane {lean}`{z | 1 - z ∈ slitPlane}`.
-/
theorem appellDomain1_eq_prod :
    appellDomain1 = {z : ℂ | 1 - z ∈ slitPlane} ×ˢ {z : ℂ | 1 - z ∈ slitPlane} := by
  ext p
  simp

/-- {name}`appellDomain1` is open. -/
theorem isOpen_appellDomain1 : IsOpen appellDomain1 := by
  rw [appellDomain1_eq_prod]
  exact isOpen_setOf_one_sub_mem_slitPlane.prod isOpen_setOf_one_sub_mem_slitPlane

/-- {name}`appellDomain1` is star-shaped about the origin. -/
theorem starConvex_appellDomain1 : StarConvex ℝ 0 appellDomain1 := by
  rw [appellDomain1_eq_prod, ← Prod.mk_zero_zero]
  exact starConvex_zero_setOf_one_sub_mem_slitPlane.prod starConvex_zero_setOf_one_sub_mem_slitPlane

/-- The origin lies in {name}`appellDomain1`. -/
theorem zero_mem_appellDomain1 : (0 : ℂ × ℂ) ∈ appellDomain1 := by
  simp

/-- {name}`appellDomain1` is connected. -/
theorem isConnected_appellDomain1 : IsConnected appellDomain1 :=
  (starConvex_appellDomain1.isPathConnected zero_mem_appellDomain1).isConnected

/-- The bidisc $`\max(\|x\|, \|y\|) < 1` lies in {name}`appellDomain1`. -/
theorem appellBidisc_subset_appellDomain1 : appellBidisc ⊆ appellDomain1 := fun _ hp => by
  rw [mem_appellBidisc] at hp
  exact ⟨one_sub_mem_slitPlane_of_norm_lt_one hp.1, one_sub_mem_slitPlane_of_norm_lt_one hp.2⟩

/-- The simplex $`\|x\| + \|y\| < 1` lies in {name}`appellDomain1`. -/
theorem appellSimplex_subset_appellDomain1 : appellSimplex ⊆ appellDomain1 :=
  appellSimplex_subset_appellBidisc.trans appellBidisc_subset_appellDomain1

/-- The principal domain of Appell's $`F_2`: the pairs $`(x, y)` with $`1 - u x - v y` off
$`(-\infty, 0]` for all $`u, v \in [0, 1]`. -/
def appellDomain2 : Set (ℂ × ℂ) :=
  {p | ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 1 - u * p.1 - v * p.2 ∈ slitPlane}

@[simp] theorem mem_appellDomain2 {p : ℂ × ℂ} :
    p ∈ appellDomain2 ↔
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 1 - u * p.1 - v * p.2 ∈ slitPlane :=
  Iff.rfl

/-- {name}`appellDomain2` is open. -/
theorem isOpen_appellDomain2 : IsOpen appellDomain2 := by
  -- The condition on the compact square `[0, 1]²` persists near each point of `appellDomain2`.
  refine isOpen_iff_mem_nhds.mpr fun p₀ hp₀ => ?_
  rw [mem_appellDomain2] at hp₀
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous fun z : (ℂ × ℂ) × (ℝ × ℝ) => 1 - (z.2.1 : ℂ) * z.1.1 - (z.2.2 : ℂ) * z.1.2 :=
    by fun_prop
  have := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p q => 1 - (q.1 : ℂ) * p.1 - (q.2 : ℂ) * p.2 ∈ slitPlane) fun q hq =>
      hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (hp₀ q.1 hq.1 q.2 hq.2))
  filter_upwards [this] with p hp
  rw [mem_appellDomain2]
  exact fun u hu v hv => hp (u, v) ⟨hu, hv⟩

/-- {name}`appellDomain2` is star-shaped about the origin. -/
theorem starConvex_appellDomain2 : StarConvex ℝ 0 appellDomain2 := by
  intro p hp a b _ hb hab
  rw [mem_appellDomain2] at hp ⊢
  intro u hu v hv
  have hb1 : b ≤ 1 := by linarith
  have h := hp (b * u) ⟨mul_nonneg hb hu.1, (mul_le_of_le_one_left hu.1 hb1).trans hu.2⟩
    (b * v) ⟨mul_nonneg hb hv.1, (mul_le_of_le_one_left hv.1 hb1).trans hv.2⟩
  simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, real_smul, ofReal_mul] at h ⊢
  convert h using 2 <;> ring

/-- The origin lies in {name}`appellDomain2`. -/
theorem zero_mem_appellDomain2 : (0 : ℂ × ℂ) ∈ appellDomain2 := by
  simp

/-- {name}`appellDomain2` is connected. -/
theorem isConnected_appellDomain2 : IsConnected appellDomain2 :=
  (starConvex_appellDomain2.isPathConnected zero_mem_appellDomain2).isConnected

/-- The simplex $`\|x\| + \|y\| < 1` lies in {name}`appellDomain2`: there
$`\|u x + v y\| \le \|x\| + \|y\| < 1` for $`u, v \in [0, 1]`. -/
theorem appellSimplex_subset_appellDomain2 : appellSimplex ⊆ appellDomain2 := fun p hp => by
  rw [mem_appellSimplex] at hp
  rw [mem_appellDomain2]
  intro u hu v hv
  rw [sub_sub]
  refine one_sub_mem_slitPlane_of_norm_lt_one ((norm_add_le _ _).trans_lt ?_)
  have hu' : ‖(u : ℂ) * p.1‖ ≤ ‖p.1‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hv' : ‖(v : ℂ) * p.2‖ ≤ ‖p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hv.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hv.2
  linarith

/-- `(9/10, 9/10)` lies in `appellDomain1` but not in `appellDomain2`, since
`1 - 9/10 - 9/10 < 0`: the principal domain of `F₂` is smaller than that of `F₁` and `F₃`. -/
example : ((9 / 10 : ℂ), (9 / 10 : ℂ)) ∈ appellDomain1 \ appellDomain2 := by
  refine ⟨by norm_num [mem_slitPlane_iff], fun h => ?_⟩
  have := h 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  norm_num [mem_slitPlane_iff] at this

/-- `(0, -2)` lies in both principal domains, outside the bidisc where the series of `F₁` and
`F₃` converge. -/
example : ((0 : ℂ), (-2 : ℂ)) ∈ (appellDomain1 ∩ appellDomain2) \ appellBidisc := by
  refine ⟨⟨by norm_num [mem_slitPlane_iff], fun u _ v hv => ?_⟩, by norm_num⟩
  have hv₀ : (0 : ℝ) < 1 + v * 2 := by linarith [hv.1]
  simpa [mem_slitPlane_iff] using hv₀

end Complex
