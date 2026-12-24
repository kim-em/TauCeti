/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Topology.Algebra.Module.Submodule
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.LinearAlgebra.Complex.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Period pairs and removable singularities along a period lattice

Every full lattice in $`\mathbb{C}` is the lattice of a period pair
({forward}`Submodule.exists_periodPair_lattice_eq_of_isZLattice`); as an additive subgroup it
consists of the integer combinations of the two periods
({forward}`AddSubgroup.exists_periodPair_mem_iff_of_isZLattice`). In particular every subgroup lying
between the lattices of two period pairs is itself the lattice of a period pair
({forward}`Submodule.exists_periodPair_lattice_eq_of_le_of_le`).

Elementary analytic facts about functions that are only controlled off the lattice
{name}`PeriodPair.lattice` of a period pair $`L`:

* {forward}`PeriodPair.countable_lattice`, {forward}`PeriodPair.eventually_notMem_lattice`: the
  lattice is countable and avoided by a punctured neighbourhood of every point;
* {forward}`PeriodPair.eq_of_eqOn_compl_lattice`,
  {forward}`PeriodPair.eq_of_eqOn_add_notMem_lattice`: continuous functions that agree off the
  lattice, or off a translate of it, are equal;
* {forward}`PeriodPair.differentiable_of_periodic`: a lattice-periodic function that is
  differentiable at $`0` and off the lattice is entire;
* {forward}`PeriodPair.exists_eqOn_const_of_periodic`: a lattice-periodic function, analytic off the
  lattice and meromorphic at $`0` without a pole there, is constant off the lattice (Liouville).

The lattice is stable under integer multiples ({forward}`PeriodPair.intCast_mul_mem_lattice`), and
the coordinates of $`m \omega_1 + n \omega_2` in {name}`PeriodPair.latticeBasis` are $`m` and $`n`
({forward}`PeriodPair.latticeBasis_repr_eq`), and its covolume is
$`|\operatorname{Im}(\operatorname{conj}(\omega_1) \omega_2)|`
({forward}`PeriodPair.covolume_lattice`).

At positive level $`N`, the division point $`(m \omega_1 + n \omega_2) / N` lies in the lattice
exactly when $`m` and $`n` vanish modulo $`N`
({forward}`PeriodPair.div_mem_lattice_iff_intCast_eq_zero`); for a residue pair
$`a \in (\mathbb{Z}/N\mathbb{Z})^2` this says that its division point is a period only for $`a = 0`
({forward}`PeriodPair.val_mul_ω₁_add_val_mul_ω₂_div_mem_lattice_iff`); at level $`2`,
$`(m \omega_1 + n \omega_2) / 2` is a period exactly when $`m` and $`n` are even
({forward}`PeriodPair.div_two_mem_lattice_iff`). At level two this also shows that
$`\mathbb{C} / \Lambda` has exactly three points of order two: given three distinct ones $`t`,
$`t'`, $`t - t'`, every half-period is congruent to $`0`, $`t`, $`t'` or $`t - t'`
({forward}`PeriodPair.mem_lattice_or_sub_mem_lattice_of_two_mul_mem`), and every point $`t` has a
point of order two not congruent to it ({forward}`PeriodPair.exists_notMem_two_mul_mem_sub_notMem`).
More generally, every $`N`-torsion point is congruent to one of the $`N^2` points
$`(a \omega_1 + b \omega_2) / N` with $`a, b \in \operatorname{Fin}(N)`
({forward}`PeriodPair.exists_fin_sub_mem_of_natCast_mul_mem`).

A nonzero real number $`x` and a non-real $`w` form the period pair
{forward_lean}`PeriodPair.ofReal x w`, whose lattice is $`\mathbb{Z} x \oplus \mathbb{Z} w`
({forward}`PeriodPair.lattice_ofReal`).

The complex conjugate of a period pair $`(\omega_1, \omega_2)` is the period pair
$`(\operatorname{conj}(\omega_1), \operatorname{conj}(\omega_2))`
({forward}`PeriodPair.instInvolutiveStar`), whose lattice is the complex conjugate
$`\operatorname{conj}(\Lambda)` of the lattice $`\Lambda`
({forward}`PeriodPair.mem_lattice_star_iff`) and has the same covolume
({forward}`PeriodPair.covolume_lattice_star`). Reindexing the absolutely convergent lattice sums
along $`l \mapsto \operatorname{conj}(l)` gives
$`G_k(\operatorname{conj}(\Lambda)) = \operatorname{conj}(G_k(\Lambda))`
({forward}`PeriodPair.G_star`), so
$`g_2(\operatorname{conj}(\Lambda)) = \operatorname{conj}(g_2(\Lambda))` and
$`g_3(\operatorname{conj}(\Lambda)) = \operatorname{conj}(g_3(\Lambda))`; the same reindexing gives
$`\wp_{\operatorname{conj}(\Lambda)}(\operatorname{conj}(z)) = \operatorname{conj}(\wp_\Lambda(z))`
({forward}`PeriodPair.weierstrassP_star`). Complex conjugation preserves the lattice as soon as it
maps $`\omega_1` and $`\omega_2` into it ({forward}`PeriodPair.conj_mem_lattice_of_conj_mem`), and
then {forward_lean}`℘` commutes with it:
$`\wp(\operatorname{conj}(z)) = \operatorname{conj}(\wp(z))`
({forward}`PeriodPair.weierstrassP_conj`).

## Provenance

{forward}`PeriodPair.eq_of_eqOn_compl_lattice` is adapted from the source's lemma for functions
agreeing off a translate of the lattice (file [src/Lib/CM/Sigma/Basic.lean][Basic]) in grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC). There the functions are entire and agree off a translate of the lattice; here they
are continuous and agree off the lattice itself.

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter
open scoped ComplexConjugate Topology

namespace Submodule

/-- Every full lattice in $`\mathbb{C}` is the lattice of a period pair: a $`\mathbb{Z}`-basis of
the lattice is an $`\mathbb{R}`-basis of $`\mathbb{C}`. -/
theorem exists_periodPair_lattice_eq_of_isZLattice (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ∃ L : PeriodPair, L.lattice = Λ := by
  let b := Module.finBasisOfFinrankEq ℤ Λ
    (by rw [ZLattice.rank ℝ Λ, Complex.finrank_real_complex] : Module.finrank ℤ Λ = 2)
  let b' := b.ofZLatticeBasis ℝ Λ
  refine ⟨⟨b' 0, b' 1, ?_⟩, ?_⟩
  · convert b'.linearIndependent using 1
    ext i
    fin_cases i <;> rfl
  · rw [PeriodPair.lattice, ← b.ofZLatticeBasis_span ℝ]
    congr 1
    ext z
    simp [b', Fin.exists_fin_two, eq_comm]

/-- *Overlattices are lattices.* A subgroup $`\Lambda \subseteq \mathbb{C}` lying between the
lattices of two period pairs is the lattice of a period pair: it is discrete as a subgroup of the
larger lattice, and of full rank as it contains the smaller one. -/
theorem exists_periodPair_lattice_eq_of_le_of_le {Λ : Submodule ℤ ℂ} {L L' : PeriodPair}
    (hL : L.lattice ≤ Λ) (hL' : Λ ≤ L'.lattice) : ∃ M : PeriodPair, M.lattice = Λ := by
  have : DiscreteTopology Λ :=
    DiscreteTopology.of_subset (inferInstance : DiscreteTopology L'.lattice) hL'
  have : IsZLattice ℝ Λ := IsZLattice.of_le (L₁ := L.lattice) hL
  exact Λ.exists_periodPair_lattice_eq_of_isZLattice

end Submodule

namespace AddSubgroup

/-- Every full lattice $`\Lambda \subseteq \mathbb{C}` consists of the integer combinations
$`m \omega_1 + n \omega_2` of the periods of some period pair
({name}`Submodule.exists_periodPair_lattice_eq_of_isZLattice`). -/
theorem exists_periodPair_mem_iff_of_isZLattice (Λ : AddSubgroup ℂ) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ.toIntSubmodule] :
    ∃ L : PeriodPair, ∀ x, x ∈ Λ ↔ ∃ m n : ℤ, m * L.ω₁ + n * L.ω₂ = x := by
  obtain ⟨L, hL⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ.toIntSubmodule
  refine ⟨L, fun x ↦ ?_⟩
  rw [← PeriodPair.mem_lattice, hL, ← Submodule.mem_toAddSubgroup,
    AddSubgroup.toIntSubmodule_toAddSubgroup]

end AddSubgroup

namespace PeriodPair

variable (L : PeriodPair)

/-- The lattice of a period pair is countable. -/
lemma countable_lattice : (L.lattice : Set ℂ).Countable :=
  countable_of_Lindelof_of_discrete (X := L.lattice)

/-- Every point has a punctured neighbourhood avoiding the lattice. -/
lemma eventually_notMem_lattice (l₀ : ℂ) : ∀ᶠ u in 𝓝[≠] l₀, u ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l₀),
    self_mem_nhdsWithin] with u hu hne using fun h ↦ hu ⟨h, hne⟩

/-- Two continuous functions that agree off the lattice are equal. -/
lemma eq_of_eqOn_compl_lattice {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : Set.EqOn f g (L.lattice : Set ℂ)ᶜ) : f = g :=
  hf.ext_on (L.countable_lattice.dense_compl ℝ) hg h

/-- Two continuous functions that agree off the translate $`\Lambda - t` of the lattice are equal.
-/
lemma eq_of_eqOn_add_notMem_lattice (t : ℂ) {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : Set.EqOn f g {w | w + t ∉ L.lattice}) : f = g :=
  hf.ext_on ((L.countable_lattice.preimage (add_left_injective t)).dense_compl ℝ) hg h

/-- A function that is periodic under every lattice vector, differentiable at $`0` and
differentiable off the lattice is differentiable everywhere. -/
lemma differentiable_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : ℂ → E} (hper : ∀ w ∈ L.lattice, Function.Periodic H w)
    (h₀ : DifferentiableAt ℂ H 0) (hoff : ∀ x ∉ L.lattice, DifferentiableAt ℂ H x) :
    Differentiable ℂ H := by
  intro x
  by_cases hx : x ∈ L.lattice
  · have hcomp : H = fun y ↦ H (y - x) := funext fun y ↦ by
      rw [← hper x hx (y - x), sub_add_cancel]
    rw [hcomp]
    exact differentiableAt_comp_sub_const.mpr (by simpa using h₀)
  · exact hoff x hx

/-- A function into a complex normed space that is periodic and analytic off the period lattice is
constant there if its meromorphic germ at zero has nonnegative order. Compare
{name (scope := "TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville")}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const`,
for scalar functions that are meromorphic and periodic everywhere. Adapted from Tau Ceti PR #50388
by sqrt-of-2. -/
theorem exists_eqOn_const_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E}
    (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ) (h₀ : MeromorphicAt f 0)
    (hper : ∀ l : L.lattice, Set.EqOn (fun z ↦ f (z + l)) f (L.lattice : Set ℂ)ᶜ)
    (hord : 0 ≤ meromorphicOrderAt f 0) :
    ∃ c : E, Set.EqOn f (fun _ ↦ c) (L.lattice : Set ℂ)ᶜ := by
  obtain ⟨a, ha₀, hfa⟩ := (h₀.meromorphicOrderAt_nonneg_iff).mp hord
  classical
  let g : ℂ → E := fun z ↦ if z ∈ L.lattice then a 0 else f z
  have hga : Set.EqOn g f (L.lattice : Set ℂ)ᶜ := fun _ hz ↦ ite_eq_right hz
  have hgp (l : L.lattice) : Function.Periodic g l := by
    intro z
    by_cases hz : z ∈ L.lattice
    · simp [g, add_mem hz l.property, hz]
    · simp only [g, L.lattice.add_mem_iff_left l.property, ite_eq_right hz, hper l hz]
  have hg₀ : DifferentiableAt ℂ g 0 := by
    apply (ha₀.congr ?_).differentiableAt
    rw [← nhdsNE_sup_pure]
    refine eventually_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [hfa, L.eventually_notMem_lattice 0] with z hza hz
      exact hza.symm.trans (hga hz).symm
    · simp [g]
  have hg : Differentiable ℂ g := L.differentiable_of_periodic
    (fun l hl ↦ hgp ⟨l, hl⟩) hg₀ fun z hz ↦
      (ha z hz).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.mono (L.isClosed_lattice.isOpen_compl.mem_nhds hz) hga)
  obtain ⟨c, h⟩ := hg.exists_eq_const_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice g hg.continuous
      fun z l hl ↦ hgp ⟨l, hl⟩ z).isBounded
  exact ⟨c, fun z hz ↦ (hga hz).symm.trans (congrFun h z)⟩

/-- The lattice is stable under multiplication by integers. -/
lemma intCast_mul_mem_lattice (n : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (n : ℂ) * z ∈ L.lattice := by
  simpa [zsmul_eq_mul] using zsmul_mem hz n

/-- The coordinates of $`m \omega_1 + n \omega_2` in the basis $`\omega_1, \omega_2` of the lattice
are {lean}`m` and {lean}`n`. -/
lemma latticeBasis_repr_eq {L : PeriodPair} {m n : ℤ} {x : L.lattice}
    (hx : (m : ℂ) * L.ω₁ + n * L.ω₂ = x) :
    L.latticeBasis.repr x 0 = m ∧ L.latticeBasis.repr x 1 = n := by
  have : x = m • L.latticeBasis 0 + n • L.latticeBasis 1 := by
    ext
    simp [← hx, zsmul_eq_mul]
  subst this
  simp

/-- The covolume of the lattice of a period pair is
$`|\operatorname{Im}(\operatorname{conj}(\omega_1) \omega_2)|`, the area of the parallelogram
spanned by {name}`ω₁` and {name}`ω₂`. -/
lemma covolume_lattice : ZLattice.covolume L.lattice = |(conj L.ω₁ * L.ω₂).im| := by
  simpa using ZLattice.covolume_eq_abs_im L.lattice L.latticeBasis

/-- If both integer coordinates vanish modulo {lean}`N`, their division point lies in the period
lattice. At $`N = 0` the quotient is zero by Lean's division-by-zero convention. -/
theorem div_mem_lattice_of_intCast_eq_zero {N : ℕ} {m n : ℤ}
    (hm : (m : ZMod N) = 0) (hn : (n : ZMod N) = 0) :
    (m * L.ω₁ + n * L.ω₂) / N ∈ L.lattice := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hm
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hn
  rcases eq_or_ne (N : ℂ) 0 with hN | hN
  · rw [hN, div_zero]
    exact zero_mem _
  convert add_mem (zsmul_mem L.ω₁_mem_lattice k) (zsmul_mem L.ω₂_mem_lattice l) using 1
  rw [hk, hl, div_eq_iff hN]
  push_cast
  simp only [zsmul_eq_mul]
  ring

/-- At positive level, a division point $`(m \omega_1 + n \omega_2) / N` lies in the period lattice
exactly when both integer coordinates vanish modulo {lean}`N`. -/
@[simp]
theorem div_mem_lattice_iff_intCast_eq_zero {N : ℕ} [NeZero N] {m n : ℤ} :
    (m * L.ω₁ + n * L.ω₂) / N ∈ L.lattice ↔ (m : ZMod N) = 0 ∧ (n : ZMod N) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ L.div_mem_lattice_of_intCast_eq_zero h.1 h.2⟩
  have hN : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
  have h' : ((m / (N : ℤ) : ℚ) : ℂ) * L.ω₁ + ((n / (N : ℤ) : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1
    push_cast
    ring
  obtain ⟨hm, hn⟩ := mul_ω₁_add_mul_ω₂_mem_lattice.mp h'
  rw [Rat.den_div_intCast_eq_one_iff _ _ hN] at hm hn
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨hm, hn⟩

/-- At positive level, the division point
$`(\operatorname{val}(a_0) \omega_1 + \operatorname{val}(a_1) \omega_2) / N` of a residue pair
$`a \in (\mathbb{Z}/N\mathbb{Z})^2` lies in the period lattice exactly when $`a = 0`. -/
theorem val_mul_ω₁_add_val_mul_ω₂_div_mem_lattice_iff {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    ((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N ∈ L.lattice ↔ a = 0 := by
  have h := L.div_mem_lattice_iff_intCast_eq_zero (N := N) (m := (a 0).val) (n := (a 1).val)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h, funext_iff, Fin.forall_fin_two, Pi.zero_apply, Pi.zero_apply]

/-- The division point $`(m \omega_1 + n \omega_2) / 2` lies in the period lattice exactly when
{lean}`m` and {lean}`n` are even. -/
@[simp]
theorem div_two_mem_lattice_iff (m n : ℤ) :
    (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧ Even n := by
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd] using
    L.div_mem_lattice_iff_intCast_eq_zero (N := 2) (m := m) (n := n)

/-- *The points of order two of $`\mathbb{C} / \Lambda`.* If {lean}`t`, {lean}`t'` and $`t - t'` are
half-periods outside the lattice, every half-period {lean}`x` is congruent modulo the lattice to
$`0`, {lean}`t`, {lean}`t'` or $`t - t'`. -/
theorem mem_lattice_or_sub_mem_lattice_of_two_mul_mem {x t t' : ℂ} (hx : 2 * x ∈ L.lattice)
    (ht : 2 * t ∈ L.lattice) (ht' : 2 * t' ∈ L.lattice) (h₁ : t ∉ L.lattice)
    (h₂ : t' ∉ L.lattice) (h₃ : t - t' ∉ L.lattice) :
    x ∈ L.lattice ∨ x - t ∈ L.lattice ∨ x - t' ∈ L.lattice ∨ x - (t - t') ∈ L.lattice := by
  -- a half-period `y` with `2 y = m ω₁ + n ω₂` is a period exactly when `m, n` are even
  have key {m n : ℤ} {y : ℂ} (h : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * y) :
      y ∈ L.lattice ↔ (m : ZMod 2) = 0 ∧ (n : ZMod 2) = 0 := by
    rw [← L.div_mem_lattice_iff_intCast_eq_zero (N := 2), h]
    norm_num
  obtain ⟨a, b, hab⟩ := mem_lattice.mp hx
  obtain ⟨c, e, hce⟩ := mem_lattice.mp ht
  obtain ⟨f, g, hfg⟩ := mem_lattice.mp ht'
  rw [key hce] at h₁
  rw [key hfg] at h₂
  rw [key (m := c - f) (n := e - g) (by push_cast; linear_combination hce - hfg)] at h₃
  rw [key hab, key (m := a - c) (n := b - e) (by push_cast; linear_combination hab - hce),
    key (m := a - f) (n := b - g) (by push_cast; linear_combination hab - hfg),
    key (m := a - c + f) (n := b - e + g) (by push_cast; linear_combination hab - hce + hfg)]
  push_cast at h₃ ⊢
  generalize (a : ZMod 2) = A, (b : ZMod 2) = B, (c : ZMod 2) = C, (e : ZMod 2) = E,
    (f : ZMod 2) = F, (g : ZMod 2) = G at *
  revert A B C E F G
  simp only [imp_iff_not_or]
  decide

/-- *A point of order two avoiding a given class.* For every $`t \in \mathbb{C}` there is a point
$`u` of order two of $`\mathbb{C} / \Lambda` ($`u \notin \Lambda`, $`2 u \in \Lambda`) with
$`u - t \notin \Lambda`: one of $`\omega_1 / 2` and $`\omega_2 / 2` works, since they are not
congruent to each other. -/
theorem exists_notMem_two_mul_mem_sub_notMem (t : ℂ) :
    ∃ u, u ∉ L.lattice ∧ 2 * u ∈ L.lattice ∧ u - t ∉ L.lattice := by
  by_cases h : L.ω₁ / 2 - t ∈ L.lattice
  · refine ⟨L.ω₂ / 2, L.ω₂_div_two_notMem_lattice,
      by simpa [mul_div_cancel₀] using L.ω₂_mem_lattice, fun h' ↦ ?_⟩
    refine Int.not_even_one ((L.div_two_mem_lattice_iff 1 (-1)).mp ?_).1
    convert sub_mem h h' using 1
    push_cast
    ring
  · exact ⟨L.ω₁ / 2, L.ω₁_div_two_notMem_lattice,
      by simpa [mul_div_cancel₀] using L.ω₁_mem_lattice, h⟩

/-- Every {lean}`N`-torsion point {lean}`t` ({lean}`(N : ℂ) * t ∈ L.lattice`, $`N \ne 0`) is
congruent modulo {lean}`L.lattice` to one of the $`N^2` representatives
$`a \cdot (\omega_1 / N) + b \cdot (\omega_2 / N)` for $`a, b \in \operatorname{Fin}(N)`. -/
theorem exists_fin_sub_mem_of_natCast_mul_mem {N : ℕ} (hN : N ≠ 0)
    {t : ℂ} (ht : (N : ℂ) * t ∈ L.lattice) :
    ∃ p : Fin N × Fin N,
      t - ((p.1 : ℕ) * (L.ω₁ / N) + (p.2 : ℕ) * (L.ω₂ / N)) ∈ L.lattice := by
  -- an integer is `N` times its quotient plus a remainder in `Fin N`
  have hdiv (k : ℤ) : ∃ r : Fin N, (k : ℂ) = (N : ℂ) * (k / (N : ℤ) : ℤ) + (r : ℕ) := by
    have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hN)
    have h2 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN))
    have h3 := Int.mul_ediv_add_emod k N
    refine ⟨⟨(k % (N : ℤ)).toNat, by omega⟩, ?_⟩
    have h4 : k = (N : ℤ) * (k / (N : ℤ)) + ((k % (N : ℤ)).toNat : ℕ) := by omega
    exact_mod_cast h4
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp ht
  obtain ⟨a, ha⟩ := hdiv m
  obtain ⟨b, hb⟩ := hdiv n
  refine ⟨(a, b), mem_lattice.mpr ⟨m / N, n / N, ?_⟩⟩
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hNc]
  linear_combination hmn - L.ω₁ * ha - L.ω₂ * hb

/-! ### Period pairs with a real period -/

/-- The period pair $`(x, w)` of a nonzero real number {lean}`x` and a non-real complex number
{lean}`w`. -/
def ofReal (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) : PeriodPair where
  ω₁ := x
  ω₂ := w
  indep := TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero.mpr (by simp [hx, hw])

@[simp] lemma ofReal_ω₁ (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) :
    (ofReal x w hx hw).ω₁ = x := (rfl)

@[simp] lemma ofReal_ω₂ (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) :
    (ofReal x w hx hw).ω₂ = w := (rfl)

/-- The lattice of {lean}`PeriodPair.ofReal x w` is $`\mathbb{Z} x \oplus \mathbb{Z} w`. -/
lemma lattice_ofReal (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) :
    (ofReal x w hx hw).lattice = Submodule.span ℤ {(x : ℂ), w} := (rfl)

/-! ### Complex conjugation -/

/-- The *complex conjugate* {lean}`(conj ω₁, conj ω₂)` of a period pair. Its lattice is the complex
conjugate of the lattice ({forward}`PeriodPair.mem_lattice_star_iff`). -/
instance instInvolutiveStar : InvolutiveStar PeriodPair where
  star L :=
    { ω₁ := conj L.ω₁
      ω₂ := conj L.ω₂
      indep := LinearIndependent.pair_iff.mpr fun s t h ↦
        LinearIndependent.pair_iff.mp L.indep s t (by simpa using congrArg conj h) }
  star_involutive L := by
    beta_reduce
    congr 1 <;> simp

@[simp] lemma star_ω₁ : (star L).ω₁ = conj L.ω₁ := (rfl)

@[simp] lemma star_ω₂ : (star L).ω₂ = conj L.ω₂ := (rfl)

variable {L} in
/-- The lattice of the conjugate period pair is the complex conjugate of the lattice. -/
@[simp] lemma mem_lattice_star_iff {z : ℂ} : z ∈ (star L).lattice ↔ conj z ∈ L.lattice := by
  simp only [mem_lattice, star_ω₁, star_ω₂]
  refine exists₂_congr fun m n ↦ ⟨fun h ↦ by simp [← h], fun h ↦ ?_⟩
  rw [← Complex.conj_conj z, ← h]
  simp

variable {L} in
/-- If complex conjugation maps {name}`ω₁` and {name}`ω₂` into the lattice, it preserves the
lattice. -/
theorem conj_mem_lattice_of_conj_mem (h₁ : conj L.ω₁ ∈ L.lattice) (h₂ : conj L.ω₂ ∈ L.lattice)
    {z : ℂ} (hz : z ∈ L.lattice) : conj z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  simpa [← zsmul_eq_mul] using add_mem (zsmul_mem h₁ m) (zsmul_mem h₂ n)

/-- The lattice of the conjugate period pair has the same covolume: a conjugate basis spans the
same area with the opposite orientation. -/
@[simp] lemma covolume_lattice_star :
    ZLattice.covolume (star L).lattice = ZLattice.covolume L.lattice := by
  rw [covolume_lattice, covolume_lattice, ← abs_neg, ← Complex.conj_im, map_mul]
  simp

/-- Complex conjugation gives an equivalence {lean}`L.lattice ≃ (star L).lattice`. -/
def latticeStarEquiv : L.lattice ≃ (star L).lattice :=
  Complex.conjAe.toEquiv.subtypeEquiv fun z ↦ by simp [mem_lattice_star_iff]

@[simp]
theorem coe_latticeStarEquiv (l : L.lattice) :
    (L.latticeStarEquiv l : ℂ) = conj (l : ℂ) := by rfl

@[simp]
theorem coe_latticeStarEquiv_symm (l : (star L).lattice) :
    (L.latticeStarEquiv.symm l : ℂ) = conj (l : ℂ) := by rfl

/-- The lattice sums of the conjugate lattice are the conjugates of the lattice sums:
$`G_k(\operatorname{conj}(\Lambda)) = \operatorname{conj}(G_k(\Lambda))`. -/
@[simp] lemma G_star (n : ℕ) : (star L).G n = conj (L.G n) := by
  rw [G, G, ← L.latticeStarEquiv.tsum_eq, Complex.conj_tsum]
  simp

/-- The invariant {name}`g₂` of the conjugate lattice is the conjugate of {name}`g₂`. -/
@[simp] lemma g₂_star : (star L).g₂ = conj L.g₂ := by
  simp [g₂, G_star, map_ofNat]

/-- The invariant {name}`g₃` of the conjugate lattice is the conjugate of {name}`g₃`. -/
@[simp] lemma g₃_star : (star L).g₃ = conj L.g₃ := by
  simp [g₃, G_star, map_ofNat]

/-- The Weierstrass function of the conjugate lattice is conjugate to that of the lattice:
$`\wp_{\operatorname{conj}(\Lambda)}(\operatorname{conj}(z)) = \operatorname{conj}(\wp_\Lambda(z))`.
-/
@[simp] lemma weierstrassP_star (z : ℂ) : ℘[star L] (conj z) = conj (℘[L] z) := by
  rw [weierstrassP, weierstrassP, ← L.latticeStarEquiv.tsum_eq, Complex.conj_tsum]
  simp

/-- *{forward_lean}`℘` of a conjugation-stable lattice commutes with complex conjugation*:
$`\wp(\operatorname{conj}(z)) = \operatorname{conj}(\wp(z))`. -/
theorem weierstrassP_conj (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (z : ℂ) :
    ℘[L] (conj z) = conj (℘[L] z) := by
  have hstar : (star L).lattice = L.lattice := by
    ext w
    rw [mem_lattice_star_iff]
    exact ⟨fun hw ↦ by simpa using h _ hw, h w⟩
  rw [← weierstrassP_star, weierstrassP, weierstrassP, hstar]

/-- {forward_lean}`℘` commutes with complex conjugation as soon as conjugation maps {name}`ω₁` and
{name}`ω₂` into the lattice. -/
theorem weierstrassP_conj_of_conj_mem (h₁ : conj L.ω₁ ∈ L.lattice) (h₂ : conj L.ω₂ ∈ L.lattice)
    (z : ℂ) : ℘[L] (conj z) = conj (℘[L] z) :=
  L.weierstrassP_conj (fun _ ↦ conj_mem_lattice_of_conj_mem h₁ h₂) z

end PeriodPair
