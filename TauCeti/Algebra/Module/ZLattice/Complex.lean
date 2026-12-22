/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Algebra.Module.ZLattice.Scaling
public import TauCeti.Algebra.Module.ZLattice.ShortestPair
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Covolume
import scripts.DocRoles

set_option doc.verso true

/-!
# Lattices in the complex plane

A lattice $`L` in $`\mathbb{C}` is a discrete $`\mathbb{Z}`-submodule spanning $`\mathbb{C}` over
$`\mathbb{R}`, such as the period lattice of an elliptic function or the lattice of parabolic
translations of a cusp of a hyperbolic $`3`-manifold. For $`\mathbb{C}` with its Lebesgue measure,
the covolume of $`L` is computed from any of its $`\mathbb{Z}`-bases $`a, b` as
$`|\operatorname{Im}(\operatorname{conj}(a) \cdot b)|`, the area of the parallelogram they span
({forward}`ZLattice.covolume_eq_abs_im`); in particular it is computed from any shortest pair of
$`L` ({forward}`ZLattice.IsShortestPair.covolume_eq`), all of which are $`\mathbb{Z}`-bases since
the norm of $`\mathbb{C}` is strictly convex.

Multiplying a lattice by a nonzero complex number $`c`, a rotation followed by a homothety, changes
the normalization of a cusp but not the cusp: it carries the shortest pairs of $`L` onto those of
$`c \cdot L` ({forward}`ZLattice.isShortestPair_complex_smul_iff`), so lengths scale by $`\|c\|`,
and it multiplies the covolume by $`\|c\|^2` ({forward}`ZLattice.covolume_complex_smul`). The
rescaled lattice is again a discrete lattice by the scaling instances of
{module}`TauCeti.Algebra.Module.ZLattice.Scaling`.

For lattices $`L`, $`L'` and $`a \in \mathbb{C}`, multiplication by $`a` is an *isogeny of degree
$`N`* from $`L` to $`L'` ({forward}`ZLattice.IsIsogeny`) if $`a L \subseteq L'` and
$`|a|^2 \operatorname{covolume}(L) = N \operatorname{covolume}(L')`. Every $`a` with
$`a L \subseteq L'` is an isogeny, of degree the index $`[L' : a L]`
({forward}`ZLattice.isIsogeny_relIndex`, {forward}`ZLattice.IsIsogeny.degree_eq_relIndex`); for
$`a = 0` both are $`0`, as $`0` has infinite index in $`L'`. Degrees multiply under composition
({forward}`ZLattice.IsIsogeny.mul`), and multiplication by an integer $`n` has degree $`n^2`
({forward}`ZLattice.isIsogeny_intCast`).

## Main results

* {forward}`ZLattice.covolume_eq_abs_im`: the covolume of a lattice in $`\mathbb{C}` with
  $`\mathbb{Z}`-basis $`a, b` is $`|\operatorname{Im}(\operatorname{conj}(a) \cdot b)|`.
* {forward}`ZLattice.IsShortestPair.covolume_eq`: the same for the vectors of a shortest pair.
* {forward}`ZLattice.isShortestPair_complex_smul_iff`: shortest pairs are invariant under complex
  rescaling.
* {forward}`ZLattice.covolume_complex_smul`: complex rescaling by $`c` multiplies the covolume by
  $`\|c\|^2`.
* {forward}`ZLattice.IsIsogeny`: multiplication by $`a` is an isogeny of degree $`N`.
* {forward}`ZLattice.isIsogeny_relIndex`, {forward}`ZLattice.IsIsogeny.degree_eq_relIndex`: the
  degree of an isogeny by $`a` is the index $`[L' : a L]`.

## Provenance

{forward}`ZLattice.IsIsogeny` and {forward}`ZLattice.exists_isIsogeny` are adapted from grh-lean's
isogeny predicate for period pairs ([PeriodPair.IsIsogeny][Basic-86]) and its existence lemma for
multipliers into lattices ([New.exists\_isIsogeny\_of\_mul\_mem\_lattice][Basic-170]) (file
[src/Lib/CM/Sigma/Basic.lean][Basic]) in grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC). There they are attached to
period pairs, with the area
$`|\operatorname{Im}(\operatorname{conj}(\omega_1) \omega_2)|`; here they are attached to lattices,
with the area their covolume. The identification of the degree of an isogeny with an index, and the
composition of isogenies, are new here.

## References

* C. Adams, M. Hildebrand and J. Weeks, _Hyperbolic invariants of knots and links_, Trans. Amer.
  Math. Soc. 326 (1991), §2 (cusp lattices, their shortest translations and cusp volumes).
* J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, GTM 151, Springer,
  1994, II.1 (isogenies of complex tori).

[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean
[Basic-86]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean#L86
[Basic-170]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Sigma/Basic.lean#L170
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Module Submodule ComplexConjugate
open scoped Pointwise

namespace ZLattice

/-- *The covolume of a lattice in $`\mathbb{C}`.* For a $`\mathbb{Z}`-basis $`a, b` of a lattice
{lean}`L` in $`\mathbb{C}`, the covolume of {lean}`L` for the Lebesgue measure is
$`|\operatorname{Im}(\operatorname{conj}(a) \cdot b)|`, the area of the parallelogram spanned by
$`a` and {lean}`b`. -/
theorem covolume_eq_abs_im (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L) : covolume L = |(conj (b 0 : ℂ) * b 1).im| := by
  -- The Gram determinant of `a, b` is `‖a‖² ‖b‖² - (Re (conj a * b))² = (Im (conj a * b))²`.
  have hgram : (Matrix.gram ℝ fun i ↦ (b i : ℂ)).det = (conj (b 0 : ℂ) * b 1).im ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram, Matrix.of_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [← Real.sqrt_sq_eq_abs, ← hgram, ← covolume_sq_eq_det_gram L b,
    Real.sqrt_sq (covolume_pos L _).le]

variable {L : Submodule ℤ ℂ} {v w : ℂ}

/-- The covolume of a lattice in $`\mathbb{C}` is
$`|\operatorname{Im}(\operatorname{conj}(v) \cdot w)|` for every shortest pair $`v, w`. -/
theorem IsShortestPair.covolume_eq [DiscreteTopology L] [IsZLattice ℝ L]
    (h : IsShortestPair L v w) : covolume L = |(conj v * w).im| := by
  simpa using covolume_eq_abs_im L (h.basis Complex.finrank_real_complex)

/-- *Shortest pairs are invariant under complex rescaling.* For $`c \ne 0`, the shortest pairs of
$`c \cdot L` are the pairs $`c \cdot v, c \cdot w` for the shortest pairs $`v, w` of {lean}`L`. -/
theorem isShortestPair_complex_smul_iff {c : ℂ} (hc : c ≠ 0) :
    IsShortestPair (c • L) (c * v) (c * w) ↔ IsShortestPair L v w := by
  -- `c • L` is the image of `L` under `z ↦ c * z` (`Submodule.pointwise_smul_def`).
  rw [pointwise_smul_def]
  exact isShortestPair_map_iff (f := LinearMap.mulLeft ℝ c) (norm_pos_iff.2 hc) fun x ↦ norm_mul c x

/-- *Complex rescaling multiplies the covolume by $`\|c\|^2`.* -/
theorem covolume_complex_smul [DiscreteTopology L] [IsZLattice ℝ L] (c : ℂ) [NeZero c] :
    covolume (c • L) = ‖c‖ ^ 2 * covolume L := by
  obtain ⟨v, w, h⟩ := exists_isShortestPair L (by simp [Complex.finrank_real_complex])
  have hc : conj (c * v) * (c * w) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (conj v * w) := by
    rw [map_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [((isShortestPair_complex_smul_iff (NeZero.ne c)).2 h).covolume_eq, h.covolume_eq, hc,
    Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (by positivity)]

/-! # Isogenies -/

/-- Multiplication by $`a \in \mathbb{C}` is an *isogeny of degree {lean}`N`* from the lattice
{lean}`L` to the lattice {lean}`L'` if $`a L \subseteq L'` and
$`|a|^2 \operatorname{covolume}(L) = N \operatorname{covolume}(L')`. The degree is the index
$`[L' : a L]` ({forward}`ZLattice.IsIsogeny.degree_eq_relIndex`). -/
structure IsIsogeny (L L' : Submodule ℤ ℂ) (a : ℂ) (N : ℕ) : Prop where
  /-- Multiplication by {lean}`a` maps {lean}`L` into {lean}`L'`. -/
  smul_le : a • L ≤ L'
  /-- The covolumes are related by
  $`|a|^2 \operatorname{covolume}(L) = N \operatorname{covolume}(L')`. -/
  norm_sq_mul_covolume : ‖a‖ ^ 2 * covolume L = N * covolume L'

variable {L' L'' : Submodule ℤ ℂ} {a b : ℂ} {N N' : ℕ}

/-- Unbundled form of {name}`ZLattice.IsIsogeny`. -/
theorem isIsogeny_iff :
    IsIsogeny L L' a N ↔ a • L ≤ L' ∧ ‖a‖ ^ 2 * covolume L = N * covolume L' :=
  ⟨fun h ↦ ⟨h.smul_le, h.norm_sq_mul_covolume⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An isogeny by {lean}`a` maps each $`l \in L` to $`a \cdot l \in L'`. -/
theorem IsIsogeny.mul_mem (h : IsIsogeny L L' a N) {l : ℂ} (hl : l ∈ L) : a * l ∈ L' :=
  h.smul_le (smul_mem_pointwise_smul l a L hl)

/-- The continuous linear map of a scalar isogeny sends source periods to target periods. -/
theorem IsIsogeny.mapsTo_lsmul (h : IsIsogeny L L' a N) :
    Set.MapsTo (ContinuousLinearMap.lsmul ℂ ℂ a : ℂ →L[ℂ] ℂ) L L' := by
  intro z hz
  rw [ContinuousLinearMap.lsmul_apply]
  exact h.mul_mem hz

variable [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] [IsZLattice ℝ L']

/-- The zero submodule {lean}`(0 : ℂ) • M` has index $`0`, that is infinite index, in a lattice
{lean}`L'`. -/
private theorem relIndex_zero_smul (M : Submodule ℤ ℂ) :
    ((0 : ℂ) • M).toAddSubgroup.relIndex L'.toAddSubgroup = 0 := by
  have : Nontrivial L' := Module.nontrivial_of_finrank_pos (R := ℤ) (by
    rw [ZLattice.rank ℝ L', Complex.finrank_real_complex]
    norm_num)
  have : Infinite L' := Module.Free.infinite ℤ L'
  have h0 : (0 : ℂ) • M = ⊥ := by
    ext
    simp
  simp [h0, Nat.card_eq_zero_of_infinite]

variable (L) in
/-- *A multiplier into a lattice is an isogeny of degree the index*: if $`a L \subseteq L'`, then
$`|a|^2 \operatorname{covolume}(L) = [L' : a L] \operatorname{covolume}(L')`. For $`a = 0` both
sides are $`0`. -/
theorem isIsogeny_relIndex (h : a • L ≤ L') :
    IsIsogeny L L' a ((a • L).toAddSubgroup.relIndex L'.toAddSubgroup) := by
  refine ⟨h, ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [relIndex_zero_smul, norm_zero]
    simp
  have : NeZero a := ⟨ha⟩
  rw [← covolume_complex_smul, ← covolume_div_covolume_eq_relIndex' _ _ h]
  exact (div_mul_cancel₀ _ (covolume_pos L').ne').symm

variable (L) in
/-- If multiplication by {lean}`a` maps {lean}`L` into {lean}`L'`, it is an isogeny of some degree.
-/
theorem exists_isIsogeny (h : a • L ≤ L') : ∃ N : ℕ, IsIsogeny L L' a N :=
  ⟨_, isIsogeny_relIndex L h⟩

/-- The degree of an isogeny by {lean}`a` is the index $`[L' : a L]`. -/
theorem IsIsogeny.degree_eq_relIndex (hN : IsIsogeny L L' a N) :
    N = (a • L).toAddSubgroup.relIndex L'.toAddSubgroup := by
  have h₂ := (isIsogeny_relIndex L hN.smul_le).norm_sq_mul_covolume
  rw [hN.norm_sq_mul_covolume] at h₂
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (covolume_pos L').ne' h₂)

variable (L) in
omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Multiplication by $`1` is an isogeny of degree $`1` from a lattice to itself. -/
theorem isIsogeny_one : IsIsogeny L L 1 1 := ⟨by simp, by simp⟩

variable (L) in
omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- Multiplication by an integer {lean}`n` is an isogeny of degree $`n^2` from a lattice to itself.
-/
theorem isIsogeny_intCast (n : ℤ) : IsIsogeny L L n (n.natAbs ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩
    simpa [zsmul_eq_mul] using L.smul_mem n hl
  · rw [Complex.norm_intCast, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs]

omit [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] [IsZLattice ℝ L'] in
/-- *Composition of isogenies*: degrees multiply. -/
theorem IsIsogeny.mul (h₁ : IsIsogeny L L' a N) (h₂ : IsIsogeny L' L'' b N') :
    IsIsogeny L L'' (b * a) (N' * N) := by
  refine ⟨?_, ?_⟩
  · rw [mul_smul]
    refine le_trans ?_ h₂.smul_le
    rw [pointwise_smul_def, pointwise_smul_def]
    exact map_mono h₁.smul_le
  · rw [norm_mul, mul_pow, mul_assoc, h₁.norm_sq_mul_covolume, mul_left_comm,
      h₂.norm_sq_mul_covolume]
    push_cast
    ring

end ZLattice
