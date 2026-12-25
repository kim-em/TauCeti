/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.ArchimedeanCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The first minimum and the height of an orthogonal sum

Let $`V` and $`V'` be hermitian spaces with an adelic frame over a CM field $`E`, and $`V \oplus V'`
their orthogonal sum ({name}`TauCeti.FramedHermitianSpace.sum`). A nonzero lattice vector of either
summand, padded with zeros, is a lattice vector of $`V \oplus V'` of the same length, and a nonzero
lattice vector of $`V \oplus V'` has a nonzero component no longer than itself
({name}`TauCeti.FramedHermitianSpace.max_vectorLength_le_vectorLength_sum`). Hence the first minimum
of $`V \oplus V'`, truncated at one, is the smaller of the two first minima.

Since moving $`V \oplus V'` by $`\operatorname{diag}(g, g')` moves the summands by $`g` and $`g'`,
the height of the orthogonal sum at $`\operatorname{diag}(g, g')` is the larger of the two heights,
and so it is at most their product.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.firstMinimum_sum`:
  $`\lambda(V \oplus V') = \min(\lambda(V), \lambda(V'))`.
* {forward}`TauCeti.FramedHermitianSpace.height_sum`:
  $`ht_{V \oplus V'}(\operatorname{diag}(g, g')) = \max(ht_V(g), ht_{V'}(g'))`.
* {forward}`TauCeti.FramedHermitianSpace.height_sum_le_mul`:
  $`ht_{V \oplus V'}(\operatorname{diag}(g, g')) \le ht_V(g) \cdot ht_{V'}(g')`.

## Attribution

Ported from the source's first-minimum lemma for orthogonal sums of rows in
[src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean][FirstMinimumShortBases] and the source's
height lemma for orthogonal sums of spaces in [src/Lib/Weil/DualPair/KernelDecay.lean][KernelDecay]
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[FirstMinimumShortBases]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
[KernelDecay]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {s' : κ → ℤˣ} (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- *The first minimum of an orthogonal sum* is the smaller of the first minima of the two
summands, all truncated at one. -/
@[simp]
theorem firstMinimum_sum :
    (V.sum V').firstMinimum = min V.firstMinimum V'.firstMinimum := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine V.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_right V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hy, zero_mem _⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inl) h)
  · refine V'.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_left V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨zero_mem _, hy⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inr) h)
  · refine (V.sum V').le_firstMinimum_iff.2
      ⟨min_le_left _ _ |>.trans (firstMinimum_le_one _), fun y hy hy_ne ↦ ?_⟩
    obtain ⟨h_inl, h_inr⟩ := (mem_lattice_sum_iff V V').1 hy
    -- Some component of `y` is nonzero, and it is no longer than `y`.
    have h_le := max_vectorLength_le_vectorLength_sum V V' y
    by_cases h_ne : y ∘ Sum.inl = 0
    · have h_ne' : y ∘ Sum.inr ≠ 0 := fun h ↦
        hy_ne ((Equiv.sumArrowEquivProdArrow ι κ E).injective (Prod.ext h_ne h))
      exact (min_le_right _ _).trans ((V'.firstMinimum_le_vectorLength h_inr h_ne').trans
        ((le_max_right _ _).trans h_le))
    · exact (min_le_left _ _).trans ((V.firstMinimum_le_vectorLength h_inl h_ne).trans
        ((le_max_left _ _).trans h_le))

/-- *The height of an orthogonal sum* at a block-diagonal point $`\operatorname{diag}(p_1, p_2)` is
the larger of the heights of {lean}`p.1` in {lean}`V` and of {lean}`p.2` in $`V'`. -/
@[simp]
theorem height_sum (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' p) =
      max (V.height p.1) (V'.height p.2) := by
  obtain ⟨g, g'⟩ := p
  simp only [height_def, sum_smul, firstMinimum_sum]
  exact antitoneOn_inv_pos.map_min (firstMinimum_pos _) (firstMinimum_pos _)

/-- The height of an orthogonal sum at a block-diagonal point $`\operatorname{diag}(g, g')` is at
most the product of the heights of {lean}`g` in {lean}`V` and of $`g'` in $`V'`. -/
theorem height_sum_le_mul (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) ≤ V.height g * V'.height g' := by
  rw [height_sum]
  exact max_le (le_mul_of_one_le_right (height_pos _ _).le (one_le_height _ _))
    (le_mul_of_one_le_left (height_pos _ _).le (one_le_height _ _))

end TauCeti.FramedHermitianSpace
