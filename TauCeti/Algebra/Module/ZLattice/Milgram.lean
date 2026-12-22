/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.LinearAlgebra.IntegralLattice.TwoElementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Even lattices of level dividing two

Let $`L` be an even lattice in a real inner product space $`E`, and suppose that its level divides
$`2`, that is, $`\|x\|^2` is an integer for every $`x` in the dual lattice $`L^\vee`. Then the
dimension $`n = \operatorname{finrank}(\mathbb{R}, E)` is divisible by $`4`. Equivalently, writing
$`n = 2k`, the weight $`k` of the theta series of $`L` is even. If $`E` is finite-dimensional, then
the hypothesis on the level forces $`L` to span $`E`, since a lattice that does not span has level
$`0` ({name}`ZLattice.level_eq_zero_of_span_ne_top`), so $`L` is a full lattice of rank $`n`. If
$`E` is infinite-dimensional, then $`\operatorname{finrank}(\mathbb{R}, E) = 0` and the statement is
trivial, although an even lattice of level $`1` such as an orthogonal sum of infinitely many copies
of $`E_8` in $`\mathcal{l}^2` has infinite rank.

This is a consequence of Milgram's theorem. The half-norm discriminant form
$`q_L(x + L) = \|x\|^2 / 2 \bmod \mathbb{Z}` takes values in $`\tfrac{1}{2}\mathbb{Z}/\mathbb{Z}`,
so every term $`e(q_L(\gamma)) = \pm1` of the Gauss sum
$`\sum_{\gamma \in A_L} e(q_L(\gamma)) = \sqrt{|}A_L| \cdot e(n/8)` is real, and $`e(n/8)` must be
$`\pm1`. The proof reads the statement off the rational model {name}`ZLattice.ratModel` of $`L`,
where Milgram's theorem is
{name}`TauCeti.IntegralLattice.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg`.

The parity of the weight is what matters for modular forms. The central element $`-I` of
$`\operatorname{SL}(2, \mathbb{Z})` acts in weight $`k` by $`(-1)^k`
({name (scope := "Mathlib.NumberTheory.ModularForms.SlashActions")}`ModularForm.slash_neg_one`), and
it lies in the principal congruence subgroup $`\Gamma(N)` exactly when $`N \mid 2`. So $`-I` fixes
the theta series of the cosets of $`L` in $`L^\vee` when the level divides $`2`. The examples are
$`D_4`, of level $`2` and rank $`4`, and $`\sqrt{2} \cdot E_8`, of level $`2` and rank $`8`. Neither
hypothesis can be dropped: the lattice $`\sqrt{2} \cdot \mathbb{Z}^2` is even of level $`4` and rank
$`2`, and the odd lattice $`\mathbb{Z} \subseteq \mathbb{R}` has level $`2` and rank $`1`.

## Main statements

* {forward}`ZLattice.IsEven.four_dvd_finrank_of_level_dvd_two`: for an even lattice of level
  dividing $`2`, the dimension $`\operatorname{finrank}(\mathbb{R}, E)` is divisible by $`4`.
* {forward}`ZLattice.IsEven.even_of_level_dvd_two`: if moreover
  $`\operatorname{finrank}(\mathbb{R}, E) = 2k`, then $`k` is even.

## References

* J. Milnor and D. Husemoller, _Symmetric Bilinear Forms_, Appendix 4.
* W. Ebeling, _Lattices and Codes_, 3rd ed., Chapter 3.
-/

public section

open Module

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

/-- *An even lattice of level dividing $`2` lives in dimension divisible by $`4`*: for an even
lattice {lean}`L` with {lean}`level L ∣ 2`, the dimension {lean}`finrank ℝ E` is divisible by $`4`.
In finite dimension {lean}`L` is then a full lattice, so this is its rank. -/
theorem IsEven.four_dvd_finrank_of_level_dvd_two (hL : IsEven L) (h2 : level L ∣ 2) :
    4 ∣ finrank ℝ E := by
  have := hL.discreteTopology
  by_cases hfd : FiniteDimensional ℝ E
  · have : IsZLattice ℝ L := ⟨by
      by_contra h
      exact two_ne_zero (zero_dvd_iff.mp (level_eq_zero_of_span_ne_top h ▸ h2))⟩
    have h := (ratModel hL.isIntegral).four_dvd_finrank_of_level_dvd_two
      ((isEven_ratModel_iff hL.isIntegral).mpr hL) (by rwa [level_ratModel])
      (isPosDef_ratModel hL.isIntegral)
    rwa [← (ratModel hL.isIntegral).finrank_carrier, finrank_ratModel] at h
  · rw [finrank_of_not_finite hfd]
    exact dvd_zero _

/-- *The weight of an even lattice of level dividing $`2` is even*: if the dimension
{lean}`finrank ℝ E` is $`2k`, then {lean}`k` is even. -/
theorem IsEven.even_of_level_dvd_two (hL : IsEven L) (h2 : level L ∣ 2) {k : ℕ}
    (hk : finrank ℝ E = 2 * k) : Even k := by
  obtain ⟨m, hm⟩ := hL.four_dvd_finrank_of_level_dvd_two h2
  exact ⟨m, by omega⟩

end ZLattice
