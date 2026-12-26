/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.OrbitChar
import scripts.DocRoles

set_option doc.verso true

/-!
# Analyticity of the orbit characters of a pro-$`p` group

Let $`A` be a pro-$`p` group and $`\chi`, a monoid homomorphism from $`A` to $`R`, a continuous
character with values in a complete ultrametric normed $`\mathbb{Z}_p`-algebra $`R` that is also a
normed $`\mathbb{Q}_p`-module. The orbit character $`z \mapsto \chi(a^z)`
({name}`TauCeti.IsProP.orbitChar`) is the Mahler series $`(1 + t)^z` with $`t = \chi(a) - 1`. When
$`\|t\| < r_h = p^{-1 / ((p - 1) p^h)}`, Amice's expansion of $`(1 + t)^z` shows that the orbit
character is analytic on every disc $`a + p^h \mathbb{Z}_p`: it is the evaluation of a coefficient
vector of norm one in the analytic stage $`\operatorname{LA}_h(R)`. By continuity of $`\chi`, this
holds at every level for all $`a` close enough to $`1`.

This is analyticity along each one-parameter subgroup $`z \mapsto a^z`, not analyticity of $`\chi`
on a chart of $`A`.

## Main results

* {forward}`TauCeti.IsProP.eval_addCharExpansion_eq_orbitChar`: if $`\|\chi(a) - 1\| < r_h`, the
  orbit character is the evaluation of the Amice expansion of $`(1 + (\chi(a) - 1))^z` at level
  $`h`.
* {forward}`TauCeti.IsProP.exists_eval_eq_orbitChar_of_norm_sub_one_lt`: in that case the orbit
  character is the evaluation of a coefficient vector of norm one.
* {forward}`TauCeti.IsProP.eventually_exists_eval_eq_orbitChar`: for $`a` close enough to $`1`, the
  orbit character is analytic at every level.

## References

* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964).
* F. Andreatta, A. Iovita, V. Pilloni, _The adic, cuspidal, Hilbert eigenvarieties_, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
-/

public section

open Filter Topology

namespace TauCeti.IsProP

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]
  {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- *Analyticity of an orbit character.* If $`\|\chi(a) - 1\| < r_h`, the orbit character
$`z \mapsto \chi(a^z)` of a continuous character {lean}`χ` of a pro-{lean}`p` group is analytic on
the discs $`a + p^h \mathbb{Z}_p` of level {lean}`h`: it is the evaluation of the expansion in
$`\operatorname{LA}_h(R)` of the character $`(1 + t)^z`, $`t = \chi(a) - 1`. -/
theorem eval_addCharExpansion_eq_orbitChar (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ)
    (a : A) {h : ℕ} (ha : ‖χ a - 1‖ < amiceRadius p h) :
    ⇑(AnalyticStage.eval S (AnalyticStage.addCharExpansion p h _ ha)) = hA.orbitChar χ a := by
  rw [AnalyticStage.eval_addCharExpansion S ha (hA.tendsto_apply_sub_one_pow hχ a)]
  exact congrArg DFunLike.coe (hA.orbitChar_eq_addChar_of_value_at_one hχ a _).symm

variable [NormOneClass R]

/-- If $`\|\chi(a) - 1\| < r_h`, the orbit character $`z \mapsto \chi(a^z)` is the evaluation of a
coefficient vector of norm one in $`\operatorname{LA}_h(R)`. -/
theorem exists_eval_eq_orbitChar_of_norm_sub_one_lt (hA : IsProP p A) {χ : A →* R}
    (hχ : Continuous χ) (a : A) {h : ℕ} (ha : ‖χ a - 1‖ < amiceRadius p h) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = hA.orbitChar χ a :=
  ⟨_, AnalyticStage.norm_addCharExpansion ha, hA.eval_addCharExpansion_eq_orbitChar S hχ a ha⟩

/-- *Eventual analyticity of the orbit characters of a continuous character.* For a continuous
character {lean}`χ` of a pro-{lean}`p` group with values in a complete ultrametric normed
$`\mathbb{Q}_p`-algebra {lean}`R`, every $`a` close enough to $`1` has an orbit character
$`z \mapsto \chi(a^z)` analytic on $`\mathbb{Z}_p` at every level $`h`: it is the evaluation of a
coefficient vector of norm one in $`\operatorname{LA}_h(R)`. -/
theorem eventually_exists_eval_eq_orbitChar (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ) :
    ∀ᶠ a in 𝓝 (1 : A),
      ∀ h, ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = hA.orbitChar χ a := by
  -- Near `1` the values of `χ` are within `r_0 ≤ r_h` of `1`.
  have hV : ∀ᶠ a in 𝓝 (1 : A), ‖χ a - 1‖ < amiceRadius p 0 :=
    (continuous_norm.comp (hχ.sub continuous_const)).continuousAt.eventually_lt continuousAt_const
      (by simpa using amiceRadius_pos 0)
  filter_upwards [hV] with a ha h
  exact hA.exists_eval_eq_orbitChar_of_norm_sub_one_lt S hχ a
    (ha.trans_le (strictMono_amiceRadius.monotone (Nat.zero_le h)))

end TauCeti.IsProP
