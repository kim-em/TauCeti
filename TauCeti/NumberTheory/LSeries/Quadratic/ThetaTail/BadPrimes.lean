/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.Basic
public import TauCeti.NumberTheory.LSeries.Quadratic.TwistSelection
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LegendreTwist
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Primitive.LegendreTwist
import TauCeti.NumberTheory.LSeries.Quadratic.TailComparison
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.ZeroDetection

set_option doc.verso true

/-!
# Detecting primes with a zero of a quadratic twist

A prime $`d` in a residue class modulo $`q` with a twist zero can be detected by a large Jacobi
theta tail when $`d \equiv 7 (\operatorname{mod}(8))` and $`d` is coprime to $`q`. The tail uses the
primitive character inducing the original base character. The threshold is uniform over the
qualifying primes in the bad-prime set used for density and selection, without imposing conditions
on the entire class.

This follows the large-case argument in
[`New.exists_card_zero_quadTwist_le`][QuadraticTwist-679], used by the source's zero-density
theorem for quadratic twists, in
[grh/src/Lib/Analytic/QuadraticTwist.lean][QuadraticTwist] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]).

[QuadraticTwist]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[QuadraticTwist-679]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean#L679
-/

public section

open Filter DirichletCharacter
open scoped Nat

namespace TauCeti

/-- For $`\delta > 0` and all sufficiently large $`T`, a prime $`d` in the class {lean}`a` modulo
{lean}`q` with $`d \equiv 7 (\operatorname{mod}(8))`, coprime to {lean}`q`, and with
$`q \cdot d \le T^2` is detected if some quadratic twist has a zero at $`s` with
$`1/2 + 9\delta \le \operatorname{Re}(s)` and $`|\operatorname{Im}(s)| \le H`. Its Jacobi theta tail
exceeds $`T^{2\delta}` for the primitive character inducing a character modulo {lean}`q` and one of
the two parities. -/
theorem
    eventually_exists_rpow_lt_quadraticTwistGaussianThetaTailIntegral_of_mem_quadraticTwistBadPrimes
    {q : ℕ} [NeZero q] {a : ZMod q} (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ d ∈ quadraticTwistBadPrimes a (1 / 2 + 9 * δ) H,
      d % 8 = 7 → q.Coprime d → (q : ℝ) * d ≤ T ^ 2 →
        ∃ (χ : DirichletCharacter ℂ q) (j : Fin 2),
          T ^ (2 * δ) < quadraticTwistGaussianThetaTailIntegral j
            (fun n ↦ χ.primitiveCharacter n * (jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℂ)) T := by
  have h := Filter.eventually_all.mpr fun j : Fin 2 ↦
    eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral j H hδ
  filter_upwards [h] with T hT d hd hmod hcop hqd
  obtain ⟨_, hp, χ, s, hs, hH, hz⟩ := mem_quadraticTwistBadPrimes_iff.mp hd
  let : Fact d.Prime := ⟨hp⟩
  let : NeZero d := ⟨hp.ne_zero⟩
  let : NeZero (χ.conductor.lcm d) := ⟨Nat.lcm_ne_zero χ.conductor_ne_zero hp.ne_zero⟩
  let : NeZero (χ.conductor * d) := ⟨mul_ne_zero χ.conductor_ne_zero hp.ne_zero⟩
  have hodd : d ≠ 2 := by omega
  have hcop' := hcop.coprime_dvd_left χ.conductor_dvd_level
  have hψ := χ.primitiveCharacter.legendreTwist_ne_one d hodd hcop'
  have hn : χ.primitiveCharacter.mul (jacobiChar ℂ d) ≠ 1 := by
    intro he
    exact hψ (by rw [legendreTwist_eq_changeLevel_mul_jacobiChar, he, map_one])
  have hre : s.re ≠ 0 := by linarith
  have hz' : (χ.primitiveCharacter.legendreTwist d).LFunction s = 0 := by
    rw [← LFunction_mul_jacobiChar_eq_legendreTwist χ.primitiveCharacter hcop']
    exact (χ.LFunction_mul_primitiveCharacter_eq_zero_iff _ hre (.inl hn)).mp hz
  have hlevel : ((χ.conductor * d : ℕ) : ℝ) ≤ T ^ 2 := by
    rw [Nat.cast_mul]
    exact hqd.trans' (mul_le_mul_of_nonneg_right (by exact_mod_cast χ.conductor_le_level)
      (by positivity))
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, χ.primitiveCharacter.legendreTwist d (-1) = (-1) ^ j.val := by
    rcases (χ.primitiveCharacter.legendreTwist d).even_or_odd with heven | hodd'
    · exact ⟨0, by simpa [DirichletCharacter.Even] using heven⟩
    · exact ⟨1, by simpa [DirichletCharacter.Odd] using hodd'⟩
  have hj' := hT j (χ.primitiveCharacter_isPrimitive.legendreTwist hodd hcop')
    hψ hj hlevel hs hH hz'
  exact ⟨χ, j, (χ.primitiveCharacter.quadraticTwistGaussianThetaTailIntegral_legendreTwist
    hmod j T) ▸ hj'⟩

end TauCeti
