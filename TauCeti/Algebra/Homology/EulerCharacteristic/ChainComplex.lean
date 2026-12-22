/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import scripts.DocRoles

set_option doc.verso true

/-!
# Euler--Poincaré for chain complexes of vector spaces indexed by $`\mathbb{N}`

A chain complex $`K` indexed by $`\mathbb{N}`, with differentials $`K_{n+1} \longrightarrow K_n`, is
the shape of singular and cellular chains. When its terms are finite-dimensional vector spaces,
rank--nullity for each differential, applied to the boundaries
$`B_n = im (K_{n+1} \longrightarrow K_n)`, gives

```
dim Kₙ = dim Hₙ(K) + dim Bₙ + dim Bₙ₋₁,
```

({forward}`ChainComplex.finrank_X_zero`, {forward}`ChainComplex.finrank_X_succ`, and
{forward}`ChainComplex.finrank_X` in every degree at once), and the alternating sum of these
identities telescopes: up to degree $`n` the alternating sums of the dimensions of the terms and of
the homology differ by $`(-1)^n \dim B_n`
({forward}`ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology_add`). If the differential
$`K_{n+1} \longrightarrow K_n` vanishes, the last boundary term $`\dim B_n` vanishes, so the
alternating sums of the dimensions of the terms and of the homology agree up to degree $`n`
({forward}`ChainComplex.sum_range_finrank_X_eq_sum_range_finrank_homology`). The terms in degrees
above $`n + 1` play no role.

These identities need no division ring: over a ring with rank--nullity and the strong rank
condition, such as $`\mathbb{Z}`, they hold for the ranks of finitely generated terms, since the
cycles of a finitely generated term have finite rank even when they are not finitely generated.

For a complex of finite-dimensional vector spaces that vanishes in all large degrees this is the
equality of Mathlib's term and homology Euler characteristics
({forward}`ChainComplex.eulerChar_eq_homologyEulerChar`). Both sides are {name}`finsum`s, and the
vanishing hypothesis is what makes them honest finite sums. The same equality for bounded cochain
complexes indexed by $`\mathbb{Z}` with terms in {name}`FGModuleCat` over $`k` is
{name}`HomologicalComplex.eulerChar_forgetFG_eq_homologyEulerChar`; here the complex stays in
{name}`ModuleCat` over $`k` with the homological indexing by $`\mathbb{N}`, and
finite-dimensionality of its terms is a hypothesis.

Rank--nullity in each degree also controls a chain map $`f : K \longrightarrow L` that is injective
in every degree and bijective in every degree except $`m + 1`, where
$`\dim L_{m+1} = \dim K_{m+1} + 1`: either $`\dim H_{m+1}` goes up by one, or $`\dim H_m` goes down
by one, and no other homology dimension changes
({forward}`ChainComplex.finrank_homology_eq_add_one_or_add_one_eq`). For simplicial chain complexes
this is the dichotomy of positive and negative simplices. The proof uses that the homology dimension
in degree $`q` does not change when $`f` is bijective in degree $`q`, surjective in degree $`q + 1`
and injective in degree $`q - 1`
({name}`ChainComplex.finrank_homology_eq_of_surjective_of_injective`, in
{module}`TauCeti.Algebra.Homology.ModuleCat.QuasiIso`).

Over any ring, both Euler characteristics of a complex indexed by $`\mathbb{N}` unfold to the
alternating sums $`\sum_i (-1)^i \cdot \operatorname{finrank}`
({forward}`ChainComplex.eulerChar_eq_finsum_finrank` and
{forward}`ChainComplex.homologyEulerChar_eq_finsum_finrank`).

The telescoping rests on the description of the homology of one short complex
$`X_1 \longrightarrow X_2 \longrightarrow X_3` of modules as the kernel of the second map modulo the
range of the first: over a division ring its dimension is $`\dim \ker g - \dim \operatorname{im} f`
({name}`CategoryTheory.ShortComplex.finrank_homology_add_finrank_range_f`). The same description
shows that over a noetherian ring the homology is finitely generated when $`X_2` is
({name}`CategoryTheory.ShortComplex.finite_homology`).

## References

* Charles A. Weibel, _An Introduction to Homological Algebra_, Sections 1.1 and 1.3.
-/

public section

open CategoryTheory Limits Module

universe u v

namespace ChainComplex

section Ring

variable {R : Type u} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- For a chain complex indexed by $`\mathbb{N}`, Mathlib's Euler characteristic of the terms is the
alternating sum $`\sum_i (-1)^i \cdot \operatorname{finrank}(R, K_i)`. -/
theorem eulerChar_eq_finsum_finrank :
    K.eulerChar = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R (K.X i) := by
  simp only [HomologicalComplex.eulerChar, GradedObject.eulerChar,
    ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- For a chain complex indexed by $`\mathbb{N}`, Mathlib's Euler characteristic of the homology is
the alternating sum $`\sum_i (-1)^i \cdot \operatorname{finrank}(R, H_i(K))`. -/
theorem homologyEulerChar_eq_finsum_finrank :
    K.homologyEulerChar = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * finrank R (K.homology i) := by
  simp only [HomologicalComplex.homologyEulerChar, GradedObject.eulerChar,
    ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

end Ring

section RankNullity

variable {k : Type u} [Ring k] [StrongRankCondition k] [HasRankNullity.{v} k]
  (K : ChainComplex (ModuleCat.{v} k) ℕ)

/-- In degree $`0`, every element is a cycle, so
$`\operatorname{rank} K_0 = \operatorname{rank} H_0(K) + \operatorname{rank} im (K_1 \longrightarrow K_0)`.
-/
theorem finrank_X_zero [Module.Finite k (K.X 0)] :
    finrank k (K.X 0) = finrank k (K.homology 0) + finrank k (LinearMap.range (K.d 1 0).hom) := by
  have h := K.finrank_X_eq_finrank_range_add_finrank_homology_add (i := 1) (ChainComplex.prev ℕ 0)
    ChainComplex.next_nat_zero
  -- `simp` cannot rewrite the submodule inside `finrank`, as the instances depend on it.
  rw [K.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot] at h
  omega

/-- In degree $`n + 1`, rank--nullity for $`K_{n+1} \longrightarrow K_n` gives
$`\operatorname{rank} K_{n+1} = \operatorname{rank} H_{n+1}(K) + \operatorname{rank} im (K_{n+2} \longrightarrow K_{n+1}) + \operatorname{rank} im (K_{n+1} \longrightarrow K_n)`.
-/
theorem finrank_X_succ (n : ℕ) [Module.Finite k (K.X (n + 1))] :
    finrank k (K.X (n + 1)) = finrank k (K.homology (n + 1)) +
      finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
        finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  rw [K.finrank_X_eq_finrank_range_add_finrank_homology_add (i := n + 2) (ChainComplex.prev ℕ _)
    (ChainComplex.next_nat_succ n), add_comm (finrank k (LinearMap.range _))]

/-- In every degree {lean}`n`, rank--nullity gives
$`\operatorname{rank} K_n = \operatorname{rank} H_n(K) + \operatorname{rank} im (K_{n+1} \longrightarrow K_n) + \operatorname{rank} im (K_n \longrightarrow K_{n-1})`,
where in degree $`0` the last differential is {lean}`K.d 0 0 = 0`. This is
{name}`ChainComplex.finrank_X_zero` and {name}`ChainComplex.finrank_X_succ` in one formula. -/
theorem finrank_X (n : ℕ) [Module.Finite k (K.X n)] :
    finrank k (K.X n) = finrank k (K.homology n) +
      finrank k (LinearMap.range (K.d (n + 1) n).hom) +
        finrank k (LinearMap.range (K.d n (n - 1)).hom) := by
  cases n with
  | zero =>
    rw [K.finrank_X_zero, Nat.zero_sub, K.shape 0 0 (by simp), ModuleCat.hom_zero,
      LinearMap.range_zero, finrank_bot, add_zero]
  | succ n =>
    rw [Nat.add_sub_cancel]
    exact K.finrank_X_succ n

/-- If the terms of {lean}`K` through degree {lean}`n` are finitely generated, the alternating sums
up to degree {lean}`n` of the ranks of the terms and of the homology of {lean}`K` differ by the rank
of the boundaries $`im (K_{n+1} \longrightarrow K_n)` in degree {lean}`n`, with sign $`(-1)^n`. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology_add (n : ℕ)
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) +
        (-1 : ℤ) ^ n * finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  induction n with
  | zero =>
    let _ := hfinite 0 le_rfl
    simp [K.finrank_X_zero]
  | succ n ih =>
    let _ := hfinite (n + 1) le_rfl
    rw [Finset.sum_range_succ, ih (fun i hi ↦ hfinite i (hi.trans n.le_succ)),
      Finset.sum_range_succ _ (n + 1), K.finrank_X_succ n]
    push_cast
    ring

/-- *Euler--Poincaré for a chain complex of modules indexed by $`\mathbb{N}`.* If the terms of
{lean}`K` through degree {lean}`n` are finitely generated and the differential
$`K_{n+1} \longrightarrow K_n` vanishes, then the alternating sums up to degree {lean}`n` of the
ranks of the terms and of the homology of {lean}`K` agree. -/
theorem sum_range_finrank_X_eq_sum_range_finrank_homology {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d (n + 1) n = 0) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.X i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * finrank k (K.homology i) := by
  rw [K.sum_range_finrank_X_eq_sum_range_finrank_homology_add n hfinite, hn, ModuleCat.hom_zero,
    LinearMap.range_zero, finrank_bot]
  simp

end RankNullity

variable {k : Type u} [DivisionRing k] (K : ChainComplex (ModuleCat.{v} k) ℕ)

/-- *Euler--Poincaré for a bounded chain complex of vector spaces.* For a chain complex of
finite-dimensional vector spaces indexed by $`\mathbb{N}` whose terms vanish in all large degrees,
Mathlib's Euler characteristic of the terms equals that of the homology. -/
theorem eulerChar_eq_homologyEulerChar [∀ n, Module.Finite k (K.X n)]
    (hK : ∀ᶠ n in Filter.atTop, IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hK
  exact K.eulerChar_eq_homologyEulerChar_of_finset (Finset.range (n + 1))
    (fun i hi ↦ hn i (by simp at hi; omega)) (fun _ _ ↦ inferInstance)

variable {K} in
/-- *Positive and negative cells.* Let $`f : K \longrightarrow L` be a map of chain complexes of
finite-dimensional vector spaces, injective in every degree and surjective in every degree except
$`m + 1`, where the dimension goes up by one. Then either $`\dim H_{m+1}` goes up by one, or
$`\dim H_m` goes down by one, and no other homology dimension changes. -/
theorem finrank_homology_eq_add_one_or_add_one_eq [∀ n, Module.Finite k (K.X n)]
    {L : ChainComplex (ModuleCat.{v} k) ℕ} (f : K ⟶ L) {m : ℕ}
    (hinj : ∀ n, Function.Injective (f.f n).hom)
    (hsurj : ∀ n ≠ m + 1, Function.Surjective (f.f n).hom)
    (hX : finrank k (L.X (m + 1)) = finrank k (K.X (m + 1)) + 1) :
    (finrank k (L.homology (m + 1)) = finrank k (K.homology (m + 1)) + 1 ∧
        ∀ q ≠ m + 1, finrank k (L.homology q) = finrank k (K.homology q)) ∨
      (finrank k (L.homology m) + 1 = finrank k (K.homology m) ∧
        ∀ q ≠ m, finrank k (L.homology q) = finrank k (K.homology q)) := by
  have hfin : ∀ n, Module.Finite k (L.X n) := fun n ↦ by
    by_cases hn : n = m + 1
    · subst hn
      exact Module.finite_of_finrank_pos (by omega)
    · exact Module.Finite.of_surjective _ (hsurj n hn)
  have hdim : ∀ n ≠ m + 1, finrank k (L.X n) = finrank k (K.X n) := fun n hn ↦
    (LinearEquiv.ofBijective (f.f n).hom ⟨hinj n, hsurj n hn⟩).finrank_eq.symm
  have hA : ∀ i j, i ≠ m + 1 → finrank k (LinearMap.range (L.d i j).hom) =
      finrank k (LinearMap.range (K.d i j).hom) := fun i j hi ↦
    HomologicalComplex.finrank_range_d_eq_of_surjective_of_injective f (hsurj i hi) (hinj j)
  have hq : ∀ q, q ≠ m → q ≠ m + 1 → finrank k (L.homology q) = finrank k (K.homology q) :=
    fun q _ h₂ ↦ finrank_homology_eq_of_surjective_of_injective f
      (hsurj (q + 1) (by omega)) (hsurj q h₂) (hinj q) (hinj (q - 1))
  -- The rank of `L_{m+1} ⟶ L_m` exceeds that of `K_{m+1} ⟶ K_m` by `0` or `1`.
  have hB₁ := HomologicalComplex.finrank_range_d_le_finrank_range_d_of_injective f (i := m + 1)
    (hinj m)
  have hB₂ := HomologicalComplex.finrank_range_d_le_finrank_range_d_add_one f (j := m)
    (hinj (m + 1)) hX
  have hLm := L.finrank_X m
  have hKm := K.finrank_X m
  have hLm₁ := L.finrank_X_succ m
  have hKm₁ := K.finrank_X_succ m
  have := hdim m (by omega)
  have := hA m (m - 1) (by omega)
  have := hA (m + 2) (m + 1) (by omega)
  rcases Nat.le_succ_iff.1 hB₂ with h | h
  · left
    refine ⟨by omega, fun q hq₁ ↦ ?_⟩
    by_cases hqm : q = m
    · subst hqm
      omega
    · exact hq q hqm hq₁
  · right
    refine ⟨by omega, fun q hq₁ ↦ ?_⟩
    by_cases hqm : q = m + 1
    · subst hqm
      omega
    · exact hq q hq₁ hqm

end ChainComplex
