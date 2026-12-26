/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.DyadicUnits
public import TauCeti.Topology.Algebra.Group.Profinite.Index.Tower
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Topology.Algebra.Group.Profinite.Lagrange
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Order
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# Supernatural indices of the closed subgroups of $`\mathbb{Z}_2^x`

The nontrivial closed subgroups of the profinite group $`\mathbb{Z}_2^x` are the principal unit
groups $`U^f = 1 + 2^f \mathbb{Z}_2`, the subgroups $`V^{(f)} = \{\pm 1\} \times U^{(f)}`, the
subgroup $`\{\pm 1\}` and the twisted subgroups $`U^{[f]} = \overline{\langle -1 + 2^f \rangle}`,
where each finite parameter satisfies $`f \ge 2`. The three finite-parameter families have ordinary
indices $`2^{f - 1}`, $`2^{f - 2}` and $`2^{f - 1}`, so as supernatural numbers their indices are
the supernatural prime powers with those exponents. This file records that table, together with the
one entry that has no finite index: the supernatural index of $`\{\pm 1\}` has infinite exponent at
$`2`, which is the value $`2^{\infty}` that the $`V`-family formula takes at $`f = \infty`.

The last line of the table is the supernatural index $`(A : A^2)` of the closed subgroup of squares
of a closed subgroup $`A \le \mathbb{Z}_2^x`. It is $`p` for a principal unit group $`U^f` in
$`\mathbb{Z}_p^x` when $`f \ge 1`, with the additional restriction $`f \ge 2` when $`p = 2`; for
$`p = 2` it is $`2` for $`U^f`, $`\{\pm 1\}` and $`U^f` and $`4` for $`V^f`; the three values $`1`,
$`2` and $`4` are the only ones it takes, $`1` exactly for the trivial subgroup and $`4` exactly for
the $`V^f`. It is the numerical invariant that distinguishes the non-procyclic family $`V^f` from
the procyclic ones, and the one read off from the image of a continuous character of a pro-$`2`
group in $`\mathbb{Z}_2^x`.

## Main results

* {forward}`TauCeti.profiniteIndex_unitsPrincipal_two`,
  {forward}`TauCeti.profiniteIndex_unitsPlusMinus`,
  {forward}`TauCeti.profiniteIndex_topologicalClosure_zpowers_two`: the supernatural indices
  $`2^{f - 1}`, $`2^{f - 2}` and $`2^{f - 1}` of $`U^f`, $`V^f` and $`U^f` in $`\mathbb{Z}_2^x`.
* {forward}`TauCeti.profiniteIndex_zpowers_neg_one`: the index of $`\{\pm 1\}` in $`\mathbb{Z}_2^x`
  is the entry $`2^{\infty}` of the $`V`-family at $`f = \infty`.
* {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_unitsPrincipal`,
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_unitsPlusMinus`,
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_zpowers_neg_one`,
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_topologicalClosure_zpowers_two`:
  the values $`p`, $`4`, $`2` and $`2` of $`(A : A^2)` on the four families, each read off from the
  ordinary relative index by
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower`.
* {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_one_or_two_or_four`:
  $`(A : A^2)` is $`1`, $`2` or $`4` for every closed subgroup $`A \le \mathbb{Z}_2^x`;
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_one_iff` and
  {forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_primePower_two_iff` say which
  subgroups take the values $`1` and $`4`.

## References

* J. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), the remark
  following the corollary to Theorem 4.
* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 2.3.
-/

public section

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The indices of the closed subgroups of $`\mathbb{Z}_2^x` -/

/-- The supernatural index of the principal unit group $`U^f = 1 + 2^f \mathbb{Z}_2` in
$`\mathbb{Z}_2^x` is $`2^{f - 1}`. -/
theorem profiniteIndex_unitsPrincipal_two (f : ℕ) :
    Subgroup.profiniteIndex (unitsPrincipal 2 f) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ((f - 1 : ℕ) : ℕ∞) :=
  Subgroup.profiniteIndex_eq_primePower (isOpen_unitsPrincipal 2 f) (index_unitsPrincipal_two f)

/-- The supernatural index of $`V^{(f)} = \{\pm 1\} \times U^{(f)}` in $`\mathbb{Z}_2^x` is
$`2^{f - 2}`. -/
theorem profiniteIndex_unitsPlusMinus {f : ℕ} (hf : 2 ≤ f) :
    Subgroup.profiniteIndex (unitsPlusMinus f) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ((f - 2 : ℕ) : ℕ∞) :=
  Subgroup.profiniteIndex_eq_primePower (isOpen_unitsPlusMinus f) (index_unitsPlusMinus hf)

/-- The supernatural index of the twisted subgroup $`U^f` in $`\mathbb{Z}_2^x` is $`2^{f - 1}`, for
$`f \ge 2` and $`-u` of exact level {lean}`f`. -/
theorem profiniteIndex_topologicalClosure_zpowers_two {f : ℕ} (hf : 2 ≤ f) {u : ℤ_[2]ˣ}
    (hneg : -u ∈ unitsPrincipal 2 f) (hneg' : -u ∉ unitsPrincipal 2 (f + 1)) :
    Subgroup.profiniteIndex (Subgroup.zpowers u).topologicalClosure =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ((f - 1 : ℕ) : ℕ∞) := by
  have hidx := index_topologicalClosure_zpowers_two hf hneg hneg'
  have : ((Subgroup.zpowers u).topologicalClosure).FiniteIndex :=
    ⟨by rw [hidx]; exact pow_ne_zero _ two_ne_zero⟩
  exact Subgroup.profiniteIndex_eq_primePower
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.isClosed_topologicalClosure _)) hidx

/-- The supernatural index of $`\{\pm 1\}` in $`\mathbb{Z}_2^x` is $`2^{\infty}`: $`\{\pm 1\}` is
contained in every $`V^f`, whose index $`2^{f - 2}` is unbounded, while $`\mathbb{Z}_2^x` is
pro-$`2`, so every exponent away from $`2` vanishes. This is the value of the $`V`-family at
$`f = \infty`, where $`V^{(\infty)} = \{\pm 1\}`. -/
theorem profiniteIndex_zpowers_neg_one :
    Subgroup.profiniteIndex (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤ := by
  have htwo : Subgroup.profiniteIndex (Subgroup.zpowers (-1 : ℤ_[2]ˣ))
      (⟨2, Nat.prime_two⟩ : Nat.Primes) = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n ↦ ?_
    have hle : Subgroup.profiniteIndex (unitsPlusMinus (n + 2)) ≤
        Subgroup.profiniteIndex (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) :=
      Subgroup.profiniteIndex_anti (Subgroup.zpowers_le.mpr (neg_one_mem_unitsPlusMinus (n + 2)))
    have key := Supernatural.le_iff.mp hle (⟨2, Nat.prime_two⟩ : Nat.Primes)
    rw [profiniteIndex_unitsPlusMinus (by omega), Supernatural.primePower_apply_self
      (⟨2, Nat.prime_two⟩ : Nat.Primes) ((n + 2 - 2 : ℕ) : ℕ∞), Nat.add_sub_cancel] at key
    exact key
  refine Supernatural.ext fun q ↦ ?_
  by_cases hq : q = (⟨2, Nat.prime_two⟩ : Nat.Primes)
  · subst q
    exact htwo.trans (Supernatural.primePower_apply_self
      (⟨2, Nat.prime_two⟩ : Nat.Primes) ⊤).symm
  · rw [Supernatural.primePower_apply_of_ne hq]
    have horder : profiniteOrder ℤ_[2]ˣ q = 0 :=
      isProP_iff_profiniteOrder_apply_eq_zero.mp isProP_units_padicInt_two q
        (fun h ↦ hq (Subtype.ext h))
    have hlagrange := (Subgroup.zpowers (-1 : ℤ_[2]ˣ)).profiniteOrder_apply_eq_add_profiniteIndex q
    rw [horder] at hlagrange
    exact (add_eq_zero.mp hlagrange.symm).2

/-! ### The supernatural index of the squares -/

/-- The supernatural index $`(A : A^p)` of the subgroup of {lean}`p`-th powers of a closed subgroup
$`A \le \mathbb{Z}_p^x` is the supernatural prime power whose exponent at {lean}`p` is read off from
the ordinary relative index. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower {A : Subgroup ℤ_[p]ˣ}
    (hA : IsClosed (A : Set ℤ_[p]ˣ)) {k : ℕ}
    (h : (A.map (powMonoidHom p)).relIndex A = p ^ k) :
    Subgroup.profiniteIndex ((A.map (powMonoidHom p)).subgroupOf A) =
      Supernatural.primePower (⟨p, hp.out⟩ : Nat.Primes) k :=
  Subgroup.profiniteIndex_subgroupOf_eq_primePower
    (by
      rw [Subgroup.coe_subgroupOf]
      exact (Subgroup.isClosed_map hA.isCompact _ (continuous_pow p)).preimage
        continuous_subtypeVal)
    hA h

/-- $`(U^f : (U^f)^p) = p` as a supernatural number, for $`f \ge 1`, and $`f \ge 2` when
$`p = 2`. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_unitsPrincipal {f : ℕ} (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) :
    Subgroup.profiniteIndex
        (((unitsPrincipal p f).map (powMonoidHom p)).subgroupOf (unitsPrincipal p f)) =
      Supernatural.primePower (⟨p, hp.out⟩ : Nat.Primes) 1 :=
  profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower (isClosed_unitsPrincipal p f)
    (by rw [relIndex_map_powMonoidHom_unitsPrincipal hf hf₂, pow_one])

/-- $`(V^f : (V^f)^2) = 4` as a supernatural number, for $`f \ge 2`. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_unitsPlusMinus {f : ℕ} (hf : 2 ≤ f) :
    Subgroup.profiniteIndex
        (((unitsPlusMinus f).map (powMonoidHom 2)).subgroupOf (unitsPlusMinus f)) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 2 :=
  profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower (isClosed_unitsPlusMinus f)
    (by rw [relIndex_map_powMonoidHom_two_unitsPlusMinus hf]; rfl)

/-- $`(\{\pm 1\} : \{\pm 1\}^2) = 2` as a supernatural number: squaring kills $`\{\pm 1\}`, which
has order $`2`. This is the entry of the $`(A : A^2)` table at the closed subgroup
$`\{\pm 1\} = V^{(\infty)}`. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_zpowers_neg_one :
    Subgroup.profiniteIndex
        (((Subgroup.zpowers (-1 : ℤ_[2]ˣ)).map (powMonoidHom 2)).subgroupOf
          (Subgroup.zpowers (-1 : ℤ_[2]ˣ))) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 1 :=
  profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower isClosed_zpowers_neg_one
    (by
      rw [Subgroup.relIndex_map_powMonoidHom_two_zpowers_neg_one
        (neg_units_ne_self 1), pow_one])

/-- For $`f \ge 2` and $`-u \in U^f`, the closed subgroup generated by {lean}`u`, which is a twisted
subgroup $`U^g` with $`g \ge f` or $`\{\pm 1\}`, has index $`2` over its subgroup of squares, as a
supernatural number. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_topologicalClosure_zpowers_two {f : ℕ}
    (hf : 2 ≤ f) {u : ℤ_[2]ˣ} (hneg : -u ∈ unitsPrincipal 2 f) :
    Subgroup.profiniteIndex
        (((Subgroup.zpowers u).topologicalClosure.map (powMonoidHom 2)).subgroupOf
          (Subgroup.zpowers u).topologicalClosure) =
      Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 1 :=
  profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower
    (Subgroup.isClosed_topologicalClosure _)
    (by rw [relIndex_map_powMonoidHom_two_topologicalClosure_zpowers_two hf hneg]; rfl)

/-- *The supernatural index $`(A : A^2)` of a closed subgroup of $`\mathbb{Z}_2^x` is $`1`, $`2` or
$`4`.* Which of the three values occurs is settled by
{forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_one_iff` and
{forward}`TauCeti.profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_primePower_two_iff`. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_one_or_two_or_four
    {A : Subgroup ℤ_[2]ˣ} (hA : IsClosed (A : Set ℤ_[2]ˣ)) :
    Subgroup.profiniteIndex ((A.map (powMonoidHom 2)).subgroupOf A) = 1 ∨
      Subgroup.profiniteIndex ((A.map (powMonoidHom 2)).subgroupOf A) =
        Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 1 ∨
      Subgroup.profiniteIndex ((A.map (powMonoidHom 2)).subgroupOf A) =
        Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 2 := by
  rcases relIndex_map_powMonoidHom_two_eq_one_or_two_or_four hA with h | h | h
  · exact Or.inl ((profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA
      (k := 0) (by rw [h]; rfl)).trans (Supernatural.primePower_zero _))
  · exact Or.inr (Or.inl (profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA
      (k := 1) (by rw [h]; rfl)))
  · exact Or.inr (Or.inr (profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA
      (k := 2) (by rw [h]; rfl)))

/-- $`(A : A^2) = 1` exactly for the trivial subgroup, among the closed subgroups of
$`\mathbb{Z}_2^x`: every nontrivial closed subgroup has a non-square. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_one_iff {A : Subgroup ℤ_[2]ˣ}
    (hA : IsClosed (A : Set ℤ_[2]ˣ)) :
    Subgroup.profiniteIndex ((A.map (powMonoidHom 2)).subgroupOf A) = 1 ↔ A = ⊥ := by
  rw [← relIndex_map_powMonoidHom_two_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA
    (k := 0) (by rw [h]; rfl)).trans (Supernatural.primePower_zero _)⟩
  rcases relIndex_map_powMonoidHom_two_eq_one_or_two_or_four hA with h₁ | h₁ | h₁
  · exact h₁
  · rw [profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA (k := 1) (by rw [h₁]; rfl),
      ← Supernatural.primePower_zero (⟨2, Nat.prime_two⟩ : Nat.Primes)] at h
    exact absurd (Supernatural.primePower_injective _ h) (by simp)
  · rw [profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA (k := 2) (by rw [h₁]; rfl),
      ← Supernatural.primePower_zero (⟨2, Nat.prime_two⟩ : Nat.Primes)] at h
    exact absurd (Supernatural.primePower_injective _ h) (by simp)

/-- $`(A : A^2) = 4`, that is $`2^2` as a supernatural number, exactly for the subgroups $`A = V^f`,
$`f \ge 2`, among the closed subgroups of $`\mathbb{Z}_2^x`: the value $`4` characterizes the one
non-procyclic family. -/
theorem profiniteIndex_subgroupOf_map_powMonoidHom_two_eq_primePower_two_iff
    {A : Subgroup ℤ_[2]ˣ} (hA : IsClosed (A : Set ℤ_[2]ˣ)) :
    Subgroup.profiniteIndex ((A.map (powMonoidHom 2)).subgroupOf A) =
        Supernatural.primePower (⟨2, Nat.prime_two⟩ : Nat.Primes) 2 ↔
      ∃ f : ℕ, 2 ≤ f ∧ A = unitsPlusMinus f := by
  rw [← relIndex_map_powMonoidHom_two_eq_four_iff hA]
  refine ⟨fun h ↦ ?_, fun h ↦ profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA
    (k := 2) (by rw [h]; rfl)⟩
  rcases relIndex_map_powMonoidHom_two_eq_one_or_two_or_four hA with h₁ | h₁ | h₁
  · rw [profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA (k := 0)
      (by rw [h₁]; rfl)] at h
    exact absurd (Supernatural.primePower_injective _ h) (by simp)
  · rw [profiniteIndex_subgroupOf_map_powMonoidHom_eq_primePower hA (k := 1)
      (by rw [h₁]; rfl)] at h
    exact absurd (Supernatural.primePower_injective _ h) (by simp)
  · exact h₁

end TauCeti
