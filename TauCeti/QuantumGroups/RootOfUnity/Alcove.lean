/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-$`\mathcal{l}` alcove of a root system

Let $`b` be a base of a finite, reduced, irreducible, crystallographic root pairing $`P`, with Weyl
vector $`\rho`, highest root $`\theta`, highest short root $`\theta_s` and lacing number $`m`
({name}`RootPairing.Base.highestShortRoot`, {name}`RootPairing.Base.lacingNumber`). For a positive
integer $`\mathcal{l}`, the *level-$`\mathcal{l}` alcove* is the set $`C_{\mathcal{l}}` of dominant
integral weights $`\lambda` with

* $`m \langle \lambda + \rho, \theta^\vee \rangle < \mathcal{l}`, when $`m` divides $`\mathcal{l}`;
* $`\langle \lambda + \rho, \theta_s^\vee \rangle < \mathcal{l}`, when $`m` does not divide
  $`\mathcal{l}`.

When $`q` is a root of unity in a field of characteristic zero and $`\mathcal{l}` is the order of
$`q^2`, the weights in $`C_{\mathcal{l}}` are, provided $`0 \in C_{\mathcal{l}}`, the highest
weights of the simple objects of the semisimplified category of tilting modules over the quantum
group $`U_q(\mathfrak{g})` (Sawin, Theorem 2). The conditions above are the explicit form of the
condition that $`\lambda + \rho` lie in the open fundamental alcove of the affine Weyl group
$`W_{\mathcal{l}}`. That identification is proved in
{module -checked}`TauCeti.QuantumGroups.RootOfUnity.LevelAlcove`, phrased with the fundamental
alcove of the level-$`\mathcal{l}` pairing $`P_{\mathcal{l}}` of a symmetrizer $`d`: when
$`m \nmid \mathcal{l}` and every $`d_{\beta}` is prime to $`\mathcal{l}`
({name (scope := "TauCeti.QuantumGroups.RootOfUnity.LevelAlcove")}`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime`),
and when every $`d_{\beta}` divides $`\mathcal{l}` and $`d_{\theta} = m`, so that
$`m \mid \mathcal{l}`
({name (scope := "TauCeti.QuantumGroups.RootOfUnity.LevelAlcove")}`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`).
The two cases reflect the structure of $`W_{\mathcal{l}}`: its translation lattice is $`\mathcal{l}`
times the root lattice when $`m \nmid \mathcal{l}` and $`\mathcal{l}` times the coroot lattice,
through the normalized invariant form, when $`m \mid \mathcal{l}` (Sawin, Lemma 1). For instance,
for $`\mathfrak{sl}_2` the alcove $`C_{\mathcal{l}}` consists of the multiples $`n\varpi` of the
fundamental weight with $`0 \le n \le \mathcal{l} - 2`.

The alcove only depends on the pairings of a weight with the coroots, so it is defined here for a
single simple factor and for all weights of $`M`; the alcove of a weight lattice $`X` with
$`\mathbb{Z}\Phi \subseteq X` is its intersection with $`X`.

## Main definitions

* {forward}`RootPairing.Base.levelAlcove`: the level-$`\mathcal{l}` alcove $`C_{\mathcal{l}}`.

## Main results

* {forward}`RootPairing.Base.levelAlcove_eq_setOf_coroot'_highestRoot_le`: *the alcove at integer
  level*: if $`\mathcal{l} = m (k + h^\vee)`, then $`C_{\mathcal{l}}` is the set of dominant
  integral weights $`\lambda` with $`\langle \lambda, \theta^\vee \rangle \le k`, the level-$`k`
  integrable highest weights of the affine Lie algebra.
* {forward}`RootPairing.Base.zero_mem_levelAlcove_iff`: *$`0` lies in $`C_{\mathcal{l}}` exactly
  when Sawin's bound holds*, in the form $`\mathcal{l} \ge m h^\vee` when $`m \mid \mathcal{l}` and
  $`\mathcal{l} \ge h` when $`m \nmid \mathcal{l}`, where $`h^\vee` is the dual Coxeter number and
  $`h - 1 = \langle \rho, \theta_s^\vee \rangle` is the height of $`\theta_s^\vee`. Sawin states the
  second condition as $`\mathcal{l} > h`, which is equivalent because $`m` divides $`h` in every
  type with $`m > 1`.
* {forward}`RootPairing.Base.levelAlcove_eq_of_support_eq_singleton`: in semisimple rank one,
  $`C_{\mathcal{l}}` is the set of weights $`\lambda` with
  $`\langle \lambda, \alpha^\vee \rangle \in \{0, \ldots, \mathcal{l} - 2\}`.
* {forward}`RootPairing.Base.neg_longestElement_smul_mem_levelAlcove`: *$`C_{\mathcal{l}}` is stable
  under $`-w_0`*, which on the simple objects of the semisimplified category is taking duals.

## References

* S. F. Sawin, _Quantum groups at roots of unity and modularity_, J. Knot Theory Ramifications 15
  (2006): the alcove $`C_{\mathcal{l}}`, Lemma 1 (the affine Weyl group) and Theorem 2 (the bound).
* V. G. Kac, _Infinite dimensional Lie algebras_, 3rd ed., Cambridge University Press (1990),
  Chapter 12 (the dominant integral weights of level $`k`).
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [Fintype ι] [Nonempty ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [CharZero R] [P.IsCrystallographic]
  [Invertible (2 : R)] (b : P.Base)

section Definition

variable [Preorder R]

/-- The *level-{lean}`ℓ` alcove* $`C_{\mathcal{l}}` of a base: the dominant integral weights
$`\lambda` with $`m \langle \lambda + \rho, \theta^\vee \rangle < \mathcal{l}` if the lacing number
$`m` divides {lean}`ℓ`, and with $`\langle \lambda + \rho, \theta_s^\vee \rangle < \mathcal{l}`
otherwise, where $`\rho` is the Weyl vector, $`\theta` the highest root and $`\theta_s` the highest
short root. This is the explicit form of the condition that $`\lambda + \rho` lie in the open
fundamental alcove of the affine Weyl group at level {lean}`ℓ`; see
{name (scope := "TauCeti.QuantumGroups.RootOfUnity.LevelAlcove")}`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime`
and
{name (scope := "TauCeti.QuantumGroups.RootOfUnity.LevelAlcove")}`RootPairing.Base.mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd`.
-/
def levelAlcove (ℓ : ℕ) : Set M :=
  {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
    if b.lacingNumber ∣ (ℓ : ℤ) then
      (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ
    else P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ}

variable {b}

/-- Membership in the level-{lean}`ℓ` alcove, unfolded. -/
@[simp]
theorem mem_levelAlcove_iff {ℓ : ℕ} {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      if b.lacingNumber ∣ (ℓ : ℤ) then
        (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ
      else P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ :=
  Iff.rfl

/-- *Membership in the alcove when the lacing number divides the level*: the dominant integral
weights $`\lambda` with $`m \langle \lambda + \rho, \theta^\vee \rangle < \mathcal{l}`. -/
theorem mem_levelAlcove_iff_of_dvd {ℓ : ℕ} (h : b.lacingNumber ∣ (ℓ : ℤ)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      (b.lacingNumber : R) * P.coroot' b.highestRoot (x + weylVector P b) < ℓ := by
  rw [mem_levelAlcove_iff, ite_eq_left h]

/-- *Membership in the alcove when the lacing number does not divide the level*: the dominant
integral weights $`\lambda` with $`\langle \lambda + \rho, \theta_s^\vee \rangle < \mathcal{l}`. -/
theorem mem_levelAlcove_iff_of_not_dvd {ℓ : ℕ} (h : ¬b.lacingNumber ∣ (ℓ : ℤ)) {x : M} :
    x ∈ b.levelAlcove ℓ ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      P.coroot' b.highestShortRoot (x + weylVector P b) < ℓ := by
  rw [mem_levelAlcove_iff, ite_eq_right h]

end Definition

section Opposition

variable [Preorder R] [IsDomain R] [P.IsReduced] [P.IsIrreducible]

/-- *The alcove is stable under $`-w_0`*, for the longest element $`w_0` of the Weyl group: $`-w_0`
permutes the simple coroots and fixes the coroots of $`\theta` and of $`\theta_s`. On the simple
objects of the semisimplified category of tilting modules, $`\lambda \mapsto -w_0 \lambda` is taking
duals. -/
theorem neg_longestElement_smul_mem_levelAlcove {ℓ : ℕ} {x : M} (hx : x ∈ b.levelAlcove ℓ) :
    -(longestElement P b • x) ∈ b.levelAlcove ℓ := by
  -- `⟨-w₀ x, α^∨⟩ = ⟨x, (-w₀ α)^∨⟩`, so a coroot fixed by the opposition involution takes the
  -- same value on `x` and on `-w₀ x`.
  have hfix : ∀ j, opposition P b j = j →
      P.coroot' j (-(longestElement P b • x) + weylVector P b) =
        P.coroot' j (x + weylVector P b) := fun j hj ↦ by
    rw [map_add, map_add, map_neg, ← coroot'_opposition, hj]
  rw [mem_levelAlcove_iff] at hx ⊢
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hx.1 _ (opposition_mem_support P b hi)
    exact ⟨n, by rw [map_neg, ← coroot'_opposition, hn]⟩
  · rw [hfix _ (opposition_highestRoot P b), hfix _ (opposition_highestShortRoot P b)]
    exact hx.2

end Opposition

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsReduced] [P.IsIrreducible]

/-- *The alcove at integer level*: if $`\mathcal{l} = m (k + h^\vee)` for the lacing number $`m` and
the dual Coxeter number $`h^\vee`, the level-{lean}`ℓ` alcove consists of the dominant integral
weights $`\lambda` with $`\langle \lambda, \theta^\vee \rangle \le k`. These are the highest weights
of the integrable modules of level {lean}`k` over the affine Lie algebra. -/
theorem levelAlcove_eq_setOf_coroot'_highestRoot_le {ℓ k : ℕ}
    (hℓ : (ℓ : ℤ) = b.lacingNumber * (k + b.dualCoxeterNumber)) :
    b.levelAlcove ℓ = {x | (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) ∧
      P.coroot' b.highestRoot x ≤ k} := by
  have := P.flip_isReduced
  have hm := b.lacingNumber_pos
  ext x
  rw [mem_levelAlcove_iff_of_dvd (Dvd.intro _ hℓ.symm), Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  -- `⟨λ + ρ, θ^∨⟩` is a positive integer `n + 1`, since `λ + ρ` is strictly dominant integral.
  obtain ⟨n, hn⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots (x := x + weylVector P b)
    (fun i hi ↦ by
      obtain ⟨n, hn⟩ := hx i hi
      exact ⟨n, by rw [coroot'_add_weylVector P b hi, hn]⟩)
    ((mem_posRoots P b _).mpr b.isPos_highestRoot)
  have hθ : P.coroot' b.highestRoot x = n + 2 - b.dualCoxeterNumber := by
    have h := b.coroot'_highestRoot_weylVector
    rw [map_add, h] at hn
    linear_combination hn
  have hℓR : (ℓ : R) = b.lacingNumber * (k + b.dualCoxeterNumber) := by exact_mod_cast hℓ
  have key : b.lacingNumber * ((n : ℤ) + 1) < b.lacingNumber * (k + b.dualCoxeterNumber) ↔
      (n : ℤ) + 2 - b.dualCoxeterNumber ≤ k := by
    rw [mul_lt_mul_iff_of_pos_left hm]
    omega
  rw [hn, hθ, hℓR]
  exact_mod_cast key

/-- *$`0` lies in the alcove exactly when Sawin's bound holds*: $`\mathcal{l} \ge m h^\vee` when the
lacing number $`m` divides {lean}`ℓ`, and $`\mathcal{l} \ge h` when it does not, where $`h^\vee` is
the dual Coxeter number and $`h = \langle \rho, \theta_s^\vee \rangle + 1` is one more than the
height of the coroot of the highest short root, the Coxeter number. -/
theorem zero_mem_levelAlcove_iff {ℓ : ℕ} :
    (0 : M) ∈ b.levelAlcove ℓ ↔
      (b.lacingNumber ∣ (ℓ : ℤ) ∧ b.lacingNumber * b.dualCoxeterNumber ≤ ℓ) ∨
        (¬b.lacingNumber ∣ (ℓ : ℤ) ∧ b.flip.height b.highestShortRoot + 1 ≤ ℓ) := by
  have h0 : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (0 : M) = n := fun _ _ ↦ ⟨0, by simp⟩
  by_cases hd : b.lacingNumber ∣ (ℓ : ℤ)
  · rw [mem_levelAlcove_iff_of_dvd hd, zero_add, b.coroot'_highestRoot_weylVector,
      or_iff_left fun h ↦ h.1 hd, and_iff_right hd, and_iff_right h0]
    obtain ⟨t, ht⟩ := hd
    have hm := b.lacingNumber_pos
    have key : b.lacingNumber * (b.dualCoxeterNumber - 1) < ℓ ↔
        b.lacingNumber * b.dualCoxeterNumber ≤ ℓ := by
      rw [ht, mul_lt_mul_iff_of_pos_left hm, mul_le_mul_iff_of_pos_left hm]
      omega
    exact_mod_cast key
  · rw [mem_levelAlcove_iff_of_not_dvd hd, zero_add, coroot'_weylVector_eq_height_flip,
      or_iff_right fun h ↦ hd h.1, and_iff_right hd, and_iff_right h0]
    have key : b.flip.height b.highestShortRoot < ℓ ↔ b.flip.height b.highestShortRoot + 1 ≤ ℓ :=
      Int.lt_iff_add_one_le
    exact_mod_cast key

omit [P.IsIrreducible] in
/-- *The alcove in semisimple rank one*: when the base has a single simple root $`\alpha`, the
level-{lean}`ℓ` alcove consists of the weights $`\lambda` with
$`\langle \lambda, \alpha^\vee \rangle` a natural number $`n \le \mathcal{l} - 2`. For
$`\operatorname{SL}_2` these are the multiples $`n\varpi` of the fundamental weight with
$`0 \le n \le \mathcal{l} - 2`, and for $`\operatorname{PGL}_2` the even ones among them. -/
theorem levelAlcove_eq_of_support_eq_singleton {i : ι} (h : b.support = {i}) (ℓ : ℕ) :
    b.levelAlcove ℓ = {x | ∃ n : ℕ, P.coroot' i x = n ∧ n + 2 ≤ ℓ} := by
  have hm := lacingNumber_eq_one_of_support_eq_singleton h
  have hi : i ∈ b.support := h ▸ Finset.mem_singleton_self i
  ext x
  rw [mem_levelAlcove_iff_of_dvd (hm ▸ one_dvd _), hm, highestRoot_eq_of_support_eq_singleton h,
    coroot'_add_weylVector P b hi, h, Set.mem_ofPred_eq, Int.cast_one, one_mul]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨⟨n, hn⟩, hlt⟩
    exact ⟨n, hn, by rw [hn] at hlt; exact_mod_cast hlt⟩
  · rintro ⟨n, hn, hle⟩
    exact ⟨⟨n, hn⟩, by rw [hn]; exact_mod_cast hle⟩

end RootPairing.Base
