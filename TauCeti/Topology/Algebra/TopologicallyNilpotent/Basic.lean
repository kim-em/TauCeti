/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Topologically nilpotent elements

This file extends Mathlib's API for {name}`IsTopologicallyNilpotent`: closure under negation and
positive powers, absorption of a fixed element into a neighbourhood of $`0`, products, and the
relation to the Jacobson radical.

Mathlib closes {name}`IsTopologicallyNilpotent` under the operations that a topology on the ring
makes available — {name (full := IsTopologicallyNilpotent.zero)}`zero`,
{name (full := IsTopologicallyNilpotent.add)}`add`,
{name (full := IsTopologicallyNilpotent.mul_left)}`mul_left`,
{name (full := IsTopologicallyNilpotent.mul_right)}`mul_right`, {forward_lean (ns := Prod)}`map` —
but not under negation. This file adds that, at the hypotheses the statement needs: a
{name}`MonoidWithZero` with a distributive negation, and continuity of negation.

No uniformity, nonarchimedean neighbourhood basis or commutativity is involved. $`(-a)^n` is
$`a^n` for even $`n` and $`-(a^n)` for odd $`n`, and both of those sequences tend to $`0` as soon as
negation is continuous, so every neighbourhood of $`0` eventually contains $`(-a)^n` whichever
parity $`n` has.

## Main results

* {forward}`IsTopologicallyNilpotent.neg` : the negation of a topologically nilpotent element is
  topologically nilpotent.
* {forward}`isTopologicallyNilpotent_neg` : the same fact as a {tactic}`simp` iff, mirroring
  {name (scope := "TauCeti.RingTheory.Huber.PowerBounded")}`isPowerBounded_neg`.
* {forward}`IsTopologicallyNilpotent.pow` : a positive power of a topologically nilpotent element is
  topologically nilpotent.
* {forward}`eventually_mul_pow_mem_of_isTopologicallyNilpotent`, and its
  {forward}`eventually_mul_pow_mem_of_isTopologicallyNilpotent.exists` form: a topologically
  nilpotent element absorbs any fixed element into any neighbourhood of $`0`.
* {forward}`isTopologicallyNilpotent_pow_iff` : a positive power of an element is topologically
  nilpotent exactly when the element is.
* {forward}`Prod.isTopologicallyNilpotent_iff` : an element of a product is topologically nilpotent
  exactly when both of its components are.
* {forward}`IsTopologicallyNilpotent.mem_jacobson`, {forward}`topologicalNilradical_le_jacobson` :
  if an ideal that is a neighbourhood of $`0` lies in the Jacobson radical (for instance, the ring
  is adically complete with respect to an open ideal), so does every topologically nilpotent
  element.
* {forward}`IsTopologicallyNilpotent.isUnit_add_left_iff` : when the topological nilradical lies in
  the Jacobson radical, adding a topologically nilpotent element does not change whether an element
  is a unit.
* {forward}`IsTopologicallyNilpotent.prod_one_sub_sub_one` : for scalars $`\mu` from a multiset and
  a topologically nilpotent $`a`, $`\prod_\mu (1 - \mu a) - 1` is topologically nilpotent.

## Provenance

The negation statement is AINTLIB's {forward}`IsTopologicallyNilpotent.neg`, branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
[37bbdaeb][AINTLIB-37bbdae], Apache-2.0, Chris Birkbeck, [projects/AdicSpaces/Adic
spaces/GeometricSeries.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb/projects/AdicSpaces/Adic%20spaces/GeometricSeries.lean).
There it sits inside the geometric-series development over a complete nonarchimedean uniform
commutative ring, and the sign on the odd powers is absorbed by an open subgroup. Only the statement
is followed here: the hypotheses are weakened to the ones the result needs, and the open-subgroup
step is replaced by the two-sequence argument above, which needs no nonarchimedean basis. The iff
form has no counterpart in the source.

## References

* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
  [dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
  [37bbdaeb][AINTLIB-37bbdae], [projects/AdicSpaces/Adic
  spaces/GeometricSeries.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb/projects/AdicSpaces/Adic%20spaces/GeometricSeries.lean).

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

open Filter Topology

public section

variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R] [TopologicalSpace R] [ContinuousNeg R]

/-- *The negation of a topologically nilpotent element is topologically nilpotent.* -/
theorem IsTopologicallyNilpotent.neg {a : R} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (-a) := by
  -- `ha` is restated as a `Tendsto` before any dot notation: `ha.neg` would resolve to this very
  -- lemma rather than to `Filter.Tendsto.neg`.
  have ht : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := ha
  have hneg : Tendsto (fun n : ℕ ↦ -(a ^ n)) atTop (𝓝 0) := by simpa using ht.neg
  unfold IsTopologicallyNilpotent
  rw [tendsto_def] at ht hneg ⊢
  intro U hU
  filter_upwards [ht U hU, hneg U hU] with n h1 h2
  rcases Nat.even_or_odd n with he | ho
  · simpa [he.neg_pow] using h1
  · simpa [ho.neg_pow] using h2

/-- Topological nilpotence is invariant under negation. -/
@[simp]
theorem isTopologicallyNilpotent_neg {a : R} :
    IsTopologicallyNilpotent (-a) ↔ IsTopologicallyNilpotent a :=
  ⟨fun h ↦ by simpa using h.neg, IsTopologicallyNilpotent.neg⟩

section Pow

variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M]

/-- *A positive power of a topologically nilpotent element is topologically nilpotent*: the
powers of $`a^n` are a subsequence of the powers of {lean}`a`. -/
theorem IsTopologicallyNilpotent.pow {a : M} (ha : IsTopologicallyNilpotent a) {n : ℕ}
    (hn : n ≠ 0) : IsTopologicallyNilpotent (a ^ n) := by
  have h := ha.comp
    (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)) tendsto_id)
  simpa only [IsTopologicallyNilpotent, Function.comp_def, id, pow_mul] using h

end Pow

section Absorb

variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- *A topologically nilpotent element absorbs any element into any neighbourhood of $`0`.* For
{lean}`s` topologically nilpotent and {lean}`U` a neighbourhood of $`0`, $`a \cdot s^n` lies in
{lean}`U` for all large $`n`; for instance, {lean}`U` may be an open subring.

Neither commutativity nor continuity of addition is assumed — only {name}`SeparatelyContinuousMul` —
and no Huber structure enters, which is why this sits here rather than beside the ring-of-definition
form it generalises,
{name (scope := "TauCeti.RingTheory.Huber.Basic")}`TauCeti.Huber.PairOfDefinition.exists_pow_idealOfDefinition_mul_mem`.
-/
theorem eventually_mul_pow_mem_of_isTopologicallyNilpotent {s : M}
    (hs : IsTopologicallyNilpotent s) {U : Set M} (hU : U ∈ 𝓝 0) (a : M) :
    ∀ᶠ n : ℕ in atTop, a * s ^ n ∈ U :=
  -- multiplication by `a` pulls `U` back to a neighbourhood of `0`, which the powers of `s` enter
  hs ((continuous_const_mul a).tendsto' 0 0 (mul_zero a) hU)

/-- The existential form of {name}`eventually_mul_pow_mem_of_isTopologicallyNilpotent`: some power
of a topologically nilpotent element carries {lean}`a` into a given neighbourhood of $`0`. -/
theorem exists_mul_pow_mem_of_isTopologicallyNilpotent {s : M}
    (hs : IsTopologicallyNilpotent s) {U : Set M} (hU : U ∈ 𝓝 0) (a : M) :
    ∃ n : ℕ, a * s ^ n ∈ U :=
  (eventually_mul_pow_mem_of_isTopologicallyNilpotent hs hU a).exists

/-- *A positive power of an element is topologically nilpotent exactly when the element is.* Compare
{name}`isUnit_pow_iff`. The reverse direction alone is {name}`IsTopologicallyNilpotent.pow`, which
needs no continuity of multiplication. -/
@[simp]
theorem isTopologicallyNilpotent_pow_iff {a : M} {m : ℕ} (hm : m ≠ 0) :
    IsTopologicallyNilpotent (a ^ m) ↔ IsTopologicallyNilpotent a := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ h.pow hm⟩
  -- write `a ^ k = a ^ (k % m) * (a ^ m) ^ (k / m)` and absorb the finitely many factors `a ^ r`
  -- with `r < m`: eventually in `q`, every `a ^ r * (a ^ m) ^ q` with `r < m` lies in `U`
  have hr : ∀ᶠ q : ℕ in atTop, ∀ r ∈ Set.Iio m, a ^ r * (a ^ m) ^ q ∈ U :=
    (eventually_all_finite (Set.finite_Iio m)).mpr fun r _ ↦
      eventually_mul_pow_mem_of_isTopologicallyNilpotent h hU (a ^ r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  rw [Filter.mem_map, mem_atTop_sets]
  refine ⟨m * N, fun k hk ↦ ?_⟩
  have hq : N ≤ k / m := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)).mpr (by rwa [mul_comm])
  have hk' := hN (k / m) hq (k % m) (Nat.mod_lt k (Nat.pos_of_ne_zero hm))
  rwa [← pow_mul, ← pow_add, Nat.mod_add_div] at hk'

end Absorb

section Prod

variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [TopologicalSpace M]
  [TopologicalSpace N]

/-- An element of a product of topological monoids with zero is topologically nilpotent exactly when
both of its components are: the powers of {lean}`x` are taken componentwise, and a sequence in a
product converges exactly when both of its component sequences do. -/
@[simp]
theorem Prod.isTopologicallyNilpotent_iff {x : M × N} :
    IsTopologicallyNilpotent x ↔ IsTopologicallyNilpotent x.1 ∧ IsTopologicallyNilpotent x.2 := by
  simp only [IsTopologicallyNilpotent, Prod.tendsto_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_zero,
    Prod.snd_zero]

end Prod

section Jacobson

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- *Topologically nilpotent elements lie in the Jacobson radical* as soon as some ideal {lean}`I`
that is a neighbourhood of $`0` does, for instance when {lean}`I` is open and {lean}`R` is
{lean}`I`-adically complete
({name (scope := "Mathlib.RingTheory.AdicCompletion.Basic")}`IsAdicComplete.le_jacobson`). -/
theorem IsTopologicallyNilpotent.mem_jacobson {I : Ideal R} (hI : (I : Set R) ∈ 𝓝 0)
    (hIJ : I ≤ Ring.jacobson R) {a : R} (ha : IsTopologicallyNilpotent a) :
    a ∈ Ring.jacobson R :=
  -- a power of `a` lies in `I`, and the Jacobson radical is radical
  (Ring.isRadical_jacobson R).radical_le_iff.mpr hIJ (ha.exists_pow_mem_of_mem_nhds hI)

/-- In a linearly topologized ring, the topological nilradical lies in the Jacobson radical as soon
as some ideal that is a neighbourhood of $`0` does. -/
theorem topologicalNilradical_le_jacobson [IsLinearTopology R R] {I : Ideal R}
    (hI : (I : Set R) ∈ 𝓝 0) (hIJ : I ≤ Ring.jacobson R) :
    topologicalNilradical R ≤ Ring.jacobson R := fun _ ha ↦
  (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.mp ha).mem_jacobson hI hIJ

/-- When the topological nilradical lies in the Jacobson radical (for instance, by
{name}`topologicalNilradical_le_jacobson`), adding a topologically nilpotent element does not change
whether an element is a unit. Compare
{name (scope := "Mathlib.RingTheory.Nilpotent.Basic")}`IsNilpotent.isUnit_add_left_of_commute`. -/
theorem IsTopologicallyNilpotent.isUnit_add_left_iff [IsLinearTopology R R]
    (hR : topologicalNilradical R ≤ Ring.jacobson R) {t u : R} (ht : IsTopologicallyNilpotent t) :
    IsUnit (u + t) ↔ IsUnit u :=
  TauCeti.Ring.isUnit_add_iff_of_mem_jacobson <|
    hR (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.mpr ht)

end Jacobson

section MultisetProd

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsLinearTopology S S]

/-- For a multiset {lean}`s` of scalars and a topologically nilpotent {lean}`a`,
$`\prod_{\mu \in s} (1 - \mu a) - 1` is topologically nilpotent. -/
theorem IsTopologicallyNilpotent.prod_one_sub_sub_one {K : Type*} [CommSemiring K] [Algebra K S]
    {a : S} (ha : IsTopologicallyNilpotent a) (s : Multiset K) :
    IsTopologicallyNilpotent ((s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1) := by
  induction s using Multiset.induction_on with
  | empty => simpa using IsTopologicallyNilpotent.zero
  | cons μ s ih =>
    -- Writing `(1 - μ a) P - 1 = (P - 1) - μ a P` exhibits it as the sum of `P - 1`,
    -- topologically nilpotent by induction, and a multiple of the topologically nilpotent `μ a`.
    rw [Multiset.map_cons, Multiset.prod_cons,
      show (1 - algebraMap K S μ * a) * (s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1 =
        ((s.map fun μ ↦ 1 - algebraMap K S μ * a).prod - 1) +
          -(algebraMap K S μ * a * (s.map fun μ ↦ 1 - algebraMap K S μ * a).prod) by ring]
    simpa only [neg_one_mul] using ih.add (((ha.mul_left _).mul_right _).mul_left (-1))

end MultisetProd

end
