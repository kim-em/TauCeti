/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
import Mathlib.Algebra.CharP.Subring
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RingTheory.Perfect.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of perfectoid Tate rings under finite groups

Let a finite group $`G` act on a complete Hausdorff Tate ring $`A` by continuous ring automorphisms,
and let $`A^G` be the fixed subring with the subspace topology, a complete Tate ring
({name}`TauCeti.Huber.isTateRing_fixedPoints`). When $`A` is perfectoid, so is $`A^G`, with no
condition on the order of $`G`. This file proves the parts of that theorem that do not need tilting:

* *An invariant pseudouniformiser with $`\varpi^p \mid p`.* If $`u \in A^\circ` is a
  pseudouniformiser with $`u^{p^{n + 1}} \mid p` in $`A^\circ` and $`|G| \le p^n`, then the orbit
  product $`N(u) = \prod_{g} g \cdot u` is an invariant pseudouniformiser whose $`p`-th power
  divides $`p` in $`(A^G)^\circ`
  ({forward}`TauCeti.Perfectoid.exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast`). Indeed
  $`N(u)^{p^{n + 1}}` divides $`p^{|G|}`, hence $`p^{p^n}`, so $`(p / N(u)^p)^{p^n}` is
  power-bounded, and $`A^\circ` is integrally closed in $`A`. In a perfectoid ring the $`p^n`-th
  roots of a pseudouniformiser supply $`u`.
* *Descent along a subgroup of index prime to $`p`.* If $`H \le G` has index $`m` prime to $`p` and
  $`A^H` is perfectoid, then so is $`A^G`
  ({forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_not_dvd_index`). The invariant
  pseudouniformiser handles the divisibility condition and uniformity descends from $`A^H`. For
  Frobenius, write $`x \in (A^G)^\circ` as $`y^p + p z` in $`(A^H)^\circ` and apply the relative
  trace $`T(a) = \sum_{q \in G / H} \operatorname{out}(q) \cdot a`, which takes $`A^H` to $`A^G`:
  $`m x = \sum (\operatorname{out}(q) \cdot y)^p + p T(z)`, and
  $`\sum (\operatorname{out}(q) \cdot y)^p \equiv T(y)^p` modulo $`p`. Since $`m` is a unit modulo
  $`p`, $`x` is a $`p`-th power modulo $`\varpi^p` in $`(A^G)^\circ`. Taking $`H` a Sylow
  $`p`-subgroup, $`A^G` is perfectoid as soon as $`A^P` is
  ({forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_sylow`); taking $`H = \bot`,
  $`A^G` is perfectoid when $`p` does not divide $`|G|`
  ({forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_not_dvd_card`).
* *Characteristic $`p`.* There, perfectoid means perfect, and a $`p`-th root of an invariant
  element is invariant, so $`A^G` is perfectoid for every finite $`G`
  ({forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_charP`).

The remaining case, a $`p`-group acting on a perfectoid ring of mixed characteristic, needs the
tilt.

## Main results

* {forward}`TauCeti.Perfectoid.exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast`: an invariant
  pseudouniformiser $`\varpi \in (A^G)^\circ` with $`\varpi^p \mid p`, for any finite $`G`.
* {forward}`TauCeti.Perfectoid.exists_dvd_sub_pow_fixedPoints_of_not_dvd_index`: Frobenius
  surjectivity descends from $`(A^H)^\circ / p` to $`(A^G)^\circ / \varpi^p` along a subgroup of
  index prime to $`p`.
* {forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_not_dvd_index`,
  {forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_sylow`,
  {forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_not_dvd_card`,
  {forward}`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_charP`: cases in which $`A^G` is
  a perfectoid Tate ring.

## References

* K. S. Kedlaya, R. Liu, _Relative p-adic Hodge theory, II: imperfect period rings_,
  Theorem 3.3.26: invariants of a perfectoid ring under a finite group are perfectoid.
* D. Hansen, _Quotients of adic spaces by finite groups_, Math. Res. Lett. 28 (2021),
  Theorems 3.5 and 3.6.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

section Topological

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

/-- *An invariant pseudouniformiser whose {lean}`p`-th power divides {lean}`p`.* Let
$`u \in A^\circ` be a pseudouniformiser with $`u^{p^{n + 1}} \mid p` in $`A^\circ`, for some
{lean}`n` with $`|G| \le p^n`. Then $`A^G` has a pseudouniformiser $`\varpi \in (A^G)^\circ`, namely
the orbit product $`\prod_{g} g \cdot u`, with $`\varpi^p \mid p` in $`(A^G)^\circ`. No hypothesis
is made on the order of {lean}`G`. -/
theorem exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast {p : ℕ}
    {u : powerBoundedSubring A} (hu : IsPseudoUniformizer (u : A)) {n : ℕ}
    (hn : Nat.card G ≤ p ^ n) (hdvd : u ^ p ^ (n + 1) ∣ (p : powerBoundedSubring A)) :
    ∃ ϖ : powerBoundedSubring (FixedPoints.subring A G),
      IsPseudoUniformizer (ϖ : FixedPoints.subring A G) ∧
        ϖ ^ p ∣ (p : powerBoundedSubring (FixedPoints.subring A G)) := by
  have := Fintype.ofFinite G
  have hpn : p ^ n ≠ 0 := (Nat.card_pos.trans_le hn).ne'
  obtain ⟨c, hc⟩ := hdvd
  set w : A := orbitProd G (u : A) with hw_def
  have hw : IsPseudoUniformizer w := hu.orbitProd G
  have hwpb : IsPowerBounded w := .of_isTopologicallyNilpotent hw.isTopologicallyNilpotent
  -- Applying every `g` to `p = u ^ p ^ (n + 1) * c` and multiplying gives `p ^ |G| = w ^ _ * C`.
  have hgc (g : G) : (p : A) = (g • (u : A)) ^ p ^ (n + 1) * g • (c : A) := by
    have hgp : g • (p : A) = p := map_natCast (MulSemiringAction.toRingHom G A g) p
    have h := congrArg (fun z : powerBoundedSubring A ↦ g • (z : A)) hc
    simpa [smul_mul', smul_pow', hgp] using h
  set C : A := ∏ g : G, g • (c : A)
  have hCpb : IsPowerBounded C := by
    rw [← mem_powerBoundedSubring]
    exact Subring.prod_mem _ fun g _ ↦
      mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp c.property).smul g)
  have hprod : (p : A) ^ Nat.card G = w ^ p ^ (n + 1) * C := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, hw_def,
      orbitProd_def, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun g _ ↦ hgc g
  -- Hence `(w ^ p) ^ p ^ n ∣ p ^ p ^ n` in `A°`, and integral closedness removes the exponent.
  set W : powerBoundedSubring A := ⟨w, mem_powerBoundedSubring.mpr hwpb⟩
  have hW : (W ^ p) ^ p ^ n ∣ (p : powerBoundedSubring A) ^ p ^ n := by
    refine Dvd.dvd.trans ⟨⟨C, mem_powerBoundedSubring.mpr hCpb⟩, ?_⟩ (pow_dvd_pow _ hn)
    rw [← pow_mul, mul_comm p, ← pow_succ]
    exact Subtype.ext (by simpa using hprod)
  obtain ⟨d, hd⟩ := (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) hpn
    (hw.isUnit.pow p)).mp hW
  refine ⟨⟨⟨w, orbitProd_mem_subring G _⟩,
    mem_powerBoundedSubring_fixedPoints.mpr hwpb⟩, hu.orbitProd_fixedPoints G, ?_⟩
  exact (dvd_powerBoundedSubring_fixedPoints_iff (hw.isUnit.pow p)).mpr
    ⟨_, mem_powerBoundedSubring.mp d.property, by simpa using congrArg Subtype.val hd⟩

end Topological

section FrobeniusModP

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

omit [Finite G] in
/-- The relative trace computation behind
{forward}`TauCeti.Perfectoid.exists_dvd_sub_pow_fixedPoints_of_not_dvd_index`: if $`X \in A^G` is
$`Y^p + p Z` with {lean}`Y` and {lean}`Z` power-bounded, then $`[G : H] X \equiv T(Y)^p` modulo
$`p A^\circ`, where $`T(Y) = \sum_{q \in G / H} \operatorname{out}(q) \cdot Y`. -/
private theorem exists_natCast_index_mul_sub_pow_eq {p : ℕ} (hp : p.Prime) (H : Subgroup G)
    [Fintype (G ⧸ H)] {X Y Z : A} (hX : ∀ g : G, g • X = X) (hY : IsPowerBounded Y)
    (hZ : IsPowerBounded Z) (hXYZ : X = Y ^ p + p * Z) :
    ∃ D : A, IsPowerBounded D ∧
      (H.index : A) * X - (∑ q : G ⧸ H, q.out • Y) ^ p = p * D := by
  -- `T(Y) ^ p - ∑ (q.out • Y) ^ p = p E` with `E ∈ A°`.
  obtain ⟨E, hE⟩ := natCast_dvd_sum_pow_sub_sum_pow hp Finset.univ fun q : G ⧸ H ↦
    (⟨q.out • Y, mem_powerBoundedSubring.mpr (hY.smul q.out)⟩ : powerBoundedSubring A)
  have hE' : (∑ q : G ⧸ H, q.out • Y) ^ p - ∑ q : G ⧸ H, (q.out • Y) ^ p = p * (E : A) := by
    simpa using congrArg Subtype.val hE
  refine ⟨∑ q : G ⧸ H, q.out • Z - E, ?_, ?_⟩
  · rw [← mem_powerBoundedSubring]
    exact sub_mem (Subring.sum_mem _ fun q _ ↦ mem_powerBoundedSubring.mpr (hZ.smul q.out))
      E.property
  -- `[G : H] X = ∑ q.out • X = ∑ (q.out • Y) ^ p + p ∑ q.out • Z`.
  have hsum : ∑ q : G ⧸ H, q.out • X = (H.index : A) * X := by
    simp [hX, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hgp (g : G) : g • (p : A) = p := map_natCast (MulSemiringAction.toRingHom G A g) p
  rw [← hsum]
  conv_lhs => enter [1, 2, q]; rw [hXYZ, smul_add, smul_pow', smul_mul', hgp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hE'

/-- *Frobenius surjectivity descends along a subgroup of index prime to {lean}`p`.* Let $`H \le G`
be a subgroup whose index is prime to the prime {lean}`p`, such that every element of $`(A^H)^\circ`
is a {lean}`p`-th power modulo {lean}`p`. Let $`\varpi \in (A^G)^\circ` be a unit of {lean}`A` with
$`\varpi^p \mid p` in $`(A^G)^\circ`. Then every element of $`(A^G)^\circ` is a {lean}`p`-th power
modulo $`\varpi^p`. If $`x = y^p + p z` in $`(A^H)^\circ`, a {lean}`p`-th root of {lean}`x` modulo
$`\varpi^p` is $`c \, T(y)`, where $`T(y) = \sum_{q \in G / H} \operatorname{out}(q) \cdot y` is the
relative trace and $`c` inverts the index modulo {lean}`p`.
-/
theorem exists_dvd_sub_pow_fixedPoints_of_not_dvd_index {p : ℕ} [hp : Fact p.Prime]
    {H : Subgroup G} (hH : ¬p ∣ H.index)
    (hfrob : ∀ x : powerBoundedSubring (FixedPoints.subring A H),
      ∃ y, (p : powerBoundedSubring (FixedPoints.subring A H)) ∣ x - y ^ p)
    {ϖ : powerBoundedSubring (FixedPoints.subring A G)}
    (hϖ : IsUnit ((ϖ : FixedPoints.subring A G) : A))
    (hdvd : ϖ ^ p ∣ (p : powerBoundedSubring (FixedPoints.subring A G)))
    (x : powerBoundedSubring (FixedPoints.subring A G)) : ∃ y, ϖ ^ p ∣ x - y ^ p := by
  classical
  have := Fintype.ofFinite G
  set X : A := ((x : FixedPoints.subring A G) : A)
  have hXG : ∀ g : G, g • X = X := (x : FixedPoints.subring A G).property
  have hXpb : IsPowerBounded X := mem_powerBoundedSubring_fixedPoints.mp x.property
  -- A `p`-th root `y` of `x` modulo `p` in `(Aᴴ)°`, and its relative trace `T`.
  obtain ⟨y, z, hyz⟩ := hfrob ⟨⟨X, fun h ↦ hXG h⟩, mem_powerBoundedSubring_fixedPoints.mpr hXpb⟩
  have hXYZ : X = ((y : FixedPoints.subring A H) : A) ^ p + p * (z : FixedPoints.subring A H) := by
    have h := congrArg (fun t : powerBoundedSubring (FixedPoints.subring A H) ↦
      ((t : FixedPoints.subring A H) : A)) hyz
    push_cast at h
    linear_combination h
  set T : A := ∑ q : G ⧸ H, q.out • ((y : FixedPoints.subring A H) : A)
  have hTG : ∀ g : G, g • T = T :=
    Subgroup.smul_sum_out_smul fun h hh ↦ (y : FixedPoints.subring A H).property ⟨h, hh⟩
  have hTpb : IsPowerBounded T := by
    rw [← mem_powerBoundedSubring]
    exact Subring.sum_mem _ fun q _ ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring_fixedPoints.mp y.property).smul q.out)
  obtain ⟨D, hDpb, hD⟩ := exists_natCast_index_mul_sub_pow_eq hp.out H hXG
    (mem_powerBoundedSubring_fixedPoints.mp y.property)
    (mem_powerBoundedSubring_fixedPoints.mp z.property) hXYZ
  -- Hence `ϖ ^ p ∣ [G : H] x - T ^ p` in `(Aᴳ)°`, and the index can be divided out.
  obtain ⟨e, he⟩ := id hdvd
  have he' : (p : A) =
      ((ϖ : FixedPoints.subring A G) : A) ^ p * ((e : FixedPoints.subring A G) : A) := by
    simpa using congrArg (fun t : powerBoundedSubring (FixedPoints.subring A G) ↦
      ((t : FixedPoints.subring A G) : A)) he
  set T' : powerBoundedSubring (FixedPoints.subring A G) :=
    ⟨⟨T, hTG⟩, mem_powerBoundedSubring_fixedPoints.mpr hTpb⟩
  refine exists_dvd_sub_pow_of_dvd_natCast_mul_sub_pow hp.out hH hdvd (t := T') <|
    (dvd_powerBoundedSubring_fixedPoints_iff (hϖ.pow p)).mpr
      ⟨_, (mem_powerBoundedSubring_fixedPoints.mp e.property).mul hDpb, ?_⟩
  push_cast
  rw [hD, he', mul_assoc]

end FrobeniusModP

section Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

/-- The inclusion $`(A^H)^\circ \to A^\circ` of power-bounded subrings. -/
private def powerBoundedSubringInclusion (H : Subgroup G) :
    powerBoundedSubring (FixedPoints.subring A H) →+* powerBoundedSubring A :=
  ((FixedPoints.subring A H).subtype.comp (powerBoundedSubring _).subtype).codRestrict _
    fun x ↦ mem_powerBoundedSubring.mpr (mem_powerBoundedSubring_fixedPoints.mp x.property)

/-- *Invariants under a subgroup of index prime to {lean}`p`.* Let a finite group {lean}`G` act on a
complete Hausdorff Tate ring {lean}`A` by continuous ring automorphisms, and let $`H \le G` be a
subgroup whose index is prime to {lean}`p`. If the fixed subring $`A^H` is a perfectoid Tate ring,
then so is $`A^G`. -/
theorem IsPerfectoidTateRing.fixedPoints_of_not_dvd_index (H : Subgroup G) (hH : ¬p ∣ H.index)
    [IsPerfectoidTateRing p (FixedPoints.subring A H)] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have := IsPerfectoidTateRing.isUniform p (R := FixedPoints.subring A H)
  obtain ⟨ϖ₀, hϖ₀, hmem⟩ := exists_isPseudoUniformizer_mem_fixedPoints (A := A) G
  have : IsUniform (FixedPoints.subring A G) :=
    Subring.isUniform_of_le (T := FixedPoints.subring A H) (fun _ hx h ↦ hx h) hϖ₀ hmem
  -- A root `ϖ_H ^ (1 / p ^ n)` of a pseudouniformiser of `Aᴴ` with compatible roots, for
  -- `|G| ≤ p ^ n`, gives an invariant pseudouniformiser with `ϖ ^ p ∣ p` in `(Aᴳ)°`.
  obtain ⟨ϖH⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := FixedPoints.subring A H)
  have hn : Nat.card G ≤ p ^ Nat.card G := (Nat.lt_pow_self hp.one_lt).le
  set u := powerBoundedSubringInclusion H (ϖH.rootPB (Nat.card G))
  have hu : IsPseudoUniformizer (u : A) := by
    have h := (ϖH.isPseudoUniformizer_root (Nat.card G)).map
      (φ := (FixedPoints.subring A H).subtype) continuous_subtypeVal
    rwa [← PseudoUniformizerRoots.coe_rootPB] at h
  have hdvd : u ^ p ^ (Nat.card G + 1) ∣ (p : powerBoundedSubring A) := by
    rw [← map_pow, pow_succ, pow_mul, ϖH.rootPB_pow, ← map_natCast (powerBoundedSubringInclusion H)]
    exact map_dvd _ (ϖH.rootPB_pow_dvd 0)
  obtain ⟨ϖ, hϖ, hϖp⟩ := exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast hu hn hdvd
  exact .of_surjective ϖ hϖ hϖp <| exists_dvd_sub_pow_fixedPoints_of_not_dvd_index hH
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
    (hϖ.isUnit.map (FixedPoints.subring A G).subtype) hϖp

/-- *Reduction to a Sylow subgroup.* If the fixed subring $`A^P` of a Sylow {lean}`p`-subgroup
{lean}`P` of {lean}`G` is a perfectoid Tate ring, then so is $`A^G`. -/
theorem IsPerfectoidTateRing.fixedPoints_of_sylow (P : Sylow p G)
    [IsPerfectoidTateRing p (FixedPoints.subring A (P : Subgroup G))] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) :=
  fixedPoints_of_not_dvd_index (P : Subgroup G) P.not_dvd_index

/-- *Invariants under a group of order prime to {lean}`p`.* If {lean}`A` is a perfectoid Tate ring
and {lean}`p` does not divide the order of {lean}`G`, then $`A^G` is a perfectoid Tate ring. -/
theorem IsPerfectoidTateRing.fixedPoints_of_not_dvd_card [IsPerfectoidTateRing p A]
    (hG : ¬p ∣ Nat.card G) : IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  -- The trivial subgroup fixes everything, so its fixed subring is `A`.
  let e : A ≃+* FixedPoints.subring A (⊥ : Subgroup G) :=
    Subring.topEquiv.symm.trans (RingEquiv.subringCongr (fixedPoints_subring_bot A G).symm)
  have := IsPerfectoidTateRing.of_ringEquiv (p := p) e (continuous_id.subtype_mk _)
    continuous_subtypeVal
  exact fixedPoints_of_not_dvd_index ⊥ (by rwa [Subgroup.index_bot])

/-- *Invariants in characteristic {lean}`p`.* A perfectoid Tate ring of characteristic {lean}`p` is
perfect, and the {lean}`p`-th root of an invariant element is invariant, so for every finite group
{lean}`G` the fixed subring $`A^G` is a perfectoid Tate ring. -/
theorem IsPerfectoidTateRing.fixedPoints_of_charP [CharP A p] [IsPerfectoidTateRing p A] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  have := IsPerfectoidTateRing.perfectRing (p := p) (R := A)
  exact .of_perfectRing

end Perfectoid

end TauCeti.Perfectoid
