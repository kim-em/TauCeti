/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Neat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Congruence
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.RingTheory.RootsOfUnity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Neatness from congruences at two primes

Let $`A` be a subring of a field $`K` and $`g \in \operatorname{GL}_n(A)`. Suppose that $`g` reduces
to an element of $`q`-power order in a ring of characteristic $`q`, and to an element of $`q'`-power
order in a ring of characteristic $`q'`, for distinct primes $`q` and $`q'`. Then $`g` is neat in
$`\operatorname{GL}_n(K)`: its eigenvalues in $`K` generate a torsion-free subgroup of $`K^x`.

The eigenvalues of $`g` and their inverses are integral over $`A`
({name}`Matrix.isIntegral_of_hasEigenvalue_map`). Choose a prime $`P` of the integral closure $`C`
of $`A` in $`K` lying over a maximal ideal of $`A` that contains the kernel of the reduction of
characteristic $`q`. With $`N = q^a` and $`g^N \equiv 1`, the characteristic polynomial of $`g^N` is
$`(X - 1)^n` modulo $`P`, so every eigenvalue $`\lambda` satisfies $`\lambda^N \equiv 1 \pmod{P}`
({name}`Matrix.sub_one_mem_of_aeval_charpoly_eq_zero`), and hence so does every element of the group
they generate. A root of unity of $`C` congruent to $`1` modulo $`P` has $`q`-power order, since
$`q \in P` and $`C` is a domain ({name}`TauCeti.exists_pow_prime_pow_eq_one_of_sub_one_mem`). So a
root of unity in the eigenvalue group has both $`q`-power and $`q'`-power order, and is $`1`.

This is the elementwise criterion behind the neatness of a compact open level $`K = \prod_v K_v` of
an adelic group two of whose factors $`K_v`, $`K_{v'}` are pro-$`q` and pro-$`q'` groups for
distinct residue characteristics $`q \ne q'`, for instance pro-$`v` Iwahori subgroups. Applying it
to an element of an arithmetic intersection $`G(F) \cap x K x^{-1}` takes a further step, not
carried out here: the element must first be conjugated into $`\operatorname{GL}_n` of a ring that is
integral at $`v` and at $`v'`, whose reductions at $`v` and $`v'` then have $`q`-power and
$`q'`-power order. A single such factor does not suffice:
$`\begin{pmatrix} 1 & 1 \\ -3 & -2 \end{pmatrix} \in \operatorname{GL}_2(\mathbb{Z})` is upper
unitriangular modulo $`3` and has order $`3`.

## Main results

* {forward}`TauCeti.isNeat_toLin_map_of_pow_eq_one`: an element of $`\operatorname{GL}_n(A)` whose
  reductions in characteristics $`q \ne q'` have $`q`-power and $`q'`-power order is neat in
  $`\operatorname{GL}_n(K)`.
* {forward}`TauCeti.isNeat_toLin_map_of_isPGroup`: the same for every element of a subgroup of
  $`\operatorname{GL}_n(A)` whose two reductions are a $`q`-group and a $`q'`-group.
* {forward}`TauCeti.isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup`: an element of
  $`\operatorname{GL}_n(A)` that is upper unitriangular modulo two ideals of residue characteristics
  $`q \ne q'` is neat.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, _Potential automorphy over CM fields_, Ann. of Math. 197 (2023),
  §6.5.1, Lemma 6.5.2 and its proof.
* J. S. Milne, _Introduction to Shimura varieties_, §3, p. 34.
-/

public section

namespace TauCeti

open LinearMap.GeneralLinearGroup Matrix.GeneralLinearGroup Polynomial

section Neat

variable {n A K : Type*} [Fintype n] [DecidableEq n] [CommRing A] [Field K] [Algebra A K]

/-- The units of the integral closure {name}`C` of {lean}`A` in {lean}`K` whose {lean}`N`-th power
is congruent to $`1` modulo the ideal {lean}`P` of {name}`C`, as a subgroup of $`K^x`. -/
private noncomputable def congruenceUnits (P : Ideal (integralClosure A K)) (N : ℕ) :
    Subgroup Kˣ :=
  ((rootsOfUnity N (integralClosure A K ⧸ P)).comap
    (Units.map (Ideal.Quotient.mk P).toMonoidHom)).map
      (Units.map (integralClosure A K).val.toMonoidHom)

/-- An element of $`K^x` lies in {lean}`congruenceUnits P N` exactly when it is a unit $`u` of the
integral closure with $`u^N \equiv 1` modulo {lean}`P`. -/
private theorem mem_congruenceUnits_iff {P : Ideal (integralClosure A K)} {N : ℕ} {z : Kˣ} :
    z ∈ congruenceUnits P N ↔ ∃ u : (integralClosure A K)ˣ,
      (u : integralClosure A K) ^ N - 1 ∈ P ∧
        Units.map (integralClosure A K).val.toMonoidHom u = z := by
  rw [congruenceUnits, Subgroup.mem_map]
  refine exists_congr fun u ↦ and_congr_left' ?_
  simp [mem_rootsOfUnity, Units.ext_iff, ← Ideal.Quotient.eq]

/-- If {lean}`g` reduces under {lean}`f` to an element killed by {lean}`N`, then its eigenvalue
group lies in the units of the integral closure whose {lean}`N`-th power is $`1` modulo any prime
{lean}`P` over $`\ker f`. -/
private theorem eigenvalueSubgroup_le_congruenceUnits {B : Type*} [CommRing B] {f : A →+* B}
    {g : GL n A} {N : ℕ} (hg : map f g ^ N = 1) {P : Ideal (integralClosure A K)} [P.IsPrime]
    (hP : RingHom.ker f ≤ P.under A) :
    eigenvalueSubgroup (toLin (map (algebraMap A K) g)) ≤ congruenceUnits P N := by
  rw [eigenvalueSubgroup_le_iff]
  intro μ hμ
  -- The image of `h ∈ GLₙ(A)` acts on `Kⁿ` as the matrix of `h` mapped to `K`.
  have hlin (h : GL n A) : (toLin (map (algebraMap A K) h) : Module.End K (n → K)) =
      ((h : Matrix n n A).map (algebraMap A K)).mulVecLin := by
    rw [coe_toLin]
    exact congrArg Matrix.mulVecLin
      (Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j h)
  -- `μ` and `μ⁻¹` are eigenvalues of `g` and `g⁻¹`, hence integral over `A`.
  have hint : ∀ {h : GL n A} {ν : Kˣ},
      Module.End.HasEigenvalue (toLin (map (algebraMap A K) h) : Module.End K (n → K)) ν →
        (ν : K) ∈ integralClosure A K := fun hν ↦ by
    rw [hlin] at hν
    exact (mem_integralClosure_iff A K).mpr (Matrix.isIntegral_of_hasEigenvalue_map hν)
  have hμinv : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) g⁻¹) : Module.End K (n → K)) (μ⁻¹ : Kˣ) := by
    rw [map_inv, map_inv, hasEigenvalue_inv_iff, inv_inv]
    exact hμ
  let u : (integralClosure A K)ˣ :=
    ⟨⟨μ, hint hμ⟩, ⟨(μ⁻¹ : Kˣ), hint hμinv⟩, Subtype.ext μ.mul_inv, Subtype.ext μ.inv_mul⟩
  refine mem_congruenceUnits_iff.mpr ⟨u, ?_, Units.ext (by simp [u])⟩
  -- `μ ^ N` is an eigenvalue of `g ^ N`, which reduces to `1`.
  have hμN : Module.End.HasEigenvalue
      (toLin (map (algebraMap A K) (g ^ N)) : Module.End K (n → K)) ((μ : K) ^ N) := by
    rw [map_pow, map_pow]
    exact hμ.pow N
  have hroot : aeval ((u : integralClosure A K) ^ N) ((g ^ N : GL n A) : Matrix n n A).charpoly =
      0 := by
    rw [hlin] at hμN
    exact Subtype.val_injective (by
      simpa [aeval_subalgebra_coe] using Matrix.aeval_charpoly_eq_zero_of_hasEigenvalue_map hμN)
  have hM : ((g ^ N : GL n A) : Matrix n n A).map f = 1 := by
    ext i j
    rw [Matrix.map_apply, ← Matrix.GeneralLinearGroup.map_apply, map_pow, hg, Units.val_one]
  rw [← Units.val_pow_eq_pow_val]
  exact Matrix.sub_one_mem_of_aeval_charpoly_eq_zero hM hP hroot

/-- An element of finite order of {lean}`congruenceUnits P N`, for a proper ideal {lean}`P`
containing a prime {lean}`q`, has order dividing $`N \cdot q^k` for some $`k`. -/
private theorem exists_pow_mul_prime_pow_eq_one {P : Ideal (integralClosure A K)} (hP : P ≠ ⊤)
    {q : ℕ} (hq : q.Prime) (hqP : (q : integralClosure A K) ∈ P) {N : ℕ} {z : Kˣ}
    (hz : z ∈ congruenceUnits P N) (hfin : IsOfFinOrder z) : ∃ k, z ^ (N * q ^ k) = 1 := by
  obtain ⟨u, hmem, rfl⟩ := mem_congruenceUnits_iff.mp hz
  have hι : Function.Injective (Units.map (integralClosure A K).val.toMonoidHom) :=
    Units.map_injective Subtype.val_injective
  have hm : orderOf u ≠ 0 :=
    (orderOf_injective _ hι u ▸ hfin.orderOf_pos).ne'
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_eq_one_of_sub_one_mem hP hq hqP hm
    (by simp [pow_right_comm _ N, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one])
    hmem
  have hu1 : u ^ (N * q ^ k) = 1 :=
    Units.ext (by simp [pow_mul, hk])
  exact ⟨k, by rw [← map_pow, hu1, map_one]⟩

variable [FaithfulSMul A K]

/-- *Neatness from congruences at two primes.* Let {lean}`A` be a subring of a field {lean}`K` and
$`g \in \operatorname{GL}_n(A)`. If {lean}`g` reduces under {lean}`f` to an element of
{lean}`q`-power order in a ring of characteristic {lean}`q`, and under {lean}`f'` to an element of
{lean}`q'`-power order in a ring of characteristic {lean}`q'`, for distinct primes $`q \ne q'`, then
{lean}`g` is neat in $`\operatorname{GL}_n(K)`. -/
theorem isNeat_toLin_map_of_pow_eq_one {B B' : Type*} [CommRing B] [CommRing B'] {q q' : ℕ}
    [hq : Fact q.Prime] [hq' : Fact q'.Prime] (hqq' : q ≠ q') [CharP B q] [CharP B' q']
    {f : A →+* B} {f' : A →+* B'} {g : GL n A} {a a' : ℕ} (hg : map f g ^ q ^ a = 1)
    (hg' : map f' g ^ q' ^ a' = 1) : IsNeat (toLin (map (algebraMap A K) g)) := by
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one hq.out.ne_one
  have : Nontrivial B' := CharP.nontrivial_of_char_ne_one hq'.out.ne_one
  -- Primes of the integral closure `C` of `A` in `K` over the kernels of `f` and `f'`, which
  -- contain `q` and `q'`.
  have hC : Function.Injective (algebraMap A (integralClosure A K)) := fun x y h ↦
    FaithfulSMul.algebraMap_injective A K (by simpa using congrArg Subtype.val h)
  have hprime {I : Ideal A} (hI : I ≠ ⊤) :
      ∃ P : Ideal (integralClosure A K), P.IsPrime ∧ I ≤ P.under A := by
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨P, hP, hPu⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hC]; exact bot_le)
    exact ⟨P, hP.isPrime, hPu ▸ hle⟩
  obtain ⟨P, hP, hfP⟩ := hprime (RingHom.ker_ne_top f)
  obtain ⟨P', hP', hfP'⟩ := hprime (RingHom.ker_ne_top f')
  have hqP : (q : integralClosure A K) ∈ P := by
    simpa using hfP (show (q : A) ∈ RingHom.ker f by simp)
  have hqP' : (q' : integralClosure A K) ∈ P' := by
    simpa using hfP' (show (q' : A) ∈ RingHom.ker f' by simp)
  refine isNeat_iff.mpr fun z hz hfin ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_mul_prime_pow_eq_one hP.ne_top hq.out hqP
    (eigenvalueSubgroup_le_congruenceUnits hg hfP hz) hfin
  obtain ⟨k', hk'⟩ := exists_pow_mul_prime_pow_eq_one hP'.ne_top hq'.out hqP'
    (eigenvalueSubgroup_le_congruenceUnits hg' hfP' hz) hfin
  -- The order of `z` divides a power of `q` and a power of `q'`, so it is `1`.
  rw [← pow_add] at hk hk'
  have hcop : (q ^ (a + k)).Coprime (q' ^ (a' + k')) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq.out hq'.out).mpr hqq')
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd
    (hcop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hk)) (orderOf_dvd_of_pow_eq_one hk'))

/-- *Neatness from two pro-$`p` reductions.* Let {lean}`A` be a subring of a field {lean}`K` and
{lean}`Γ` a subgroup of $`\operatorname{GL}_n(A)` whose reduction under {lean}`f`, into a ring of
characteristic {lean}`q`, is a {lean}`q`-group, and whose reduction under {lean}`f'`, into a ring of
characteristic {lean}`q'`, is a {lean}`q'`-group, for distinct primes $`q \ne q'`. Then every
element of {lean}`Γ` is neat in $`\operatorname{GL}_n(K)`. -/
theorem isNeat_toLin_map_of_isPGroup {B B' : Type*} [CommRing B] [CommRing B'] {q q' : ℕ}
    [Fact q.Prime] [Fact q'.Prime] (hqq' : q ≠ q') [CharP B q] [CharP B' q'] {f : A →+* B}
    {f' : A →+* B'} {Γ : Subgroup (GL n A)} (hΓ : IsPGroup q (Γ.map (map f)))
    (hΓ' : IsPGroup q' (Γ.map (map f'))) {g : GL n A} (hg : g ∈ Γ) :
    IsNeat (toLin (map (algebraMap A K) g)) := by
  obtain ⟨a, ha⟩ := hΓ ⟨map f g, Subgroup.mem_map_of_mem _ hg⟩
  obtain ⟨a', ha'⟩ := hΓ' ⟨map f' g, Subgroup.mem_map_of_mem _ hg⟩
  exact isNeat_toLin_map_of_pow_eq_one hqq' (congrArg Subtype.val ha) (congrArg Subtype.val ha')

end Neat

section UpperUnitriangular

variable {n A K : Type*} [Fintype n] [LinearOrder n] [CommRing A] [Field K] [Algebra A K]
  [FaithfulSMul A K]

/-- *Two pro-$`p` Iwahori congruences force neatness.* Let {lean}`A` be a subring of a field
{lean}`K`, and {lean}`I`, {lean}`I'` ideals of {lean}`A` whose quotients have distinct prime
characteristics $`q \ne q'`. An element of $`\operatorname{GL}_n(A)` that is upper unitriangular
modulo {lean}`I` and modulo {lean}`I'` is neat in $`\operatorname{GL}_n(K)`. -/
theorem isNeat_toLin_map_of_mem_upperUnitriangularCongruenceSubgroup {q q' : ℕ} [Fact q.Prime]
    [Fact q'.Prime] (hqq' : q ≠ q') {I I' : Ideal A} [CharP (A ⧸ I) q] [CharP (A ⧸ I') q']
    {g : GL n A} (hg : g ∈ upperUnitriangularCongruenceSubgroup n I)
    (hg' : g ∈ upperUnitriangularCongruenceSubgroup n I') :
    IsNeat (toLin (map (algebraMap A K) g)) := by
  obtain ⟨a, ha⟩ := isPGroup_upperUnitriangularGroup (p := q)
    ⟨_, map_mem_upperUnitriangularGroup_iff.mpr hg⟩
  obtain ⟨a', ha'⟩ := isPGroup_upperUnitriangularGroup (p := q')
    ⟨_, map_mem_upperUnitriangularGroup_iff.mpr hg'⟩
  exact isNeat_toLin_map_of_pow_eq_one hqq' (congrArg Subtype.val ha) (congrArg Subtype.val ha')

end UpperUnitriangular

end TauCeti
