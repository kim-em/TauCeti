/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Int.LinearCongruence
import TauCeti.RingTheory.Coprime.Lemmas
public import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The double coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` at an index
supported on the level

{module}`TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition` supplies the $`p` upper-triangular
matrices {name}`HeckeRing.GL2.upperTriRep` $`(p, b) = \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`,
and {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri` builds an operator on
$`M_k(\Gamma_1(N))` by slashing against them and summing. Nothing so far says that this family _is_
the double coset of $`\operatorname{diag}(1, p)`, and without that the classical operator and the
abstract Hecke ring's operator are two unrelated objects. This file proves the missing statement,
whenever every prime factor of $`p` divides $`N`:

$`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N) = \bigcup_{b < p} \Gamma_1(N) \cdot \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`,

a disjoint union of *right* cosets — the handedness Shimura's slash sum needs
(the basic slash-operator file).

## Why the index must be supported on the level, and where that enters

Only the inclusion $`\subseteq` uses it. An element of the double coset is
$`\gamma_1 \cdot \operatorname{diag}(1, p) \cdot \gamma_2`, and since the left factor is absorbed by
the coset, the content is that $`\operatorname{diag}(1, p) \cdot \gamma_2` lies in one of the $`p`
right cosets. Writing {forward_lean}`γ₂ = !![a, b; c, d]`, the candidate is

$`\operatorname{diag}(1, p) \cdot \gamma_2 = \begin{pmatrix} a & m \\ p c & d - c j \end{pmatrix} \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`,

which asks for $`p \mid b - a j` — solvable for $`j` because $`a` is invertible modulo $`p`. That is
where the level enters: $`\gamma_2 \in \Gamma_1(N)` gives $`a \equiv 1 (\operatorname{mod}(N))`, so
$`a` is coprime to $`N`, and the hypothesis
{forward_lean}`(p : ℕ).primeFactors ⊆ (N : ℕ).primeFactors` promotes that to coprimality with $`p`.
The new left factor lands back in $`\Gamma_1(N)` because $`N \mid c` makes both $`p c \equiv 0` and
$`d - c j \equiv d \equiv 1` modulo $`N`.

The hypothesis is {forward_lean}`(p : ℕ).primeFactors ⊆ (N : ℕ).primeFactors` rather than
$`p \mid N` because the prime powers $`p = q^r` with $`q \mid N` are exactly the indices the
bad-prime operators $`T_{q^r} = U_q^r` need, and they need not divide $`N`. Divisibility is the
special case, by {name}`Nat.primeFactors_mono`.

Failure is known when $`p` is prime and $`p \nmid N`: the double coset then has $`p + 1` right
cosets, the extra one represented by
$`\begin{pmatrix} m & n \\ N & p \end{pmatrix} \cdot \operatorname{diag}(p, 1)` for any
$`m p - n N = 1` (Diamond–Shurman, Proposition 5.2.1). That case is proved in
{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets` by
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets")}`HeckeRing.GL2.doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`.

The reverse inclusion needs no hypothesis on the index:
$`\begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} = \operatorname{diag}(1, p) \cdot T^b` and every
power of {forward_lean}`T = !![1, 1; 0, 1]` lies in $`\Gamma_1(N)`.

## Main definitions

* {forward}`HeckeRing.GL2.diagCosetGamma1`: the double coset of $`\operatorname{diag}(1, p)` in the
  Hecke triple of $`\Gamma_1(N)`, an element of
  $`\operatorname{HeckeCoset}(\Delta_0(N), \Gamma_1(N), \Gamma_1(N))`.

## Main results

* {forward}`HeckeRing.GL2.natDiagGL_one_mem_Delta0`, {forward}`HeckeRing.GL2.coe_natDiagGL_one`,
  {forward}`HeckeRing.GL2.coe_natDiagGL_one_eq_map`, and
  {forward}`HeckeRing.GL2.coe_map_natDiagGL_one`: $`\operatorname{diag}(1, p)` lies in
  $`\Delta_0(N)` at every level, and its matrix over $`\mathbb{Q}` (also as the image of an integer
  matrix) and $`\mathbb{R}`.
* {forward}`HeckeRing.GL2.natDiagGL_one_zero`, {forward}`HeckeRing.GL2.natDiagGL_one_one`:
  $`\operatorname{diag}(1, 0)` (the junk value) and $`\operatorname{diag}(1, 1)` are the identity.
* {forward}`HeckeRing.GL2.natDiagGL_mul_mapGL_T_zpow`:
  $`\operatorname{diag}(1, p) \cdot T^b = \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`, the reverse
  inclusion in one line.
* {forward}`HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul_of_dvd`: the factorisation
  $`\operatorname{diag}(1, p) \cdot \gamma = \delta \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`
  with $`\delta \in \Gamma_1(N)`, at any offset $`j` with $`p \mid b - a j`;
  {forward}`HeckeRing.GL2.exists_mem_Gamma1_natDiagGL_mul` chooses such an offset from
  {forward_lean}`(p : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`, and is the forward inclusion.
* {forward}`HeckeRing.GL2.op_upperTriRep_smul_injective`: the $`p` right cosets are pairwise
  distinct, so the union is disjoint. Stated for an arbitrary subgroup of
  $`\operatorname{SL}_2(\mathbb{Z})`, since only integrality is used.
* {name}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets_of_forall_exists`: the general criterion
  turning forward factorizations and reverse witnesses into a right-coset decomposition.
* {forward}`HeckeRing.GL2.doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL`: the chosen
  representative of {forward_lean (ns := HeckeRing.GL2)}`diagCosetGamma1 N p` has the canonical
  double coset.
* {forward}`HeckeRing.GL2.doubleCoset_natDiagGL_eq_iUnion_rightCosets`: the decomposition itself,
  and {forward}`HeckeRing.GL2.doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets` the same
  statement read at the chosen representative of
  {forward_lean (ns := HeckeRing.GL2)}`diagCosetGamma1 N p`, which is the shape the slash sum of
  {module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence` consumes.

## Provenance

No code is transcribed. The statement generalises Diamond–Shurman Proposition 5.2.1 in the bad-prime
case, proved here directly for this repository's own representative families
{name}`HeckeRing.GLn.natDiagGL` and {forward_lean (ns := HeckeRing.GL2)}`upperTriRep`, rather than
for transcribed matrices. The AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0)
organises the same case as the $`p \mid N` branch of its Hecke operator $`T_p` for all primes $`p`
(in its GL2 Hecke-operator file), on the operator rather than the coset side; the coset statement
below is what identifies the two, and is proved from the group law here.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.2.1.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4–3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup DoubleCoset HeckeRing.GLn

open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable {N p : ℕ}

/-- $`\operatorname{diag}(1, p) \in \Delta_0(N)`, for every level {lean}`N`: the upper-left entry is
$`1`, a unit modulo anything. This is {name}`natDiagGL_mem_Delta0_of_coprime` with its hypothesis
discharged. -/
lemma natDiagGL_one_mem_Delta0 (N p : ℕ) : natDiagGL 2 ![1, p] ∈ Delta0 N :=
  natDiagGL_mem_Delta0_of_coprime N ![1, p] fun _ ↦ by simp

/-- The junk branch of {name}`natDiagGL` at $`\operatorname{diag}(1, 0)`: it is the identity. -/
lemma natDiagGL_one_zero : natDiagGL 2 ![1, 0] = 1 :=
  natDiagGL_of_not_pos 2 fun h ↦ by simpa using h 1

/-- $`\operatorname{diag}(1, 1)` is the identity. -/
@[simp]
lemma natDiagGL_one_one : natDiagGL 2 ![1, 1] = 1 :=
  (congrArg (natDiagGL 2) (by ext i; fin_cases i <;> rfl)).trans (natDiagGL_one 2)

/-- The matrix of $`\operatorname{diag}(1, p)`, for $`0 < p`. -/
lemma coe_natDiagGL_one (hp : 0 < p) :
    (↑(natDiagGL 2 ![1, p]) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; 0, (p : ℚ)] := by
  rw [natDiagGL_coe 2 ![1, p] fun i ↦ by fin_cases i <;> simp [hp]]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of $`\operatorname{diag}(1, p)` as the image of an integer matrix, for $`0 < p`: the
shape the integral-witness API ({name}`HeckeRing.GLn.mapGL_mul_coe_eq_intMatrix`) consumes. -/
lemma coe_natDiagGL_one_eq_map (hp : 0 < p) :
    (↑(natDiagGL 2 ![1, p]) : Matrix (Fin 2) (Fin 2) ℚ) =
      (!![1, 0; 0, (p : ℤ)]).map (Int.cast : ℤ → ℚ) := by
  rw [coe_natDiagGL_one hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The real matrix obtained by mapping $`\operatorname{diag}(1, p)` from
$`\operatorname{GL}_2(\mathbb{Q})`, for nonzero {lean}`p`. -/
@[simp] lemma coe_map_natDiagGL_one [NeZero p] :
    (↑(natDiagGL 2 ![1, p]) : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ) =
      !![1, 0; 0, (p : ℝ)] := by
  ext i j
  rw [coe_natDiagGL_one (Nat.pos_of_neZero p)]
  fin_cases i <;> fin_cases j <;> simp

/-- *The Hecke double coset of $`\operatorname{diag}(1, p)` at level $`\Gamma_1(N)`.* For
$`p \mid N` this is the coset whose slash sum is the classical $`T_p = U_p`; the identification is
{forward}`doubleCoset_natDiagGL_eq_iUnion_rightCosets`, and its operator form lives in
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.DoubleCoset`. -/
noncomputable def diagCosetGamma1 (N p : ℕ) :
    HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) :=
  HeckeCoset.mk _ _ ⟨natDiagGL 2 ![1, p], natDiagGL_one_mem_Delta0 N p⟩

/-- Defining equation for the sealed definition {name}`diagCosetGamma1`. -/
lemma diagCosetGamma1_def (N p : ℕ) :
    diagCosetGamma1 N p = HeckeCoset.mk ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      ⟨natDiagGL 2 ![1, p], natDiagGL_one_mem_Delta0 N p⟩ := (rfl)

/-- The underlying set of {lean}`diagCosetGamma1 N p` is the double coset of
$`\operatorname{diag}(1, p)`. -/
@[simp] lemma diagCosetGamma1_toSet (N p : ℕ) :
    (diagCosetGamma1 N p).toSet =
      doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) :=
  HeckeCoset.toSet_mk _

/-- The rational matrix of a power of the translation matrix $`T`. -/
private lemma coe_mapGL_T_zpow (n : ℤ) :
    (↑(mapGL ℚ (ModularGroup.T ^ n)) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, (n : ℚ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapGL_coe_matrix, ModularGroup.coe_T_zpow, -map_zpow]

/-- *$`\operatorname{diag}(1, p) \cdot T^b = \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`.* Right
multiplication by the {lean}`b`-th power of the translation matrix moves
$`\operatorname{diag}(1, p)` onto the {lean}`b`-th upper-triangular representative; this is the
reverse inclusion of the coset decomposition below. -/
lemma natDiagGL_mul_mapGL_T_zpow (b : Fin p) :
    natDiagGL 2 ![1, p] * mapGL ℚ (ModularGroup.T ^ (b : ℤ)) = upperTriRep p b := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_natDiagGL_one b.pos, coe_mapGL_T_zpow, coe_upperTriRep,
    Matrix.mul_fin_two]
  norm_num

/-- *The forward factorisation, at a prescribed offset.* If $`\gamma \in \Gamma_1(N)` and the offset
$`j < p` satisfies $`p \mid b - a j` for {forward_lean}`γ = !![a, b; c, d]`, then
$`\operatorname{diag}(1, p) \cdot \gamma` lies in the right coset
$`\Gamma_1(N) \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`: explicitly

$`\operatorname{diag}(1, p) \cdot \gamma = \begin{pmatrix} a & m \\ p c & d - c j \end{pmatrix} \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`,
where $`b - a j = p m`.

The divisibility on the offset is the only arithmetic input, and it is where the two branches of
Diamond–Shurman's Proposition 5.2.1 differ: when every prime factor of {lean}`p` divides {lean}`N`,
every $`\gamma \in \Gamma_1(N)` admits such a {lean}`j`
({forward}`exists_mem_Gamma1_natDiagGL_mul`), while at a prime $`p \nmid N` only those with
$`p \nmid a` do, the rest needing the further coset of
{Lean.Doc.module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets`. -/
lemma exists_mem_Gamma1_natDiagGL_mul_of_dvd {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) {j : ℕ}
    (hjlt : j < p) (hj : (p : ℤ) ∣ γ 0 1 - γ 0 0 * j) :
    ∃ δ ∈ Gamma1 N, natDiagGL 2 ![1, p] * mapGL ℚ γ = mapGL ℚ δ * upperTriRep p ⟨j, hjlt⟩ := by
  obtain ⟨hc, hd⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγ
  obtain ⟨m, hm⟩ := hj
  -- the new left factor: its determinant is `a d − b c = 1`, and `N ∣ c` keeps it in `Γ₁(N)`
  have hdet : det !![γ 0 0, m; p * γ 1 0, γ 1 1 - γ 1 0 * j] = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination γ.fin_two_mul_sub_mul_eq_one + γ 1 0 * hm
  obtain ⟨δ, e00, e01, e10, e11⟩ : ∃ δ : SL(2, ℤ), δ 0 0 = γ 0 0 ∧ δ 0 1 = m ∧
      δ 1 0 = p * γ 1 0 ∧ δ 1 1 = γ 1 1 - γ 1 0 * j := by
    refine ⟨.mk _ hdet, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨δ, mem_Gamma1_iff_dvd_lowerRow.mpr ?_, ?_⟩
  · rw [e10, e11, sub_right_comm]
    exact ⟨hc.mul_left _, hd.sub (hc.mul_right _)⟩
  · refine Units.ext ?_
    push_cast [coe_natDiagGL_one (Nat.zero_lt_of_lt hjlt), coe_upperTriRep,
      coe_mapGL_int_rat_fin_two, Matrix.mul_fin_two, e00, e01, e10, e11, eq_add_of_sub_eq hm]
    congrm !![?_, ?_; ?_, ?_] <;> ring1

/-- *The upper-left entry of a level-{lean}`N` element is invertible modulo an index supported on
the level.* If every prime factor of {lean}`p` divides {lean}`N` and
$`a \equiv 1 (\operatorname{mod}(N))`, then {lean}`a` is coprime to {lean}`p`: a common prime factor
$`q` of {lean}`a` and {lean}`p` would divide {lean}`N`, hence $`a - 1`, hence $`1`. -/
private lemma isCoprime_of_primeFactors_subset (hp : 0 < p)
    (hpN : p.primeFactors ⊆ N.primeFactors) {a : ℤ} (ha : (N : ℤ) ∣ a - 1) :
    IsCoprime a (p : ℤ) := by
  obtain ⟨c, hc⟩ := ha
  have haN : IsCoprime a (N : ℤ) := by
    have ha_eq : a = 1 + (N : ℤ) * c := by linarith
    rw [ha_eq]
    exact isCoprime_one_left.add_mul_left_left c
  exact haN.of_primeFactors_subset hp hpN

/-- *The offset exists whenever the level controls the index.* For {lean}`p` with every prime factor
dividing {lean}`N` and for $`a \equiv 1 (\operatorname{mod}(N))`, the congruence
$`a \cdot j \equiv b(\operatorname{mod}(p))` has a solution $`j < p`, because {lean}`a` is then
invertible modulo {lean}`p`.

This is the arithmetic input of the forward inclusion below, isolated from the matrix
bookkeeping. -/
private lemma exists_offset_of_primeFactors_subset (hp : 0 < p)
    (hpN : p.primeFactors ⊆ N.primeFactors) {a b : ℤ} (ha : (N : ℤ) ∣ a - 1) :
    ∃ j : ℕ, j < p ∧ (p : ℤ) ∣ b - a * j := by
  have hgcd : Int.gcd a p = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_primeFactors_subset hp hpN ha)
  obtain ⟨r, hr0, hrlt, hr⟩ := Int.exists_nonneg_lt_and_dvd_mul_sub a b p hp hgcd
  refine ⟨r.toNat, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg hr0]
    simpa only [neg_sub] using dvd_neg.mpr hr

/-- *The forward factorisation at an index supported on the level.* If every prime factor of
{lean}`p` divides {lean}`N`, then for $`\gamma \in \Gamma_1(N)` the product
$`\operatorname{diag}(1, p) \cdot \gamma` lies in one of the {lean}`p` right cosets
$`\Gamma_1(N) \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`. -/
lemma exists_mem_Gamma1_natDiagGL_mul (hp : 0 < p) (hpN : p.primeFactors ⊆ N.primeFactors)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    ∃ j : Fin p, ∃ δ ∈ Gamma1 N, natDiagGL 2 ![1, p] * mapGL ℚ γ = mapGL ℚ δ * upperTriRep p j := by
  -- the offset solves `a j ≡ b (mod p)` for `γ = !![a, b; c, d]`, from the level congruence
  -- `a ≡ 1 (mod N)` on the upper-left entry, read in `ℤ`
  obtain ⟨j, hjlt, hj⟩ := exists_offset_of_primeFactors_subset hp hpN (b := γ 0 1) <|
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp <|
      Int.cast_one.trans ((Gamma1_mem N γ).mp hγ).1.symm
  exact ⟨⟨j, hjlt⟩, exists_mem_Gamma1_natDiagGL_mul_of_dvd hγ hjlt hj⟩

/-- *The {lean}`p` right cosets are pairwise distinct.* If
$`\Gamma \cdot \begin{pmatrix} 1 & j_1 \\ 0 & p \end{pmatrix} = \Gamma \cdot \begin{pmatrix} 1 & j_2 \\ 0 & p \end{pmatrix}`
for a subgroup $`\Gamma` of $`\operatorname{SL}_2(\mathbb{Z})`, then $`j_1 = j_2`: the comparison
matrix has upper-left entry $`1` and upper-right entry $`(j_2 - j_1)/p`, and integrality forces
$`p \mid j_2 - j_1`, which two offsets below {lean}`p` can only satisfy by being equal.

Only integrality of $`\Gamma` is used, so no congruence condition and no divisibility appear. -/
theorem op_upperTriRep_smul_injective {G : Subgroup SL(2, ℤ)} :
    Function.Injective fun j : Fin p ↦
      MulOpposite.op (upperTriRep p j) • ((G.map (mapGL ℚ)) : Set (GL (Fin 2) ℚ)) := by
  intro j₁ j₂ h
  obtain ⟨σ, -, hσ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff _).mp h)
  have hmul : (mapGL ℚ σ : GL (Fin 2) ℚ) * upperTriRep p j₁ = upperTriRep p j₂ := by
    rw [hσ, inv_mul_cancel_right]
  have hmat : (↑(mapGL ℚ σ) : Matrix (Fin 2) (Fin 2) ℚ) * !![1, (j₁ : ℚ); 0, (p : ℚ)] =
      !![1, (j₂ : ℚ); 0, (p : ℚ)] := by
    rw [← coe_upperTriRep, ← coe_upperTriRep, ← Units.val_mul, hmul]
  rw [coe_mapGL_int_rat_fin_two, Matrix.mul_fin_two] at hmat
  have h00 : (σ 0 0 : ℤ) = 1 := by simpa using congrFun (congrFun hmat 0) 0
  have h01 : ((σ 0 0 : ℤ) : ℚ) * (j₁ : ℚ) + ((σ 0 1 : ℤ) : ℚ) * (p : ℚ) = (j₂ : ℚ) := by
    simpa using congrFun (congrFun hmat 0) 1
  rw [h00] at h01
  have key : (j₂ : ℤ) - (j₁ : ℤ) = σ 0 1 * p := by
    have hQ : ((j₂ : ℤ) : ℚ) - ((j₁ : ℤ) : ℚ) = ((σ 0 1 * p : ℤ) : ℚ) := by
      push_cast at h01 ⊢
      linarith
    exact_mod_cast hQ
  have hdvd : (p : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) := ⟨σ 0 1, by rw [key]; ring⟩
  have habs : |(j₂ : ℤ) - (j₁ : ℤ)| < (p : ℤ) := by
    have _ := j₁.isLt
    have _ := j₂.isLt
    rw [abs_lt]
    omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  exact Fin.ext (by omega)

/-- *The $`T_p` double coset at an index supported on the level is the union of the {lean}`p`
upper-triangular right cosets.*
$`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N) = \bigcup_{j < p} \Gamma_1(N) \cdot \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix}`,
whenever every prime factor of {lean}`p` divides {lean}`N` — Diamond–Shurman's Proposition 5.2.1 in
the bad-prime case, and its extension to the prime powers $`q^r` with $`q \mid N`.

The inclusion $`\supseteq` is {name}`natDiagGL_mul_mapGL_T_zpow` and needs no hypothesis on the
index; the inclusion $`\subseteq` is {name}`exists_mem_Gamma1_natDiagGL_mul` and is where the
hypothesis enters. That the union is disjoint is {name}`op_upperTriRep_smul_injective`. -/
theorem doubleCoset_natDiagGL_eq_iUnion_rightCosets (hp : 0 < p)
    (hpN : p.primeFactors ⊆ N.primeFactors) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ j : Fin p, MulOpposite.op (upperTriRep p j) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  apply doubleCoset_eq_iUnion_rightCosets_of_forall_exists
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (natDiagGL 2 ![1, p]) (upperTriRep p)
  · intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨j, δ, hδ, heq⟩ := exists_mem_Gamma1_natDiagGL_mul hp hpN hγ
    exact ⟨j, mapGL ℚ δ, Subgroup.mem_map_of_mem _ hδ, heq⟩
  · intro j
    exact mem_doubleCoset.mpr ⟨1, one_mem _, mapGL ℚ (ModularGroup.T ^ (j : ℤ)),
      Subgroup.mem_map_of_mem _ (T_zpow_mem_Gamma1 N _),
      by rw [one_mul, natDiagGL_mul_mapGL_T_zpow j]⟩

/-- The chosen representative of {lean}`diagCosetGamma1 N p` has the same double coset as the
canonical matrix $`\operatorname{diag}(1, p)`. -/
theorem doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL :
    doubleCoset ((diagCosetGamma1 N p).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ))
        ((Gamma1 N).map (mapGL ℚ)) := by
  have hout : HeckeCoset.mk ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (diagCosetGamma1 N p).out = diagCosetGamma1 N p := Quotient.out_eq _
  rw [HeckeCoset.eq_iff.mp (hout.trans (diagCosetGamma1_def N p))]

/-- The decomposition of {name}`doubleCoset_natDiagGL_eq_iUnion_rightCosets`, read at the chosen
representative $`D` of {lean}`diagCosetGamma1 N p` — the shape the slash-sum machinery of
the slash-operator independence file consumes. -/
theorem doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets (hp : 0 < p)
    (hpN : p.primeFactors ⊆ N.primeFactors) :
    doubleCoset ((diagCosetGamma1 N p).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ j : Fin p, MulOpposite.op (upperTriRep p j) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
    doubleCoset_natDiagGL_eq_iUnion_rightCosets hp hpN]

end HeckeRing.GL2

namespace TauCeti

open HeckeRing.GL2

/-- The right-coset decomposition of $`\Gamma_1(N) \operatorname{diag}(1,n) \Gamma_1(N)` is finite.
Stated on the underlying rational matrix so instance search does not need to recover its
$`\Delta_0(N)` membership. -/
instance finite_decompQuotient_natDiagGL_Gamma1 (N n : ℕ) [NeZero N] :
    Finite (DecompQuotient ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))
      (natDiagGL 2 ![1, n])⁻¹) :=
  @Finite.of_fintype _ (Subgroup.fintypeOfIndexNeZero
    (IsHeckeTriple.commensurable_conjAct_inv_left
      (H₁ := (Gamma1 N).map (mapGL ℚ)) (H₂ := (Gamma1 N).map (mapGL ℚ))
      (⟨natDiagGL 2 ![1, n], natDiagGL_one_mem_Delta0 N n⟩ : Delta0 N)).1.relIndex_ne_zero)

end TauCeti

end
