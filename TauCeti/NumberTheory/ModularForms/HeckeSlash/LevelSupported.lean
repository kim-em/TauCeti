/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke operators at an index supported on the level

Call a positive integer $`n` _supported on the level_ $`N` when every prime factor of $`n` divides
$`N`, that is {forward_lean (ns := HeckeRing.GL2)}`(n : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`.
These are the indices at which the decomposition of
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets` writes the double coset
$`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)` as $`n` upper-triangular right
cosets $`\Gamma_1(N) \cdot \begin{pmatrix}1 & b\\ 0 & n\end{pmatrix}` — no further coset appears, as
it does at a prime $`p \nmid N`. The prime powers $`p^r` with $`p \mid N` are supported on the level
whether or not they divide it, and they are the reason this regime is worth naming: $`p \mid N`
alone does not reach $`T_{p^2}`.

Consequently $`T_n` is the plain upper-triangular sum there, and — this is the point — these
operators *multiply*: composing the $`m`-term and the $`n`-term sums enumerates the
$`(n\cdot m)`-term sum exactly once each, so

$`T_n T_m = T_{n m}`  for $`n` and $`m` supported on the level,

with *$`T_{p^r} = T_p^r` at $`p \mid N`* as a special case. In the vocabulary of modern papers the
operator at $`p \mid N` is $`U_p`
({name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Basic")}`HeckeRing.GL2.heckeUNat`,
an alias of $`T_p` by
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Basic")}`HeckeRing.GL2.heckeUNat_eq_heckeTNat`),
so the same statement reads $`T_{p^r} = U_p^r`; no second operator is introduced.

⚠ This does not supply multiplicativity for arbitrary coprime indices: it applies when each index is
supported on the level, whether or not the two indices are coprime. An index with a prime factor
outside the level needs the whole coset decomposition of
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets`. In the level-supported case
the identity degenerates the prime-power recurrence
$`T_{p^{r+2}} = T_p T_{p^{r+1}} - p^{k-1}\langle p\rangle T_{p^r}` to $`T_{p^r} = T_p^r`, the
zero-extended diamond $`\langle p\rangle` vanishing at $`p \mid N`.

Two consequences are recorded alongside: $`T_n` preserves each nebentypus space $`M_k(N, \chi)` and
$`S_k(N, \chi)` there, and its effect on $`q`-expansions is $`a_m(T_n f) = a_{n m}(f)`, proved from
the function-level recurrence in
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion`.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeTNat_of_primeFactors_subset` and
  {forward}`HeckeRing.GL2.coe_heckeTCuspNat_of_primeFactors_subset`: at an index supported on the
  level, $`T_n` is the upper-triangular sum.
* {forward}`HeckeRing.GL2.heckeTNat_mul_of_primeFactors_subset` and its cusp-form counterpart:
  $`T_{n m} = T_n \circ T_m` for two indices supported on the level, with
  {forward}`HeckeRing.GL2.commute_heckeTNat_of_primeFactors_subset` recording that such operators
  commute.
* {forward}`HeckeRing.GL2.heckeTNat_pow_of_primeFactors_subset`: $`T_{n^r} = T_n^r` at every
  level-supported index, with its cusp-form counterpart.
* {forward}`HeckeRing.GL2.heckeTNat_pow_of_dvd`: *$`T_{p^r} = T_p^r` at $`p \mid N`*, with its
  cusp-form counterpart.
* {forward}`HeckeRing.GL2.heckeTNat_mem_modFormCharSpace_of_primeFactors_subset` with its
  cusp-form counterpart: the operator preserves $`M_k(N, \chi)` and $`S_k(N, \chi)`.
* {forward}`HeckeRing.GL2.qExpansion_coeff_heckeTNat_of_primeFactors_subset` and its cusp-form
  counterpart: $`a_m(T_n f) = a_{n m}(f)`.
* {forward}`HeckeRing.GL2.heckeTNat_eq_smul_iff_forall_qExpansion_coeff_mul_of_primeFactors_subset`
  and its cusp-form counterpart characterize the eigen-relation by $`a_{nm}(f) = c a_m(f)`.

## Provenance

No code is transcribed. The prime-power statement is carried in the AINTLIB LeanModularForms
project (Chris Birkbeck, Apache-2.0) as
a prime-power lemma of that project (in its GL2 multiplication-table file);
there it is a statement about a family of operators assembled prime by prime, while here it
falls out of the composition law for the coset representatives, which holds at every pair of
level-supported indices and not only at powers of one prime.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Propositions 5.2.1--5.2.2 and equations (5.3)--(5.4).
* T. Miyake, _Modular forms_, §4.5, Lemma 4.5.7.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] (k : ℤ)

/-- *At an index supported on the level, $`T_n` is the upper-triangular sum*
$`\sum_{b < n} f \mid_k \begin{pmatrix}1 & b\\ 0 & n\end{pmatrix}`. This is the normalisation lemma
of {Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.DoubleCoset` at every
such index, not only at the divisors of {lean}`N`. -/
theorem coe_heckeTNat_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTNat (N := N) k n f) = heckeSlashUpperTri k n ⇑f := by
  rw [coe_heckeTNat]
  exact heckeSlashSum_diagCosetGamma1 k (Nat.pos_of_ne_zero (NeZero.ne n)) hn f

/-- *At an index supported on the level, the cusp-form $`T_n` is the upper-triangular sum.* -/
theorem coe_heckeTCuspNat_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTCuspNat (N := N) k n f) = heckeSlashUpperTri k n ⇑f := by
  rw [coe_heckeTCuspNat]
  exact heckeSlashSum_diagCosetGamma1 k (Nat.pos_of_ne_zero (NeZero.ne n)) hn f

omit [NeZero N] in
/-- A product of two indices supported on the level is supported on the level. -/
private lemma primeFactors_mul_subset {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n.primeFactors ⊆ N.primeFactors) (hm : m.primeFactors ⊆ N.primeFactors) :
    (n * m).primeFactors ⊆ N.primeFactors := by
  rw [Nat.primeFactors_mul (NeZero.ne n) (NeZero.ne m)]
  exact Finset.union_subset hn hm

/-- *The Hecke operators at indices supported on the level multiply*: $`T_{n m} = T_n \circ T_m`
on $`M_k(\Gamma_1(N))`.

Both sides are upper-triangular sums, and {name}`upperTriRep_mul_upperTriRep` matches the pairs of
representatives with the representatives at index $`n \cdot m` bijectively. Nothing here is a
coprimality statement: each of {lean}`n` and {lean}`m` is supported on the level, and the identity
holds whether or not they are coprime (in particular, for $`n = m`). -/
theorem heckeTNat_mul_of_primeFactors_subset {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n.primeFactors ⊆ N.primeFactors) (hm : m.primeFactors ⊆ N.primeFactors) :
    heckeTNat (N := N) k (n * m) = heckeTNat (N := N) k n * heckeTNat (N := N) k m :=
  LinearMap.ext fun f ↦ DFunLike.ext' <| by
    rw [coe_heckeTNat_of_primeFactors_subset k _ (primeFactors_mul_subset hn hm),
      mul_apply_eq_comp, coe_heckeTNat_of_primeFactors_subset k n hn,
      coe_heckeTNat_of_primeFactors_subset k m hm, heckeSlashUpperTri_heckeSlashUpperTri,
      mul_comm m n]

/-- *The cusp-form Hecke operators at indices supported on the level multiply*:
$`T_{n m} = T_n \circ T_m` on $`S_k(\Gamma_1(N))`. -/
theorem heckeTCuspNat_mul_of_primeFactors_subset {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n.primeFactors ⊆ N.primeFactors) (hm : m.primeFactors ⊆ N.primeFactors) :
    heckeTCuspNat (N := N) k (n * m) = heckeTCuspNat (N := N) k n * heckeTCuspNat (N := N) k m :=
  LinearMap.ext fun f ↦ DFunLike.ext' <| by
    rw [coe_heckeTCuspNat_of_primeFactors_subset k _ (primeFactors_mul_subset hn hm),
      mul_apply_eq_comp, coe_heckeTCuspNat_of_primeFactors_subset k n hn,
      coe_heckeTCuspNat_of_primeFactors_subset k m hm, heckeSlashUpperTri_heckeSlashUpperTri,
      mul_comm m n]

/-- *The Hecke operators at indices supported on the level commute.* Both orders compute the
operator at the product index, and the product of indices is commutative. This is the
commuting family the simultaneous-diagonalisation arguments consume at the bad primes. -/
theorem commute_heckeTNat_of_primeFactors_subset {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n.primeFactors ⊆ N.primeFactors) (hm : m.primeFactors ⊆ N.primeFactors) :
    Commute (heckeTNat (N := N) k n) (heckeTNat (N := N) k m) := by
  rw [commute_iff_eq, ← heckeTNat_mul_of_primeFactors_subset k hn hm,
    ← heckeTNat_mul_of_primeFactors_subset k hm hn]
  exact heckeTNat_congr k (mul_comm n m)

/-- *The cusp-form Hecke operators at indices supported on the level commute.* -/
theorem commute_heckeTCuspNat_of_primeFactors_subset {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n.primeFactors ⊆ N.primeFactors) (hm : m.primeFactors ⊆ N.primeFactors) :
    Commute (heckeTCuspNat (N := N) k n) (heckeTCuspNat (N := N) k m) := by
  rw [commute_iff_eq, ← heckeTCuspNat_mul_of_primeFactors_subset k hn hm,
    ← heckeTCuspNat_mul_of_primeFactors_subset k hm hn]
  exact heckeTCuspNat_congr k (mul_comm n m)

omit [NeZero N] in
/-- A power of an index supported on the level is supported on the level. -/
private lemma primeFactors_pow_subset {n : ℕ} (hn : n.primeFactors ⊆ N.primeFactors) (r : ℕ) :
    (n ^ r).primeFactors ⊆ N.primeFactors := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Nat.primeFactors_pow n hr.ne']
    exact hn

/-- *$`T_{n^r} = T_n^r` at an index supported on the level.* -/
theorem heckeTNat_pow_of_primeFactors_subset {n : ℕ} [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors) (r : ℕ) :
    heckeTNat (N := N) k (n ^ r) = heckeTNat (N := N) k n ^ r := by
  induction r with
  | zero => rw [heckeTNat_congr k (pow_zero n), heckeTNat_one, pow_zero]
  | succ r ih =>
      rw [heckeTNat_congr k (pow_succ n r),
        heckeTNat_mul_of_primeFactors_subset k (primeFactors_pow_subset hn r) hn, ih, pow_succ]

/-- *$`T_{n^r} = T_n^r` on cusp forms, at an index supported on the level.* -/
theorem heckeTCuspNat_pow_of_primeFactors_subset {n : ℕ} [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors) (r : ℕ) :
    heckeTCuspNat (N := N) k (n ^ r) = heckeTCuspNat (N := N) k n ^ r := by
  induction r with
  | zero => rw [heckeTCuspNat_congr k (pow_zero n), heckeTCuspNat_one, pow_zero]
  | succ r ih =>
      rw [heckeTCuspNat_congr k (pow_succ n r),
        heckeTCuspNat_mul_of_primeFactors_subset k (primeFactors_pow_subset hn r) hn, ih,
        pow_succ]

/-- *$`T_{p^r} = T_p^r` at a divisor $`p \mid N`*, on $`M_k(\Gamma_1(N))`.

For prime {lean}`p` this is the degenerate case of the prime-power recurrence
$`T_{p^{r+2}} = T_p T_{p^{r+1}} - p^{k-1} \langle p\rangle T_{p^r}`: the zero-extended diamond
$`\langle p\rangle` vanishes at a prime $`p \mid N`, leaving $`T_{p^{r+1}} = T_p T_{p^r}`. In that
case, read through
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Basic")}`HeckeRing.GL2.heckeUNat_eq_heckeTNat`,
the statement is $`T_{p^r} = U_p^r`; there is no second operator. -/
theorem heckeTNat_pow_of_dvd (hpN : p ∣ N) (r : ℕ) :
    heckeTNat (N := N) k (p ^ r)
        (_hn := haveI := NeZero.of_dvd hpN; NeZero.pow)
      = heckeTNat (N := N) k p
          (_hn := NeZero.of_dvd hpN) ^ r :=
  let _ : NeZero p := NeZero.of_dvd hpN
  heckeTNat_pow_of_primeFactors_subset k (Nat.primeFactors_mono hpN (NeZero.ne N)) r

/-- *$`T_{p^r} = T_p^r` at a divisor $`p \mid N`*, on $`S_k(\Gamma_1(N))`. -/
theorem heckeTCuspNat_pow_of_dvd (hpN : p ∣ N) (r : ℕ) :
    heckeTCuspNat (N := N) k (p ^ r)
        (_hn := haveI := NeZero.of_dvd hpN; NeZero.pow)
      = heckeTCuspNat (N := N) k p
          (_hn := NeZero.of_dvd hpN) ^ r :=
  let _ : NeZero p := NeZero.of_dvd hpN
  heckeTCuspNat_pow_of_primeFactors_subset k (Nat.primeFactors_mono hpN (NeZero.ne N)) r

section Nebentypus

variable (χ : (ZMod N)ˣ →* ℂˣ)

/-- *$`T_n` preserves the nebentypus at every index supported on the level*: it maps
$`M_k(N, \chi)` into itself. -/
theorem heckeTNat_mem_modFormCharSpace_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    heckeTNat (N := N) k n f ∈ modFormCharSpace k χ := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf ⊢
  intro g
  rw [coe_heckeTNat_of_primeFactors_subset k n hn, ← ModularForm.rat_slash_mapGL]
  exact heckeSlashUpperTri_slash_mapGL_of_nebentypus_of_primeFactors_subset k χ n
    hn g fun δ ↦ by rw [ModularForm.rat_slash_mapGL]; exact hf δ

/-- *$`T_n` preserves the nebentypus on cusp forms*: it maps $`S_k(N, \chi)` into itself, at every
index supported on the level. -/
theorem heckeTCuspNat_mem_cuspFormCharSpace_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeTCuspNat (N := N) k n f ∈ cuspFormCharSpace k χ := by
  rw [mem_cuspFormCharSpace_iff_nebentypus] at hf ⊢
  intro g
  rw [coe_heckeTCuspNat_of_primeFactors_subset k n hn, ← ModularForm.rat_slash_mapGL]
  exact heckeSlashUpperTri_slash_mapGL_of_nebentypus_of_primeFactors_subset k χ n
    hn g fun δ ↦ by rw [ModularForm.rat_slash_mapGL]; exact hf δ

end Nebentypus

/-- *The $`q`-expansion recurrence at an index supported on the level*: $`a_m(T_n f) = a_{n m}(f)`.
When {lean}`f` lies in a nebentypus-$`\chi` space, at a prime $`p \mid N` this is the
Diamond–Shurman recurrence $`a_m(T_p f) = a_{m p}(f) + \chi(p) p^{k-1} a_{m/p}(f)` with its second
term killed by $`\chi(p) = 0`; at $`n = p^r` it is the $`r`-fold iterate of that. -/
theorem qExpansion_coeff_heckeTNat_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeTNat (N := N) k n f)).coeff m = (qExpansion 1 f).coeff (n * m) := by
  rw [coe_heckeTNat_of_primeFactors_subset k n hn f]
  exact qExpansion_coeff_heckeSlashUpperTri' k n
    (TauCeti.one_mem_strictPeriods_Gamma1_map _) (Nat.pos_of_ne_zero (NeZero.ne n)) f m

/-- *The $`q`-expansion recurrence on cusp forms*: $`a_m(T_n f) = a_{n m}(f)` at an index
supported on the level. -/
theorem qExpansion_coeff_heckeTCuspNat_of_primeFactors_subset (n : ℕ) [NeZero n]
    (hn : n.primeFactors ⊆ N.primeFactors)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeTCuspNat (N := N) k n f)).coeff m = (qExpansion 1 f).coeff (n * m) := by
  rw [coe_heckeTCuspNat_of_primeFactors_subset k n hn f]
  exact qExpansion_coeff_heckeSlashUpperTri' k n
    (TauCeti.one_mem_strictPeriods_Gamma1_map _) (Nat.pos_of_ne_zero (NeZero.ne n)) f m

/-- *The coefficient characterization of an eigen-relation at a level-supported index*, on modular
forms. If every prime factor of {lean}`n` divides {lean}`N`, then $`T_n F = c \cdot F` if and only
if $`a_{nm}(F) = c a_m(F)` for every $`m`.

No nonvanishing hypothesis on {lean}`F` is needed: this characterizes an equation rather than the
property of being an eigenvector. -/
theorem heckeTNat_eq_smul_iff_forall_qExpansion_coeff_mul_of_primeFactors_subset {n : ℕ}
    [NeZero n] (hn : n.primeFactors ⊆ N.primeFactors)
    {F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (c : ℂ) :
    heckeTNat (N := N) k n F = c • F ↔
      ∀ m : ℕ, (qExpansion 1 F).coeff (n * m) = c * (qExpansion 1 F).coeff m := by
  have hT : ∀ m : ℕ, (qExpansion 1 (heckeTNat (N := N) k n F)).coeff m =
      (qExpansion 1 F).coeff (n * m) :=
    qExpansion_coeff_heckeTNat_of_primeFactors_subset k n hn F
  have hsmul : ∀ m : ℕ,
      (qExpansion 1 (c • F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
        c * (qExpansion 1 F).coeff m := fun m ↦ by
    rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _),
      map_smul, smul_eq_mul]
  constructor
  · intro heig m
    rw [← hT m, heig, hsmul m]
  · intro hcoeff
    refine (ModularForm.qExpansion_inj one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _)).1 (PowerSeries.ext fun m ↦ ?_)
    rw [hT m, hsmul m, hcoeff m]

/-- *The coefficient characterization of an eigen-relation at a level-supported index*, on cusp
forms. If every prime factor of {lean}`n` divides {lean}`N`, then $`T_n F = c \cdot F` if and only
if $`a_{nm}(F) = c a_m(F)` for every $`m`. -/
theorem heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_mul_of_primeFactors_subset {n : ℕ}
    [NeZero n] (hn : n.primeFactors ⊆ N.primeFactors)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (c : ℂ) :
    heckeTCuspNat (N := N) k n F = c • F ↔
      ∀ m : ℕ, (qExpansion 1 F).coeff (n * m) = c * (qExpansion 1 F).coeff m := by
  rw [heckeTCuspNat_eq_smul_iff_heckeTNat_eq_smul]
  simpa only [ModularFormClass.coe_modularForm] using
    heckeTNat_eq_smul_iff_forall_qExpansion_coeff_mul_of_primeFactors_subset k hn
      (F := (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) c

end HeckeRing.GL2

end
