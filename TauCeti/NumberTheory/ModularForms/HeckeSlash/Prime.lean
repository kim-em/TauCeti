/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.DoubleCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# The classical $`T_p` on $`M_k(\Gamma_1(N))` and $`S_k(\Gamma_1(N))`, at every prime

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.DoubleCoset` identifies the Hecke
operator of the double coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` with
the upper-triangular sum $`\sum_{b < p} f |_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`, but
only for $`p \mid N`, because only there do the $`p` upper-triangular matrices exhaust the coset.
With the good-prime decomposition of
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets` in hand, this file completes the
identification at every prime:

$`T_p f = \sum_{b < p} f |_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} + (\langle p \rangle f) |_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`.

*One formula, both cases.* The extra term is not conditional. At $`p \nmid N` it is the slash by the
twisted representative $`\sigma \cdot \operatorname{diag}(p, 1)`, and slashing by
$`\sigma \in \Gamma_0(N)` — an element with lower-right entry $`p` — is by definition the diamond
operator $`\langle p\rangle`
({name (full := TauCeti.slash_mapGL_gamma0Twist_eq_diamondOpNat)}`slash_mapGL_gamma0Twist_eq_diamondOpNat`).
At $`p \mid N` the zero-extended $`\langle p\rangle` of
{module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` _vanishes_, so the term disappears and
the formula degenerates to the $`p \mid N` statement already proved. So $`T_p` is one operator,
defined for every $`p`, with the modern $`U_p` recovered as the $`p \mid N` case and not introduced
separately.

⚠ The twist is essential. Over $`\Gamma_1(N)` the untwisted
$`f |_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}` is _not_ a term of the coset sum. The matrix
$`\sigma \cdot \operatorname{diag}(p, 1)` is the missing right-coset representative, and
$`f |_k (\sigma \cdot \operatorname{diag}(p, 1)) = (\langle p \rangle f) |_k \operatorname{diag}(p, 1)`.
On a form of nebentypus $`\chi` the diamond acts by the scalar $`\chi(p)`, which is where the
classical factor $`\chi(p)` in $`a_m(T_p f) = a_{m p}(f) + \chi(p) p^{k-1} a_{m/p}(f)` comes from
({forward (full := HeckeRing.GL2.coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace)}`coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace`);
the two spellings agree exactly when $`\chi(p) = 1`.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_diagCosetGamma1_of_coprime`: the slash sum of the double
  coset at a prime $`p \nmid N`, over the $`p + 1` representatives.
* {forward}`HeckeRing.GL2.coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime`,
  {forward}`HeckeRing.GL2.coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime`: *the classical
  $`T_p`, at every prime*, on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`.
* {forward}`HeckeRing.GL2.coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace`
  and its cusp-form counterpart: the same formula on a nebentypus space, with the diamond replaced
  by the scalar $`\chi(p)`.

## Provenance

No code is transcribed. The shape of the formula is that of the source's Hecke operator definition
in the AINTLIB LeanModularForms project (its file on the Hecke operator for GL2, Chris Birkbeck,
Apache-2.0), whose extra term likewise carries the diamond operator; the derivation here goes
through the abstract double coset and this repository's own coset decomposition rather than through
a bespoke definition of the operator.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.2.1 and §5.2–5.3.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} (k : ℤ)

variable [NeZero N]

/-- *The slash sum of the $`T_p` double coset at a prime $`p \nmid N`.* This is
{name}`heckeSlashSum_coe_eq_sum_of_rightCosets` fed with the $`p + 1`-fold decomposition of
{Lean.Doc.module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets`; slash-invariance of
{lean}`f`, the one hypothesis that lemma needs, is carried by the form class. -/
theorem heckeSlashSum_diagCosetGamma1_of_coprime (hp : p.Prime) (h : Nat.Coprime p N)
    {F : Type*} [FunLike F ℍ ℂ] [SlashInvariantFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    heckeSlashSum k (diagCosetGamma1 N p) ⇑f =
      heckeSlashUpperTri k p ⇑f + ⇑f ∣[k] (mapGL ℚ (gamma0Twist N p h) * scaleRep p) := by
  rw [heckeSlashSum_coe_eq_sum_of_rightCosets k (diagCosetGamma1 N p)
      (primeRep (gamma0Twist N p h) p)
      (doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime hp
        (gamma0Twist_apply_one_zero h) (gamma0Twist_apply_one_one h))
      (op_primeRep_smul_injective (G := Gamma1 N) hp.one_lt) f,
    Fintype.sum_option, heckeSlashUpperTri_def]
  simp only [primeRep_some, primeRep_none]
  exact add_comm _ _

/-- *The classical $`T_p` on $`M_k(\Gamma_1(N))`, at every prime.* The Hecke operator of the double
coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` is

$`T_p f = \sum_{b < p} f |_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} + (\langle p \rangle f) |_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`,

with *no* case split on whether {lean}`p` divides the level: at $`p \mid N` the zero-extended
diamond $`\langle p\rangle` vanishes and the formula reduces to the upper-triangular sum, the
operator modern papers write $`U_p`. -/
theorem coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime (hp : p.Prime)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f) =
      heckeSlashUpperTri k p ⇑f + ⇑(diamondOpNat k p f) ∣[k] scaleRep p := by
  rw [coe_heckeSlashGamma1ModularFormEnd]
  by_cases h : Nat.Coprime p N
  · rw [heckeSlashSum_diagCosetGamma1_of_coprime k hp h f, SlashAction.slash_mul,
      slash_mapGL_gamma0Twist_eq_diamondOpNat k h f]
  · have hpN : p ∣ N := hp.dvd_iff_not_coprime.mpr h
    rw [heckeSlashSum_diagCosetGamma1 k hp.pos (Nat.primeFactors_mono hpN (NeZero.ne N)) f,
      diamondOpNat_of_not_coprime k h]
    simp

/-- *The classical $`T_p` on $`S_k(\Gamma_1(N))`, at every prime* — the same formula, with the
cusp-form diamond operator. -/
theorem coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime (hp : p.Prime)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f) =
      heckeSlashUpperTri k p ⇑f + ⇑(diamondOpCuspNat k p f) ∣[k] scaleRep p := by
  rw [coe_heckeSlashGamma1CuspFormEnd]
  by_cases h : Nat.Coprime p N
  · rw [heckeSlashSum_diagCosetGamma1_of_coprime k hp h f, SlashAction.slash_mul,
      slash_mapGL_gamma0Twist_eq_diamondOpCuspNat k h f]
  · have hpN : p ∣ N := hp.dvd_iff_not_coprime.mpr h
    rw [heckeSlashSum_diagCosetGamma1 k hp.pos (Nat.primeFactors_mono hpN (NeZero.ne N)) f,
      diamondOpCuspNat_of_not_coprime k h]
    simp

/-- *$`T_p` on a nebentypus space $`M_k(N, \chi)`, at a prime $`p \nmid N`.* The diamond acts by the
scalar $`\chi(p)`, giving Diamond–Shurman's

$`T_p f = \sum_{b < p} f |_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} + \chi(p) \cdot f |_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`,

the slash-level form of the coefficient recurrence
$`a_m(T_p f) = a_{m p}(f) + \chi(p) p^{k-1} a_{m/p}(f)`. -/
theorem coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace (hp : p.Prime)
    (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ⇑(heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f) =
      heckeSlashUpperTri k p ⇑f + (χ (ZMod.unitOfCoprime p h) : ℂ) • (⇑f ∣[k] scaleRep p) := by
  rw [coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f,
    diamondOpNat_of_coprime k h, diamondOp_apply_of_mem_modFormCharSpace k χ _ hf]
  congr 1
  exact ModularForm.rat_smul_slash_of_det_pos k (det_scaleRep_pos p) ⇑f _

/-- *$`T_p` on a nebentypus space $`S_k(N, \chi)`, at a prime $`p \nmid N`.* -/
theorem coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace (hp : p.Prime)
    (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    ⇑(heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f) =
      heckeSlashUpperTri k p ⇑f + (χ (ZMod.unitOfCoprime p h) : ℂ) • (⇑f ∣[k] scaleRep p) := by
  rw [coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f,
    diamondOpCuspNat_of_coprime k h, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ _ hf]
  congr 1
  exact ModularForm.rat_smul_slash_of_det_pos k (det_scaleRep_pos p) ⇑f _

end HeckeRing.GL2

end
