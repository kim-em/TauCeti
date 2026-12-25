/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.FormalHecke

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier-coefficient recurrence for $`T_p`, at every prime

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime` writes the Hecke operator of the double
coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` as a sum of slashes,

$`T_p f = \sum_{b < p} f \mid_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} + (\langle p\rangle f) \mid_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`,

and the two $`q`-expansion halves are already computed elsewhere: the upper-triangular sum reads off
the coefficients of $`f` along $`p \mathbb{N}`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion`) and the rational
diagonal slash is $`p^{k - 1}` times a level raise
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion`). This file adds them,
turning the slash-level identity into Diamond–Shurman's recurrence on Fourier coefficients:

$`a_m(T_p f) = a_{p m}(f) + p^{k-1} a_{m/p}(\langle p\rangle f)`,

and on a nebentypus space $`M_k(N, \chi)` with $`p \nmid N`, where the diamond acts by the scalar
$`\chi(p)`,

$`a_m(T_p f) = a_{p m}(f) + \chi(p) p^{k-1} a_{m/p}(f)`.

*One formula, both cases.* As at the level of slashes, there is no case split on whether $`p`
divides the level: $`a_{m/p}` is read as an explicit $`\text{if } p \mid m`, and at $`p \mid N` the
zero-extended diamond $`\langle p\rangle` of
{module}`TauCeti.NumberTheory.ModularForms.DiamondOperators` vanishes, so the recurrence degenerates
to $`a_m(T_p f) = a_{p m}(f)` — the operator modern papers write $`U_p`. Following Miyake,
Diamond–Shurman and Shimura, $`U_p` is not a second operator, only this case of $`T_p`.

The {name}`Nat` division in $`a_{m/p}` is guarded by that {tactic}`if`: without it, $`m / p` would
silently round down at indices $`p \nmid m` and name a coefficient the recurrence does not contain.

## Main results

* {forward}`HeckeRing.GL2.qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime`
  and its cusp-form counterpart: *the recurrence*, uniformly at every prime.
* {forward (full := HeckeRing.GL2.qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace)}`qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace`
  and its cusp-form counterpart: the recurrence on a nebentypus space at a good prime, with
  $`\chi(p)` in place of the diamond.
* {forward}`HeckeRing.GL2.qExpansion_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime`: the
  same identity between power series, the diamond term appearing as a {name}`PowerSeries.expand`.
* {forward}`HeckeRing.GL2.qExpansion_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace`
  and its cusp-form counterpart: on a nebentypus space at a good prime, $`T_p` acts on
  $`q`-expansions as the formal Hecke operator {name}`PowerSeries.heckeOperator` at $`p` with
  parameter $`\chi(p) p^{k-1}`.
* {forward}`HeckeRing.GL2.qExpansion_coeff_one_heckeSlashGamma1ModularFormEnd_diagCosetGamma1`:
  $`a_1(T_p f) = a_p(f)`, and
  {forward}`HeckeRing.GL2.eq_qExpansion_coeff_of_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_eq_smul`:
  *the Hecke eigenvalue of a normalized eigenvector is $`a_p`*.

## Provenance

No code is transcribed. The Fourier-side statements of the AINTLIB LeanModularForms project live
in [HeckeRIngs/GL2/FourierHecke.lean][FourierHecke] ({url}`https://github.com/CBirkbeck/AINTLIB`,
commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck) and
carry the hypotheses $`f \in \operatorname{modFormCharSpace}(k, \chi)` and
{forward_lean}`Nat.Coprime p N`; those hypotheses are kept here rather than cleaned away. The
derivation itself goes through this repository's own double-coset operator
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime`) and the additivity of the
$`q`-expansion, not through a bespoke definition of $`T_p`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.2.2 and equations (5.3)--(5.4).
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.
* T. Miyake, _Modular forms_, §4.5, Lemma 4.5.7: $`T(n)` is defined for every $`n \ge 1` with the
  nebentypus extended by $`\chi(d) = 0` at $`(d, N) > 1`, which is the convention under which the
  $`p \mid N` case below is $`T_p` itself rather than a separate operator.

[FourierHecke]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/FourierHecke.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
  HeckeRing.GLn PowerSeries

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} (k : ℤ)

variable [NeZero N]

-- `NeZero N` is not needed here: the level-raise coefficient identity this closes with
-- (`ModularForm.qExpansion_slash_natDiagGL_d_one_coeff_Gamma1`) asks only for `NeZero p`.
omit [NeZero N] in
private theorem qExpansion_coeff_add_slash_scaleRep [NeZero p]
    {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k]
    (f : F) (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hSum : AnalyticAt ℂ (cuspFunction 1
      (heckeSlashUpperTri k p ⇑f + ⇑g ∣[k] (scaleRep p : GL (Fin 2) ℚ))) 0) (m : ℕ) :
    (qExpansion 1 (heckeSlashUpperTri k p ⇑f + ⇑g ∣[k] (scaleRep p : GL (Fin 2) ℚ))).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (p : ℂ) ^ (k - 1) * (qExpansion 1 g).coeff (m / p) else 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hΓ : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  let _ : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨((Gamma1 N).map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hU : AnalyticAt ℂ (cuspFunction 1 (heckeSlashUpperTri k p ⇑f)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (periodic_heckeSlashUpperTri k p
        (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ))
      (mdifferentiable_heckeSlashUpperTri k p (ModularFormClass.holo f))
      (isBoundedAtImInfty_heckeSlashUpperTri k p (ModularFormClass.bdd_at_infty f))
  have hD : AnalyticAt ℂ (cuspFunction 1 (⇑g ∣[k] (scaleRep p : GL (Fin 2) ℚ))) 0 := by
    have hsub := hSum.sub hU
    rw [← cuspFunction_sub hSum.continuousAt hU.continuousAt] at hsub
    simpa only [add_sub_cancel_left] using hsub
  rw [UpperHalfPlane.qExpansion_add hU hD, map_add]
  congr 1
  · exact qExpansion_coeff_heckeSlashUpperTri' k p hΓ hp f m
  · rw [scaleRep_def]
    exact ModularForm.qExpansion_slash_natDiagGL_d_one_coeff_Gamma1 N p
      g m

/-- *The Fourier-coefficient recurrence for $`T_p` on $`M_k(\Gamma_1(N))`, at every prime.*

$`a_m(T_p f) = a_{p m}(f) + p^{k-1} a_{m/p}(\langle p\rangle f)`,

where the second term is present only when $`p \mid m`. There is no case split on the level: at
$`p \mid N` the zero-extended diamond $`\langle p\rangle` vanishes and the recurrence degenerates to
$`a_m(T_p f) = a_{p m}(f)`. -/
theorem qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime
    (hp : p.Prime) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f)).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (p : ℂ) ^ (k - 1) * (qExpansion 1 (diamondOpNat k p f)).coeff (m / p)
        else 0 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hΓ : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hSum := ModularFormClass.analyticAt_cuspFunction_zero
    (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f) one_pos hΓ
  rw [coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f] at hSum
  rw [coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f]
  exact qExpansion_coeff_add_slash_scaleRep k f _ hSum m

/-- *The Fourier-coefficient recurrence for $`T_p` on $`S_k(\Gamma_1(N))`, at every prime* — the
same formula, with the cusp-form diamond operator. -/
theorem qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime
    (hp : p.Prime) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (m : ℕ) :
    (qExpansion 1 (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f)).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (p : ℂ) ^ (k - 1) * (qExpansion 1 (diamondOpCuspNat k p f)).coeff (m / p)
        else 0 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hΓ : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hSum := ModularFormClass.analyticAt_cuspFunction_zero
    (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f) one_pos hΓ
  rw [coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f] at hSum
  rw [coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f]
  exact qExpansion_coeff_add_slash_scaleRep k f
    (diamondOpCuspNat k p f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) hSum m

/-- *Diamond–Shurman's recurrence on a nebentypus space $`M_k(N, \chi)` at a good prime.*
For $`p \nmid N` the diamond acts by the scalar $`\chi(p)`, so

$`a_m(T_p f) = a_{p m}(f) + \chi(p) p^{k-1} a_{m/p}(f)`. -/
theorem qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
    (hp : p.Prime) (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) (m : ℕ) :
    (qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f)).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (χ (ZMod.unitOfCoprime p h) : ℂ) * (p : ℂ) ^ (k - 1) *
          (qExpansion 1 f).coeff (m / p) else 0 := by
  rw [qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f m,
    diamondOpNat_of_coprime k h, diamondOp_apply_of_mem_modFormCharSpace k χ _ hf,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _)]
  refine congrArg _ (if_congr Iff.rfl ?_ rfl)
  rw [map_smul, smul_eq_mul]
  ring

/-- *Diamond–Shurman's recurrence on a nebentypus space $`S_k(N, \chi)` at a good prime.* -/
theorem qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
    (hp : p.Prime) (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) (m : ℕ) :
    (qExpansion 1 (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f)).coeff m =
      (qExpansion 1 f).coeff (p * m) +
        if p ∣ m then (χ (ZMod.unitOfCoprime p h) : ℂ) * (p : ℂ) ^ (k - 1) *
          (qExpansion 1 f).coeff (m / p) else 0 := by
  rw [qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f m,
    diamondOpCuspNat_of_coprime k h,
    TauCeti.CuspForm.qExpansion_diamondOpCusp_of_mem_cuspFormCharSpace hf _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _)]
  refine congrArg _ (if_congr Iff.rfl ?_ rfl)
  rw [map_smul, smul_eq_mul]
  ring

/-- *$`T_p` on a nebentypus space is the formal Hecke operator.* For $`p \nmid N` and
$`f \in M_k(N, \chi)`, the $`q`-expansion of $`T_p f` is the formal Hecke operator with second Euler
coefficient $`\chi(p) p^{k-1}` applied to the $`q`-expansion of {lean}`f`. -/
theorem qExpansion_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
    (hp : p.Prime) (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f) =
      PowerSeries.heckeOperator p ((χ (ZMod.unitOfCoprime p h) : ℂ) * (p : ℂ) ^ (k - 1))
        (qExpansion 1 f) :=
  PowerSeries.ext fun m ↦ by
    rw [qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
      k hp h χ hf m, PowerSeries.coeff_heckeOperator]

/-- *$`T_p` on a cuspidal nebentypus space is the formal Hecke operator.* -/
theorem qExpansion_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
    (hp : p.Prime) (h : Nat.Coprime p N) (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    qExpansion 1 (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f) =
      PowerSeries.heckeOperator p ((χ (ZMod.unitOfCoprime p h) : ℂ) * (p : ℂ) ^ (k - 1))
        (qExpansion 1 f) :=
  PowerSeries.ext fun m ↦ by
    rw [qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
      k hp h χ hf m, PowerSeries.coeff_heckeOperator]

/-- *The recurrence as an identity of power series.* The $`q`-expansion of $`T_p f` is the subseries
of {lean}`f` along $`p \mathbb{N}`, reindexed, plus $`p^{k-1}` times the {lean}`p`-fold expansion of
the $`q`-expansion of $`\langle p\rangle f`. -/
theorem qExpansion_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime
    (hp : p.Prime) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f) =
      (PowerSeries.mk fun m ↦ (qExpansion 1 f).coeff (p * m)) +
        (p : ℂ) ^ (k - 1) • (qExpansion 1 (diamondOpNat k p f)).expand p hp.ne_zero :=
  PowerSeries.ext fun m ↦ by
    rw [qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f m,
      map_add, PowerSeries.coeff_mk, map_smul, PowerSeries.coeff_expand, smul_eq_mul]
    split_ifs <;> simp

/-- *The recurrence as an identity of power series, on cusp forms.* -/
theorem qExpansion_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime
    (hp : p.Prime) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion 1 (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f) =
      (PowerSeries.mk fun m ↦ (qExpansion 1 f).coeff (p * m)) +
        (p : ℂ) ^ (k - 1) • (qExpansion 1 (diamondOpCuspNat k p f)).expand p hp.ne_zero :=
  PowerSeries.ext fun m ↦ by
    rw [qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f m,
      map_add, PowerSeries.coeff_mk, map_smul, PowerSeries.coeff_expand, smul_eq_mul]
    split_ifs <;> simp

/-- *The first coefficient of $`T_p f` is the {lean}`p`-th coefficient of {lean}`f`*, at every prime
and every level: $`p \nmid 1`, so the diamond term of the recurrence is absent. This is what turns a
Hecke eigenvalue into a Fourier coefficient. -/
theorem qExpansion_coeff_one_heckeSlashGamma1ModularFormEnd_diagCosetGamma1
    (hp : p.Prime) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (qExpansion 1 (heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f)).coeff 1 =
      (qExpansion 1 f).coeff p := by
  have h1 : ¬ p ∣ 1 := fun h ↦ hp.ne_one (Nat.dvd_one.mp h)
  rw [qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp f 1, mul_one]
  simp [h1]

/-- *The first coefficient of $`T_p f` on cusp forms.* -/
theorem qExpansion_coeff_one_heckeSlashGamma1CuspFormEnd_diagCosetGamma1
    (hp : p.Prime) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (qExpansion 1 (heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f)).coeff 1 =
      (qExpansion 1 f).coeff p := by
  have h1 : ¬ p ∣ 1 := fun h ↦ hp.ne_one (Nat.dvd_one.mp h)
  rw [qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp f 1, mul_one]
  simp [h1]

/-- *The Hecke eigenvalue of a normalized eigenvector is its {lean}`p`-th Fourier coefficient.* If
$`T_p f = c f` and {lean}`f` is normalized ($`a_1(f) = 1`), then $`c = a_p(f)`. This is the identity
that lets eigenvalue systems be read off $`q`-expansions. -/
theorem eq_qExpansion_coeff_of_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_eq_smul
    (hp : p.Prime) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} {c : ℂ}
    (hc : heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) f = c • f)
    (h1 : (qExpansion 1 f).coeff 1 = 1) : c = (qExpansion 1 f).coeff p := by
  have h := qExpansion_coeff_one_heckeSlashGamma1ModularFormEnd_diagCosetGamma1 k hp f
  rwa [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _),
    map_smul, smul_eq_mul, h1, mul_one] at h

/-- *The Hecke eigenvalue of a normalized eigenvector, on cusp forms.* -/
theorem eq_qExpansion_coeff_of_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_eq_smul
    (hp : p.Prime) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} {c : ℂ}
    (hc : heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) f = c • f)
    (h1 : (qExpansion 1 f).coeff 1 = 1) : c = (qExpansion 1 f).coeff p := by
  have h := qExpansion_coeff_one_heckeSlashGamma1CuspFormEnd_diagCosetGamma1 k hp f
  rwa [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map _),
    map_smul, smul_eq_mul, h1, mul_one] at h

end HeckeRing.GL2

end
