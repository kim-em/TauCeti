/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.ModularForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalisation lemma: the double coset of $`\operatorname{diag}(1, p)` is the classical $`U_p`

Two Hecke operators on $`M_k(\Gamma_1(N))` have been built independently.
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1` attaches one to an *arbitrary double
coset* of the Hecke triple $`(\Gamma_1(N), \Delta_0(N))`, by slashing against representatives of the
coset and summing; {module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.ModularForm`
builds the *classical* operator at $`p \mid N`, the sum of the slashes by
{forward_lean}`!![1, b; 0, p]` for $`b < p`, and computes its effect on $`q`-expansions. Nothing so
far connects them, and until something does, "the Hecke operator" names two objects.

This file identifies them, which is the _normalisation lemma_: for $`p \mid N`,

$`\operatorname{heckeSlashGamma1ModularFormEnd}(k, \operatorname{diagCosetGamma1}(N, p)) = \operatorname{heckeSlashUpperTriModularFormEnd}(k, hpN)`,

and likewise on cusp forms. These {tactic}`simp` lemmas provide the normalization bridge between the
abstract and explicit constructions. Nebentypus preservation and the $`q`-expansion recurrence for
the canonical
{name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported")}`HeckeRing.GL2.heckeTNat`
operator are proved at every level-supported index in
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported`.

## How the two are matched

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence` already shows that the abstract
operator is the sum of the slashes over *any* decomposition of the double coset into right cosets
({name (full := HeckeRing.GL2.heckeSlashSum_coe_eq_sum_of_rightCosets)}`heckeSlashSum_coe_eq_sum_of_rightCosets`);
what was missing was a decomposition to feed it. That is
{module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets`: at $`p \mid N` the $`p` cosets
$`\Gamma_1(N) \cdot \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}` cover
$`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` and are pairwise distinct. Feeding
those in turns the abstract sum into {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri`, and
the two bundled endomorphisms then agree because both are that function on the underlying
$`\mathbb{H} \to \mathbb{C}`.

## Why level-supportedness, and the bundled $`p \mid N` case

The condition {forward_lean (ns := HeckeRing.GL2)}`(p : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`
makes the $`p` upper-triangular representatives exhaust the coset; for $`p \nmid N` and $`p` prime
there is one further coset and the identification below is false as stated. No primality is needed
anywhere.

The function-level statement
{forward (full := HeckeRing.GL2.heckeSlashSum_diagCosetGamma1)}`heckeSlashSum_diagCosetGamma1` is
proved under the weaker hypothesis the coset decomposition actually uses — every prime factor of
$`p` divides $`N` — since the prime powers $`q^r` with $`q \mid N` satisfy it without dividing $`N`.
The two bundled operators stay at the special case $`p \mid N`, because
{forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTriModularFormEnd` is only constructed there.

Following Miyake, Diamond–Shurman and Shimura, no separate $`U_p` is introduced — this _is_ $`T_p`
at $`p \mid N`, and the identification proved here is what lets literature stated in either
vocabulary be consumed.

## Main results

* {forward}`HeckeRing.GL2.heckeSlashSum_diagCosetGamma1`: on underlying functions, the abstract
  slash sum of {forward_lean (ns := HeckeRing.GL2)}`diagCosetGamma1 N p` is
  {forward_lean (ns := HeckeRing.GL2)}`heckeSlashUpperTri k p`, at any index whose prime factors all
  divide the level — $`p \mid N` is the case the bundled operators below are stated at.
* {forward}`HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_diagCosetGamma1`,
  {forward}`HeckeRing.GL2.heckeSlashGamma1CuspFormEnd_diagCosetGamma1`: *the normalisation lemma*,
  on $`M_k(\Gamma_1(N))` and on $`S_k(\Gamma_1(N))`.

## Provenance

No code is transcribed. On the AINTLIB side (LeanModularForms, Chris Birkbeck, Apache-2.0) the
$`p \mid N` operator is the source's dedicated $`p \mid N` branch of the source's all-$`p` Hecke
operator (the source's file defining $`T_n` in its GL2 Hecke-ring directory), and the statement
below is what ties that branch to the abstract double-coset ring.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  §5.2, Proposition 5.2.1.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4–3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] (k : ℤ)

/-- The prime factors of a divisor of a nonzero level are prime factors of the level: the
hypothesis the coset decomposition asks for, in the form $`p \mid N` supplies. -/
private lemma primeFactors_subset_of_dvd (hpN : p ∣ N) : p.primeFactors ⊆ N.primeFactors :=
  Nat.primeFactors_mono hpN (NeZero.ne N)

/-- *The abstract slash sum of $`\operatorname{diag}(1, p)` is the classical upper-triangular sum*,
at any index supported on the level. This is {name}`heckeSlashSum_coe_eq_sum_of_rightCosets` fed
with the decomposition of
{Lean.Doc.module}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.UpperTriCosets`; slash-invariance
of {lean}`f`, the one hypothesis that lemma needs, is carried by the form class. -/
theorem heckeSlashSum_diagCosetGamma1 (hp : 0 < p) (hpN : p.primeFactors ⊆ N.primeFactors)
    {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    heckeSlashSum k (diagCosetGamma1 N p) ⇑f = heckeSlashUpperTri k p ⇑f :=
  (heckeSlashSum_coe_eq_sum_of_rightCosets k (diagCosetGamma1 N p) (upperTriRep p)
    (doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets hp hpN)
    op_upperTriRep_smul_injective f).trans (heckeSlashUpperTri_def k p ⇑f).symm

/-- *The normalisation lemma on $`M_k(\Gamma_1(N))`.* For $`p \mid N` the Hecke operator of the
double coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` is the classical
operator of {Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.ModularForm`
— the operator modern papers write $`U_p`. -/
@[simp]
theorem heckeSlashGamma1ModularFormEnd_diagCosetGamma1 (hpN : p ∣ N) :
    heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N p) =
      heckeSlashUpperTriModularFormEnd k hpN :=
  LinearMap.ext fun f ↦ DFunLike.ext' <| by
    rw [coe_heckeSlashGamma1ModularFormEnd, coe_heckeSlashUpperTriModularFormEnd,
      heckeSlashSum_diagCosetGamma1 k (Nat.pos_of_dvd_of_pos hpN (NeZero.pos N))
        (primeFactors_subset_of_dvd hpN) f]

/-- *The normalisation lemma on $`S_k(\Gamma_1(N))`.* -/
@[simp]
theorem heckeSlashGamma1CuspFormEnd_diagCosetGamma1 (hpN : p ∣ N) :
    heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p) = heckeSlashUpperTriCuspFormEnd k hpN :=
  LinearMap.ext fun f ↦ DFunLike.ext' <| by
    rw [coe_heckeSlashGamma1CuspFormEnd, coe_heckeSlashUpperTriCuspFormEnd,
      heckeSlashSum_diagCosetGamma1 k (Nat.pos_of_dvd_of_pos hpN (NeZero.pos N))
        (primeFactors_subset_of_dvd hpN) f]

end HeckeRing.GL2

end
