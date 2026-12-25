/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke operators $`T_n` on modular forms

For a positive integer $`n`, the Hecke operator $`T_n` at level $`\Gamma_1(N)` here is the slash
operator attached to the double coset

$`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`.

This is the classical Hecke operator $`T_n` unless $`p^2 \mid n` for some prime $`p \nmid N`, so in
particular at a prime, at a squarefree $`n`, and at an $`n` whose prime factors all divide $`N`.
Otherwise the classical $`T_n` is not a single double coset: for a prime $`p \nmid N` the classical
$`T_{p^2} = T_p^2 - p^{k-1} \langle p\rangle` (Diamond–Shurman, §5.3) exceeds the operator here at
$`p^2` by $`p^{k-2} \langle p\rangle`. The classical $`T_n` at every $`n` is
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite")}`HeckeRing.GL2.heckeTCompositeGamma0`
applied to $`N` and $`n`, an element of the $`\Gamma_0(N)` Hecke ring rather than an operator on
$`M_k(\Gamma_1(N))`: it acts on each space of forms with character $`\chi` through
$`\operatorname{heckeRingHomCharSpace}(k, \chi)`, and on cusp forms through
$`\operatorname{heckeRingHomCuspCharSpace}(k, \chi)`.

The double coset and its slash operator already exist as
{forward_lean (ns := HeckeRing.GL2)}`diagCosetGamma1 N n` and
{name}`HeckeRing.GL2.heckeSlashGamma1ModularFormEnd`; this file packages their composite under the
uniform name {forward (full := HeckeRing.GL2.heckeTNat)}`heckeTNat`. The cusp-form operator
{forward (full := HeckeRing.GL2.heckeTCuspNat)}`heckeTCuspNat` uses the same double coset, so
preservation of cuspidality is inherited from the general slash construction rather than reproved.

The computation rules identify $`T_p` at a prime with the single good-and-bad-prime formula from
{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime`. When $`p \mid N`, they identify it
with the upper-triangular operator, the operator modern sources call $`U_p`. Thus the normalization
is fixed by the abstract double coset before the multiplicativity and prime-power recurrences are
developed.

## Main definitions

* {forward}`HeckeRing.GL2.heckeTNat`: $`T_n` on $`M_k(\Gamma_1(N))`.
* {forward}`HeckeRing.GL2.heckeTCuspNat`: $`T_n` on $`S_k(\Gamma_1(N))`.

## Main results

* {forward}`HeckeRing.GL2.coe_heckeTNat`, {forward}`HeckeRing.GL2.coe_heckeTCuspNat`: the underlying
  slash sums.
* {forward}`HeckeRing.GL2.heckeTNat_coe_cuspForm`: $`T_n` agrees under the coercion from cusp forms
  to modular forms.
* {forward}`HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_heckeTNat_eq_smul`: transfer an eigen-relation
  between a cusp form and its underlying modular form.
* {forward}`HeckeRing.GL2.heckeTNat_congr`, {forward}`HeckeRing.GL2.heckeTCuspNat_congr`: transport
  the index across an equality despite its {name}`NeZero` instance argument.
* {forward}`HeckeRing.GL2.heckeTNat_one`, {forward}`HeckeRing.GL2.heckeTCuspNat_one`: $`T_1` is the
  identity.
* {forward}`HeckeRing.GL2.coe_heckeTNat_prime`, {forward}`HeckeRing.GL2.coe_heckeTCuspNat_prime`:
  the classical formula for $`T_p` at every prime.
* {forward}`HeckeRing.GL2.heckeTNat_eq_upperTri`,
  {forward}`HeckeRing.GL2.heckeTCuspNat_eq_upperTri`: at a prime dividing the level, $`T_p` is the
  upper-triangular operator.

## Provenance

The definition follows the source's definition of $`T_n` in the AINTLIB LeanModularForms project
(HeckeRIngs/GL2/HeckeT\_n.lean, Chris Birkbeck, Apache-2.0, commit
2baa76f742bdb4fb8ee323fabba41203bd390e08). That source assembles prime-power operators first;
here the already-constructed double-coset action gives the equivalent canonical definition
directly. No proof code is transcribed.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Propositions 5.2.1--5.2.2 and §5.3.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] (k : ℤ)

/-- *The Hecke operator $`T_n` on $`M_k(\Gamma_1(N))`.* It is the slash operator of the canonical
double coset $`\Gamma_1(N) \cdot \operatorname{diag}(1, n) \cdot \Gamma_1(N)`, which is the
classical $`T_n` unless $`p^2 \mid n` for some prime $`p \nmid N`: see the module documentation, and
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite")}`HeckeRing.GL2.heckeTCompositeGamma0`
for the classical $`T_n` at every {lean}`n`, an element of the $`\Gamma_0(N)` Hecke ring acting on
each space of forms with a character $`\chi` through
$`\operatorname{heckeRingHomCharSpace}(k, \chi)`.

The {lean}`NeZero n` binder records the classical convention that Hecke operators are indexed by
positive integers, and it is not optional: at $`n = 0` the entry tuple {lean}`![1, 0]` fails the
positivity side condition of {name (full := HeckeRing.GLn.natDiagGL)}`natDiagGL`, which then returns
its junk value $`1`, so the double coset degenerates to $`\Gamma_1(N)` itself and the construction
would silently be the identity operator rather than $`T_0`. The binder is {lean}`_`-named because
only the _statements_ below use it — the body is the same slash operator either way, and it is the
index that is being constrained. -/
noncomputable def heckeTNat (n : ℕ) [_hn : NeZero n] :
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N n)

/-- *The Hecke operator $`T_n` on $`S_k(\Gamma_1(N))`.* This is the cusp-form operator attached to
the same double coset as {name}`heckeTNat`, and it is the classical $`T_n` exactly when that one is;
in particular, it records that $`T_n` preserves cuspidality. The index is nonzero for the reason
explained on {name}`heckeTNat`. -/
noncomputable def heckeTCuspNat (n : ℕ) [_hn : NeZero n] :
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N n)

/-- The defining equation of {name}`heckeTNat`. -/
lemma heckeTNat_def (n : ℕ) [NeZero n] :
    heckeTNat (N := N) k n = heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N n) :=
  (rfl)

/-- The defining equation of {name}`heckeTCuspNat`. -/
lemma heckeTCuspNat_def (n : ℕ) [NeZero n] :
    heckeTCuspNat (N := N) k n = heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N n) :=
  (rfl)

/-- *Transport $`T_n` along an equality of indices.* The {name}`NeZero` side condition is a
{lean}`Prop`, so the two operators are the same object; the lemma exists because rewriting the index
_inside_ {name}`heckeTNat` would leave the instance argument stranded at the old index. -/
lemma heckeTNat_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    heckeTNat (N := N) k n = heckeTNat (N := N) k m := by
  subst h
  rfl

/-- *Transport the cusp-form $`T_n` along an equality of indices.* -/
lemma heckeTCuspNat_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    heckeTCuspNat (N := N) k n = heckeTCuspNat (N := N) k m := by
  subst h
  rfl

/-- On underlying functions, $`T_n` is the slash sum of its defining double coset. -/
@[simp] lemma coe_heckeTNat (n : ℕ) [NeZero n]
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTNat (N := N) k n f) = heckeSlashSum k (diagCosetGamma1 N n) f := by
  rw [heckeTNat_def, coe_heckeSlashGamma1ModularFormEnd]

/-- On underlying functions, the cusp-form $`T_n` is the same slash sum. -/
@[simp] lemma coe_heckeTCuspNat (n : ℕ) [NeZero n]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTCuspNat (N := N) k n f) = heckeSlashSum k (diagCosetGamma1 N n) f := by
  rw [heckeTCuspNat_def, coe_heckeSlashGamma1CuspFormEnd]

/-- The modular-form and cusp-form $`T_n` operators agree under the coercion
$`S_k(\Gamma_1(N)) \to M_k(\Gamma_1(N))`. -/
@[simp] theorem heckeTNat_coe_cuspForm (n : ℕ) [NeZero n]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeTNat k n (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (heckeTCuspNat k n f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rw [heckeTNat_def, heckeTCuspNat_def, heckeSlashGamma1ModularFormEnd_coe_cuspForm]

/-- A cusp form satisfies a $`T_n` eigen-relation exactly when its underlying modular form does.
The two operators are defined by the same slash sum. -/
theorem heckeTCuspNat_eq_smul_iff_heckeTNat_eq_smul (n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (c : ℂ) :
    heckeTCuspNat (N := N) k n F = c • F ↔
      heckeTNat (N := N) k n (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
        c • (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  constructor
  · intro hT
    refine DFunLike.ext _ _ fun τ ↦ ?_
    have := DFunLike.congr_fun hT τ
    simpa using this
  · intro hT
    refine CuspForm.toModularFormₗ_injective (DFunLike.ext _ _ fun τ ↦ ?_)
    have := DFunLike.congr_fun hT τ
    simpa [CuspForm.toModularFormₗ_eq_coe] using this

/-- *The classical $`T_p` formula on modular forms, at every prime.* -/
theorem coe_heckeTNat_prime (hp : p.Prime)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f) =
      heckeSlashUpperTri k p ⇑f + ⇑(diamondOpNat k p f) ∣[k] scaleRep p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [heckeTNat_def, coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_prime k hp]

/-- *The classical $`T_p` formula on cusp forms, at every prime.* -/
theorem coe_heckeTCuspNat_prime (hp : p.Prime)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTCuspNat (N := N) k p (_hn := ⟨hp.ne_zero⟩) f) =
      heckeSlashUpperTri k p ⇑f + ⇑(diamondOpCuspNat k p f) ∣[k] scaleRep p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [heckeTCuspNat_def, coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp]

/-- At a positive index dividing the level, $`T_p` is the upper-triangular operator. This is the
operator modern sources denote by $`U_p`. -/
theorem heckeTNat_eq_upperTri (hpN : p ∣ N) :
    heckeTNat (N := N) k p
      (_hn := NeZero.of_dvd hpN) =
      heckeSlashUpperTriModularFormEnd k hpN := by
  let _ : NeZero p := NeZero.of_dvd hpN
  rw [heckeTNat_def, heckeSlashGamma1ModularFormEnd_diagCosetGamma1 k hpN]

/-- At a positive index dividing the level, the cusp-form $`T_p` is the upper-triangular
operator. -/
theorem heckeTCuspNat_eq_upperTri (hpN : p ∣ N) :
    heckeTCuspNat (N := N) k p
      (_hn := NeZero.of_dvd hpN) =
      heckeSlashUpperTriCuspFormEnd k hpN := by
  let _ : NeZero p := NeZero.of_dvd hpN
  rw [heckeTCuspNat_def, heckeSlashGamma1CuspFormEnd_diagCosetGamma1 k hpN]

/-- The first Hecke operator on modular forms is the identity. -/
@[simp] theorem heckeTNat_one : heckeTNat (N := N) k 1 = 1 := by
  rw [heckeTNat_eq_upperTri k (one_dvd N)]
  ext f τ
  simp

/-- The first Hecke operator on cusp forms is the identity. -/
@[simp] theorem heckeTCuspNat_one : heckeTCuspNat (N := N) k 1 = 1 := by
  rw [heckeTCuspNat_eq_upperTri k (one_dvd N)]
  ext f τ
  simp

end HeckeRing.GL2

end
