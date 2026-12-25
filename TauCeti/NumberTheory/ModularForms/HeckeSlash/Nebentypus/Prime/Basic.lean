/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted operator of $`\operatorname{diag}(1, p)` is the classical $`T_p` on $`M_k(N, \chi)`
and $`S_k(N, \chi)`

The $`\Gamma_0(N)` Hecke ring acts on the nebentypus spaces $`M_k(N, \chi)` and $`S_k(N, \chi)`
through the $`\chi`-twisted slash sums
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic` and the other modules under
HeckeSlash/Nebentypus), while the classical $`T_p` on $`M_k(\Gamma_1(N))` and $`S_k(\Gamma_1(N))` is
the untwisted sum over $`\Gamma_1(N)` cosets
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime`). This file identifies the two at
every prime $`p`: on the nebentypus spaces the twisted operator of the generator
$`\operatorname{diag}(1, p)` *is* the classical $`T_p`.

## Why the twist disappears

At a prime $`p \nmid N`, the $`\Gamma_0(N)` right cosets of $`\operatorname{diag}(1, p)` are named
by the same $`p + 1` representatives as over $`\Gamma_1(N)` (the prime-coset decomposition file for
$`\Gamma_0(N)`): {forward_lean}`!![1, j; 0, p]` and $`\sigma \cdot \operatorname{diag}(p, 1)` with
$`\sigma \in \Gamma_0(N)` of bottom row $`(N, p)`. The twisting character reads the upper-left unit
of a representative: it is $`1` on the upper-triangular ones, and on
$`\sigma \cdot \operatorname{diag}(p, 1)` it is $`\chi(\sigma_{00} p)`, which is $`1` because
$`\sigma_{00}(p) \equiv 1 (\operatorname{mod}(N))` by the determinant
({name (full := HeckeRing.GL2.Delta0UpperUnit_upperTriRep)}`Delta0UpperUnit_upperTriRep`,
{name (full := HeckeRing.GL2.Delta0UpperUnit_mapGL_mul_scaleRep)}`Delta0UpperUnit_mapGL_mul_scaleRep`).
So every weight is $`1`, and the only character that survives is the nebentypus factor $`\chi(p)`
produced by slashing $`f` by $`\sigma` — exactly the factor the classical formula carries on the
$`\Gamma_1(N)` side. At a prime $`p \mid N` there are only the $`p` upper-triangular
representatives, all of weight $`1`, and both operators are the upper-triangular $`U_p`.

The computation happens once, on functions with the nebentypus $`\chi`
({forward (full := HeckeRing.GL2.twistedHeckeSlashSum_diagCosetGamma0_of_prime)}`twistedHeckeSlashSum_diagCosetGamma0_of_prime`,
{forward (full := HeckeRing.GL2.twistedHeckeSlashSum_diagCosetGamma0_of_dvd)}`twistedHeckeSlashSum_diagCosetGamma0_of_dvd`);
the modular-form and cusp-form statements read it through the coercions to functions.

## Main results

* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_diagCosetGamma0_of_prime`,
  {forward}`HeckeRing.GL2.twistedHeckeSlashSum_diagCosetGamma0_of_dvd`: on a function with
  nebentypus $`\chi`, the twisted slash sum of $`\operatorname{diag}(1, p)` is the classical $`T_p`
  formula.
* {forward}`HeckeRing.GL2.coe_twistedHeckeSlashModularFormCharEnd_diagCosetGamma0` and
  {forward}`HeckeRing.GL2.coe_twistedHeckeSlashCuspFormCharEnd_diagCosetGamma0`: at every prime
  $`p`, the twisted operator of {forward_lean (ns := HeckeRing.GL2)}`diagCosetGamma0 N ![1, p]` is
  $`\operatorname{heckeTNat}(k, p)`, resp. $`\operatorname{heckeTCuspNat}(k, p)`, as functions on
  $`\mathbb{H}`.
* {forward}`HeckeRing.GL2.heckeTNat_mem_modFormCharSpace` and
  {forward}`HeckeRing.GL2.heckeTCuspNat_mem_cuspFormCharSpace`: the classical $`T_p` preserves the
  nebentypus spaces.
* {forward}`HeckeRing.GL2.heckeRingHomCharSpace_heckeTGeneratorGamma0` and
  {forward}`HeckeRing.GL2.heckeRingHomCuspCharSpace_heckeTGeneratorGamma0`: *the Hecke-ring action
  of the generator {forward_lean (ns := HeckeRing.GL2)}`heckeTGeneratorGamma0 N p` on
  $`M_k(N, \chi)`, resp. $`S_k(N, \chi)`, is the classical operator restricted to the space*, as an
  equality of endomorphisms; the coercion companions read the same identity on a single form.

## Scope

This file treats prime indices only.

## Provenance

The prime case of
[heckeRingHomCharSpace\_D\_p\_eq\_scalar\_charRestrict][NebentypusHeckeRingHom-1034]
of the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean][NebentypusHeckeRingHom],
Chris Birkbeck, commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`). In the source the
twist runs the other way, so its statement carries a factor $`\chi(p)^{-1}`; with this repository's
convention ({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Basic`, "Which way the
character goes") the factor is $`1` and the identification is exact.

[NebentypusHeckeRingHom]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean
[NebentypusHeckeRingHom-1034]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean#L1034
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset HeckeRing.GLn
open TauCeti

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable {N p : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ)

/-- The double coset of the chosen representative of {lean}`diagCosetGamma0 N ![1, p]` is that of
$`\operatorname{diag}(1, p)`: {name}`HeckeCoset.toSet_eq_doubleCoset_rep` read against
{name}`diagCosetGamma0_toSet`. Kept private: the public decompositions of the prime-coset
decomposition file for $`\Gamma_0(N)` are stated at $`\operatorname{diag}(1, p)` itself, and this is
only the adaptor to the representative the twisted slash sums carry. -/
private theorem doubleCoset_out_diagCosetGamma0 (p : ℕ) :
    doubleCoset ((diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N).out :
        GL (Fin 2) ℚ) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) =
      doubleCoset (natDiagGL 2 ![1, p]) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
  rw [← HeckeCoset.rep_def]
  exact (HeckeCoset.toSet_eq_doubleCoset_rep _).symm.trans (diagCosetGamma0_toSet N _ _)

/-- *The twisted slash sum of $`\operatorname{diag}(1, p)` at a prime $`p \nmid N`, on a function
with nebentypus {lean}`χ`*: $`U_p f + \chi(p) \cdot (f \mid_k \operatorname{diag}(p, 1))`, the
classical $`T_p` formula. -/
theorem twistedHeckeSlashSum_diagCosetGamma0_of_prime [NeZero N] (hp : p.Prime)
    (h : Nat.Coprime p N) {F : ℍ → ℂ} (hF : F ∈ functionCharSpace k χ) :
    twistedHeckeSlashSum k χ (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) F =
      heckeSlashUpperTri k p F + (χ (ZMod.unitOfCoprime p h) : ℂ) • (F ∣[k] scaleRep p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [twistedHeckeSlashSum_eq_sum_of_rightCosets k χ _ (primeRep (gamma0Twist N p h) p)
      ((doubleCoset_out_diagCosetGamma0 p).trans
        (doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_prime hp
          (gamma0Twist_apply_one_zero h) (gamma0Twist_apply_one_one h)))
      (op_primeRep_smul_injective (G := Gamma0 N) hp.one_lt) F hF,
    Fintype.sum_option, heckeSlashUpperTri_def]
  simp only [primeRep_some, primeRep_none, delta0NebentypusChar_apply,
    Delta0UpperUnit_upperTriRep, Delta0UpperUnit_mapGL_mul_scaleRep hp.pos
      (gamma0Twist_apply_one_zero h) (gamma0Twist_apply_one_one h), map_one, Units.val_one,
    one_smul]
  have hslash : F ∣[k] (mapGL ℚ (gamma0Twist N p h) * scaleRep p)
      = (χ (ZMod.unitOfCoprime p h) : ℂ) • (F ∣[k] scaleRep p) := by
    rw [SlashAction.slash_mul, ModularForm.rat_slash k (mapGL ℚ (gamma0Twist N p h)), map_mapGL,
      (mem_functionCharSpace_iff k χ F).mp hF ⟨gamma0Twist N p h, gamma0Twist_mem_Gamma0 h⟩,
      Gamma0Map_toHomUnits_gamma0Twist h,
      ModularForm.rat_smul_slash_of_det_pos k (det_scaleRep_pos p)]
  rw [hslash]
  exact add_comm _ _

/-- *The twisted slash sum of $`\operatorname{diag}(1, p)` at a prime $`p \mid N`, on a function
with nebentypus {lean}`χ`*: the upper-triangular operator $`U_p`. -/
theorem twistedHeckeSlashSum_diagCosetGamma0_of_dvd [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    {F : ℍ → ℂ} (hF : F ∈ functionCharSpace k χ) :
    twistedHeckeSlashSum k χ (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) F =
      heckeSlashUpperTri k p F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [twistedHeckeSlashSum_eq_sum_of_rightCosets k χ _ (upperTriRep p)
      ((doubleCoset_out_diagCosetGamma0 p).trans
        (doubleCoset_natDiagGL_Gamma0_eq_iUnion_rightCosets_of_dvd hp hpN))
      (op_upperTriRep_smul_injective (G := Gamma0 N)) F hF, heckeSlashUpperTri_def]
  simp only [delta0NebentypusChar_apply, Delta0UpperUnit_upperTriRep, map_one, Units.val_one,
    one_smul]

/-- *At every prime, the twisted operator of $`\operatorname{diag}(1, p)` on $`M_k(N, \chi)` is the
classical $`T_p`*, as functions on $`\mathbb{H}`:
$`U_p f + \chi(p) \cdot (f \mid_k \operatorname{diag}(p, 1))` when $`p \nmid N`, and $`U_p f` when
$`p \mid N`. -/
theorem coe_twistedHeckeSlashModularFormCharEnd_diagCosetGamma0 [NeZero N] (hp : p.Prime)
    (f : modFormCharSpace k χ) :
    ⇑((twistedHeckeSlashModularFormCharEnd k χ
        (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) f :
          ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      ⇑(heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hF := (coe_mem_functionCharSpace_iff k χ _).mpr f.property
  rw [coe_twistedHeckeSlashModularFormCharEnd]
  by_cases hpN : p ∣ N
  · rw [twistedHeckeSlashSum_diagCosetGamma0_of_dvd k χ hp hpN hF, heckeTNat_eq_upperTri k hpN,
      coe_heckeSlashUpperTriModularFormEnd]
  · have h := hp.coprime_iff_not_dvd.mpr hpN
    rw [twistedHeckeSlashSum_diagCosetGamma0_of_prime k χ hp h hF, heckeTNat_def,
      coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp h χ
          f.property]

/-- *At every prime, the twisted operator of $`\operatorname{diag}(1, p)` on $`S_k(N, \chi)` is the
classical $`T_p`*, as functions on $`\mathbb{H}`:
$`U_p f + \chi(p) \cdot (f \mid_k \operatorname{diag}(p, 1))` when $`p \nmid N`, and $`U_p f` when
$`p \mid N`. -/
theorem coe_twistedHeckeSlashCuspFormCharEnd_diagCosetGamma0 [NeZero N] (hp : p.Prime)
    (f : cuspFormCharSpace k χ) :
    ⇑((twistedHeckeSlashCuspFormCharEnd k χ
        (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) f :
          CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      ⇑(heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hF : ⇑(f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈ functionCharSpace k χ :=
    (mem_functionCharSpace_iff k χ _).mpr ((mem_cuspFormCharSpace_iff_nebentypus k χ _).mp
        f.property)
  rw [coe_twistedHeckeSlashCuspFormCharEnd]
  by_cases hpN : p ∣ N
  · rw [twistedHeckeSlashSum_diagCosetGamma0_of_dvd k χ hp hpN hF, heckeTCuspNat_eq_upperTri k hpN,
      coe_heckeSlashUpperTriCuspFormEnd]
  · have h := hp.coprime_iff_not_dvd.mpr hpN
    rw [twistedHeckeSlashSum_diagCosetGamma0_of_prime k χ hp h hF, heckeTCuspNat_def,
      coe_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace k hp h χ f.property]

/-- *The Hecke-ring generator at a prime acts on $`M_k(N, \chi)` as the classical $`T_p`*, on each
form. -/
theorem coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 [NeZero N] (hp : p.Prime)
    (f : modFormCharSpace k χ) :
    (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) f :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rw [heckeTGeneratorGamma0_eq_single N hp.pos, heckeRingHomCharSpace_apply,
    twistedHeckeSlashModularFormCharLinearMap_single, one_smul]
  exact DFunLike.coe_injective
    (coe_twistedHeckeSlashModularFormCharEnd_diagCosetGamma0 k χ hp f)

/-- *The Hecke-ring generator at a prime acts on $`S_k(N, \chi)` as the classical $`T_p`*, on each
form. -/
theorem coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 [NeZero N] (hp : p.Prime)
    (f : cuspFormCharSpace k χ) :
    (heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p) f :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rw [heckeTGeneratorGamma0_eq_single N hp.pos, heckeRingHomCuspCharSpace_apply,
    twistedHeckeSlashCuspFormCharLinearMap_single, one_smul]
  exact DFunLike.coe_injective
    (coe_twistedHeckeSlashCuspFormCharEnd_diagCosetGamma0 k χ hp f)

/-- *The classical $`T_p` preserves $`M_k(N, \chi)`*: it agrees there with the Hecke-ring action. -/
theorem heckeTNat_mem_modFormCharSpace [NeZero N] (hp : p.Prime)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f ∈ modFormCharSpace k χ :=
  coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp ⟨f, hf⟩ ▸
    (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) ⟨f, hf⟩).property

/-- *The classical $`T_p` preserves $`S_k(N, \chi)`*: it agrees there with the Hecke-ring action. -/
theorem heckeTCuspNat_mem_cuspFormCharSpace [NeZero N] (hp : p.Prime)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f ∈ cuspFormCharSpace k χ :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp ⟨f, hf⟩ ▸
    (heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p) ⟨f, hf⟩).property

/-- *The Hecke-ring generator at a prime acts on $`M_k(N, \chi)` as the classical $`T_p`*, as an
equality of endomorphisms of the space. -/
theorem heckeRingHomCharSpace_heckeTGeneratorGamma0 [NeZero N] (hp : p.Prime) :
    heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) =
      (heckeTNat k p (_hn := ⟨hp.ne_zero⟩)).restrict
        fun _ hf ↦ heckeTNat_mem_modFormCharSpace k χ hp hf :=
  LinearMap.ext fun f ↦ Subtype.ext (coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp f)

/-- *The Hecke-ring generator at a prime acts on $`S_k(N, \chi)` as the classical $`T_p`*, as an
equality of endomorphisms of the space. -/
theorem heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 [NeZero N] (hp : p.Prime) :
    heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p) =
      (heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩)).restrict
        fun _ hf ↦ heckeTCuspNat_mem_cuspFormCharSpace k χ hp hf :=
  LinearMap.ext fun f ↦
    Subtype.ext (coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 k χ hp f)

end HeckeRing.GL2
