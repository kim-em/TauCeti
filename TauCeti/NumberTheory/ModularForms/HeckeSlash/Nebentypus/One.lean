/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.One
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CharRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity double coset acts as the identity

{module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CharRing` extends the twisted slash
sum $`\mathbb{Z}`-linearly over the Hecke ring, giving
{forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashRingCharLinearMap`. This file evaluates that
extension at $`1`.

The Hecke ring's unit is the basis element of the identity double coset
({name}`HeckeCosetModule.one_def`), so the value at $`1` is the twisted operator of
$`1 \in \operatorname{HeckeCoset}(\operatorname{Delta0}(N), \Gamma_0(N), \Gamma_0(N))`. That
operator is the identity: the double coset $`\Gamma_0(N) \cdot 1 \cdot \Gamma_0(N)` is the single
right coset $`\Gamma_0(N)`, so the sum has one summand, and on the character space that summand's
nebentypus weight is exactly the inverse of the character the slash produces. The two cancel.

## Why this is not the ring homomorphism

{forward_lean (ns := HeckeRing.GL2)}`twistedHeckeSlashRingCharLinearMap` is $`\mathbb{Z}`-linear,
not known to be multiplicative: promoting it to a ring homomorphism additionally needs
{name}`map_mul`, which rests on the multiplicity count for a product of double cosets and is not
available here. {name}`map_one` does not, and is proved outright below. The two halves are
independent, and this is the one that is unconditional.

## Main results

* {forward}`HeckeRing.GL2.twistedHeckeSlashSum_one`: the twisted slash sum over the identity
  double coset returns a $`\chi`-invariant function unchanged.
* {forward}`HeckeRing.GL2.twistedHeckeSlashSumCharEnd_one`: hence the endomorphism of the character
  space attached to the identity double coset is $`1`.
* {forward}`HeckeRing.GL2.twistedHeckeSlashRingCharLinearMap_one`: hence the $`\mathbb{Z}`-linear
  extension sends $`1` to $`1`.

## Provenance

Adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean][TwistedHeckeRing], Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]), whose the source's identity-coset
lemma for the generalized twisted Hecke slash (line 935), the source's lemma that the twisted Hecke
operator of $`1` is the identity (line 972) and the source's lemma that the twisted Hecke sum of
$`1` is the identity (line 977) are the three statements below. The double-coset indexing, the
{name}`HeckeCosetModule.single` spelling and the
{name (full := TauCeti.functionCharSpace)}`functionCharSpace` carrier are this repository's.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.

[TwistedHeckeRing]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/TwistedHeckeRing.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset TauCeti
  HeckeRing.GLn
open scoped MatrixGroups ModularForm HeckeCosetModule

namespace HeckeRing.GL2

variable {N : ℕ} (k : ℤ) (χ : (ZMod N)ˣ →* ℂˣ) [NeZero N]

-- The enumeration the `∑` index needs. `Nebentypus/Basic.lean` declares this instance `local`, so
-- it is not exported across the module boundary, and every file in this tree that reasons about
-- such a sum re-installs it (`Nebentypus/{Basic,Composition,Independence,Invariance}.lean`,
-- `HeckeSlash/{Basic,Composition,Invariance}.lean`). The consumer below is `Finset.mem_univ`,
-- which synthesizes it; removing this line fails that step, not the rewrite.
attribute [local instance] Fintype.ofFinite

/-- *The identity double coset acts as the identity on the character space.*

The index of the sum is a singleton, because $`\Gamma_0(N) \cdot 1 \cdot \Gamma_0(N)` is one right
coset, and the single summand is $`\chi(a)^{-1} \cdot (f \mid[k] a)` at a representative
$`a \in \Gamma_0(N)`, which is {lean}`f` by the nebentypus relation defining
{name}`functionCharSpace`.

The {lean}`χ`-invariance hypothesis is essential and not an artefact: on a general
$`f : \mathbb{H} \to \mathbb{C}` the weighted sum depends on the chosen representatives, as
{name}`twistedHeckeSlashSum`'s own docstring records. It is nonetheless the normal form of the
identity coset's action, so this is {tactic}`simp` like the two bundled statements below; the
membership side condition is discharged from context at the use sites, where {lean}`f` is an element
of the carrier. -/
@[simp]
theorem twistedHeckeSlashSum_one (f : ℍ → ℂ) (hf : f ∈ functionCharSpace k χ) :
    twistedHeckeSlashSum k χ 1 f = f := by
  have hout : (((1 : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ))).out : GL (Fin 2) ℚ)) ∈ (Gamma0 N).map (mapGL ℚ) :=
    -- `rep` is sealed, so `rep_one_mem` reaches this `Quotient.out` goal through `rep_def`.
    by rw [← HeckeCoset.rep_def]; exact HeckeCoset.rep_one_mem
  -- `Γ₀(N) · 1 · Γ₀(N)` is a single right coset, so the sum has exactly one summand.
  have : Subsingleton (DecompQuotient ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (((1 : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ))).out : GL (Fin 2) ℚ))⁻¹) :=
    DoubleCoset.subsingleton_decompQuotient_of_mem (inv_mem hout)
  -- Evaluate the single summand at the class of `δ` itself, where `hcls` is `rfl`. The index and
  -- its `Fintype` are left to unification: `Fintype.sum_subsingleton` names the index and so
  -- re-synthesizes an instance that is not the one `twistedHeckeSlashSum` was defined with, and
  -- the rewrite then fails to match. Here `s` and `f` are implicit and come from the goal.
  rw [twistedHeckeSlashSum_def]
  refine (Finset.sum_eq_single_of_mem ⟦⟨_, hout⟩⟧ ?_ ?_).trans ?_
  · exact Finset.mem_univ _
  · exact fun b _ hb ↦ absurd (Subsingleton.elim b _) hb
  rw [← delta0NebentypusChar_smul_slash_eq_nebentypusWeight_smul_slash k χ 1 f hf hout rfl]
  -- That representative is `δ δ⁻¹ = 1`, so the weight and the slash collapse together.
  have hone : (⟨_, mul_inv_mem_Delta0 (1 : HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ))
      ((Gamma0 N).map (mapGL ℚ))) hout⟩ : Delta0 N) = 1 := Subtype.ext (mul_inv_cancel _)
  rw [hone, map_one, Units.val_one, one_smul, mul_inv_cancel, SlashAction.slash_one]

/-- *The endomorphism of the character space attached to the identity double coset is the identity.*
This is {name}`twistedHeckeSlashSum_one` read through the restriction of
{Lean.Doc.module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Invariance`, where the
{lean}`χ`-invariance hypothesis is carried by the carrier. -/
@[simp] theorem twistedHeckeSlashSumCharEnd_one :
    twistedHeckeSlashSumCharEnd k χ 1 = 1 := by
  refine LinearMap.ext fun f ↦ Subtype.ext ?_
  rw [coe_twistedHeckeSlashSumCharEnd, one_apply_eq_self]
  exact twistedHeckeSlashSum_one k χ (f : ℍ → ℂ) f.property

/-- *The $`\mathbb{Z}`-linear extension sends $`1` to $`1`* — the {name}`map_one` half of the
twisted Hecke ring homomorphism, which unlike {name}`map_mul` needs no multiplicity count. -/
@[simp] theorem twistedHeckeSlashRingCharLinearMap_one :
    twistedHeckeSlashRingCharLinearMap k χ 1 = 1 := by
  rw [HeckeCosetModule.one_def, twistedHeckeSlashRingCharLinearMap_single, one_smul]
  exact twistedHeckeSlashSumCharEnd_one k χ

end HeckeRing.GL2

end
