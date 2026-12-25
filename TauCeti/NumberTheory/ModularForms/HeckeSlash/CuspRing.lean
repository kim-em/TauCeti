/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1
public import TauCeti.NumberTheory.HeckeRing.Associativity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke ring acting on cusp forms

{name (full := HeckeRing.GL2.heckeSlashGamma1CuspFormEnd)}`heckeSlashGamma1CuspFormEnd` attaches a
$`\mathbb{C}`-linear endomorphism of $`S_k(\Gamma_1(N))` to a single double coset. This file extends
that assignment $`\mathbb{Z}`-linearly to the whole Hecke ring
$`\mathbb{T} \Delta_0(N) \Gamma_1(N) \mathbb{Z}`, so that the abstract ring acts on the space of
cusp forms.

The extension is {name}`Finsupp.linearCombination` at the coefficient ring $`\mathbb{Z}`, so
linearity in the ring element is inherited rather than reproved: {name}`map_zero` and
{name}`map_add` apply directly. What is specific to this setting is the value on a basis element and
on the ring identity, proved below. Multiplicativity — Shimura's Proposition 3.37 — is _not_ proved
here, so this is deliberately a $`\mathbb{Z}`-linear map and not yet a {name}`RingHom`.

## Main definitions

* {forward (full := HeckeRing.GL2.heckeSlashGamma1CuspRingLinearMap)}`heckeSlashGamma1CuspRingLinearMap`:
  the $`\mathbb{Z}`-linear extension of
  {name (full := HeckeRing.GL2.heckeSlashGamma1CuspFormEnd)}`heckeSlashGamma1CuspFormEnd` to the
  Hecke ring.

## Main results

* {forward (full := HeckeRing.GL2.heckeSlashGamma1CuspRingLinearMap_single)}`heckeSlashGamma1CuspRingLinearMap_single`:
  the value on a basis element is the scaled operator of that double coset.
* {forward (full := HeckeRing.GL2.heckeSlashGamma1CuspRingLinearMap_one)}`heckeSlashGamma1CuspRingLinearMap_one`:
  the ring identity acts by the operator of the identity double coset.
-/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup DoubleCoset
  HeckeRing.GLn
open scoped MatrixGroups ModularForm HeckeCosetModule

namespace HeckeRing.GL2

public section

variable {N : ℕ} [NeZero N] (k : ℤ)

/-- *The Hecke ring acting on cusp forms*: the $`\mathbb{Z}`-linear extension of
{name}`heckeSlashGamma1CuspFormEnd` from a single double coset to a formal $`\mathbb{Z}`-combination
of them.

Multiplicativity is Shimura's Proposition 3.37 and is not available yet, so the Hecke ring
acts $`\mathbb{Z}`-linearly here rather than by a {name}`RingHom`. -/
noncomputable def heckeSlashGamma1CuspRingLinearMap :
    𝕋 (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ℤ →ₗ[ℤ]
      Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Finsupp.linearCombination ℤ (heckeSlashGamma1CuspFormEnd k)

/-- The action on a basis element is the scaled operator of that double coset. -/
@[simp] lemma heckeSlashGamma1CuspRingLinearMap_single
    (D : HeckeCoset (Delta0 N) ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)))
    (c : ℤ) :
    heckeSlashGamma1CuspRingLinearMap (N := N) k (HeckeCosetModule.single ℤ D c) =
      c • heckeSlashGamma1CuspFormEnd k D :=
  HeckeCosetModule.sum_single_index ℤ (by simp)

/-- The identity of the Hecke ring acts by the operator of the identity double coset. -/
@[simp] lemma heckeSlashGamma1CuspRingLinearMap_one :
    heckeSlashGamma1CuspRingLinearMap (N := N) k 1 =
      heckeSlashGamma1CuspFormEnd k (1 : HeckeCoset (Delta0 N)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ))) := by
  rw [HeckeCosetModule.one_def, heckeSlashGamma1CuspRingLinearMap_single, one_smul]

end

end HeckeRing.GL2
