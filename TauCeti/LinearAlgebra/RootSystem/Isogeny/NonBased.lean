/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Based
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The non-based $`A_1` reflection isogeny

On {forward_lean (ns := TauCeti.DynkinType)}`typeASimplyConnectedRootDatum 1`,
{forward_lean (ns := TauCeti.DynkinType)}`a1ReflectionIsogeny c` composes the simple reflection with
$`\operatorname{smulId}(c)`: its weight and coweight maps are $`-(c \cdot \operatorname{id})`
({forward (full := TauCeti.DynkinType.a1ReflectionIsogeny_weightMap)}`a1ReflectionIsogeny_weightMap`,
{forward (full := TauCeti.DynkinType.a1ReflectionIsogeny_coweightMap)}`a1ReflectionIsogeny_coweightMap`),
and by
{name (full := TauCeti.RootPairingIsogeny.ofEquiv_reflection_mul_smulId_mul_self)}`RootPairingIsogeny.ofEquiv_reflection_mul_smulId_mul_self`
its square is $`\operatorname{smulId}(c^2)` (mirroring
$`(\operatorname{Int}(n) \circ \operatorname{Frob}_p)^2 = \operatorname{Frob}_{p^2}` on
$`\operatorname{SL}_2`). Every $`\operatorname{Aut}`-conjugate equals itself
({forward (full := TauCeti.DynkinType.conj_ofEquiv_a1ReflectionIsogeny)}`conj_ofEquiv_a1ReflectionIsogeny`),
and relative to every base $`b` it is neither based
({forward (full := TauCeti.DynkinType.not_isBased_a1ReflectionIsogeny)}`not_isBased_a1ReflectionIsogeny`,
{forward (full := TauCeti.DynkinType.a1ReflectionIsogeny_ne_of_isBased)}`a1ReflectionIsogeny_ne_of_isBased`)
nor a positive scaling
({forward (full := TauCeti.DynkinType.a1ReflectionIsogeny_ne_smulId)}`a1ReflectionIsogeny_ne_smulId`).

## References

* R. Steinberg, _Endomorphisms of Linear Algebraic Groups_, Mem. Amer. Math. Soc. *80* (1968),
  §11; SGA 3, Exposé XXI, §6.8; G. Malle & D. Testerman, *Linear Algebraic Groups and Finite
  Groups of Lie Type*, Cambridge Univ. Press (2011), §21.1 and Example 22.3.
-/

public section

namespace TauCeti.DynkinType
open RootPairingIsogeny (ofEquiv smulId)

/-- *The reflection-times-scaling endo-isogeny $`s_0 \circ (c \cdot id)`* on $`A_1`. -/
def a1ReflectionIsogeny (c : ℕ+) :
    RootPairingIsogeny (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedRootDatum 1) :=
  ofEquiv (RootPairing.Equiv.reflection (typeASimplyConnectedRootDatum 1) (typeASimpleIndex 1 0)) *
    smulId (typeASimplyConnectedRootDatum 1) c

/-- Unfolding formula for {lean}`a1ReflectionIsogeny c`. -/
theorem a1ReflectionIsogeny_def (c : ℕ+) : a1ReflectionIsogeny c =
    ofEquiv (RootPairing.Equiv.reflection (typeASimplyConnectedRootDatum 1)
      (typeASimpleIndex 1 0)) * smulId (typeASimplyConnectedRootDatum 1) c := (rfl)

/-- The weight map of {lean}`a1ReflectionIsogeny c` is $`-(c \cdot \operatorname{id})`. -/
@[simp] theorem a1ReflectionIsogeny_weightMap (c : ℕ+) :
    (a1ReflectionIsogeny c).weightMap = -((c : ℕ) • LinearMap.id) := by
  simp only [a1ReflectionIsogeny_def, RootPairingIsogeny.weightMap_mul,
    RootPairingIsogeny.ofEquiv_weightMap, reflection_typeASimplyConnectedRootDatum_one_weightMap]
  ext x; simp

/-- The coweight map of {lean}`a1ReflectionIsogeny c` is $`-(c \cdot \operatorname{id})`. -/
@[simp] theorem a1ReflectionIsogeny_coweightMap (c : ℕ+) :
    (a1ReflectionIsogeny c).coweightMap = -((c : ℕ) • LinearMap.id) := by
  simp only [a1ReflectionIsogeny_def, RootPairingIsogeny.coweightMap_mul,
    RootPairingIsogeny.ofEquiv_coweightMap]
  rw [reflection_typeASimplyConnectedRootDatum_one_coweightMap]; ext y; simp

/-- *{lean}`a1ReflectionIsogeny c` is not based* with respect to any base {lean}`b`. -/
@[simp] theorem not_isBased_a1ReflectionIsogeny (b : (typeASimplyConnectedRootDatum 1).Base)
    (c : ℕ+) : ¬ (a1ReflectionIsogeny c).IsBased b := by
  rw [a1ReflectionIsogeny_def, RootPairingIsogeny.isBased_mul_smulId_iff]
  exact RootPairingIsogeny.not_isBased_ofEquiv_reflection b _

/-- *{lean}`a1ReflectionIsogeny c` does not equal any based endo-isogeny.* -/
theorem a1ReflectionIsogeny_ne_of_isBased (b : (typeASimplyConnectedRootDatum 1).Base) (c : ℕ+)
    {f : RootPairingIsogeny (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedRootDatum 1)}
    (hf : f.IsBased b) : a1ReflectionIsogeny c ≠ f :=
  fun heq => not_isBased_a1ReflectionIsogeny b c (heq ▸ hf)

/-- *{lean}`a1ReflectionIsogeny c` does not equal any positive scaling $`\operatorname{smulId}(d)`.*
-/
@[simp] theorem a1ReflectionIsogeny_ne_smulId (c d : ℕ+) :
    a1ReflectionIsogeny c ≠ smulId (typeASimplyConnectedRootDatum 1) d :=
  a1ReflectionIsogeny_ne_of_isBased (typeASimplyConnectedBase 1) c
    (RootPairingIsogeny.isBased_smulId _ (typeASimplyConnectedBase 1) d)

/-- *{lean}`a1ReflectionIsogeny c` is invariant under conjugation by every automorphism.* -/
@[simp] theorem conj_ofEquiv_a1ReflectionIsogeny
    (g : RootPairing.Aut (typeASimplyConnectedRootDatum 1)) (c : ℕ+) :
    ofEquiv g * a1ReflectionIsogeny c * ofEquiv g⁻¹ = a1ReflectionIsogeny c := by
  have hgs : Commute (ofEquiv g) (ofEquiv (RootPairing.Equiv.reflection
      (typeASimplyConnectedRootDatum 1) (typeASimpleIndex 1 0))) := by
    simpa only [RootPairingIsogeny.ofEquivHom_apply] using
      Commute.map (aut_typeASimplyConnectedRootDatum_one_mul_comm g _)
        (RootPairingIsogeny.ofEquivHom (typeASimplyConnectedRootDatum 1))
  have hcomm : Commute (ofEquiv g) (a1ReflectionIsogeny c) :=
    hgs.mul_right (RootPairingIsogeny.commute_smulId _ (ofEquiv g) c).symm
  rw [hcomm.eq, mul_assoc, ← RootPairingIsogeny.ofEquivHom_apply,
    ← RootPairingIsogeny.ofEquivHom_apply, ← map_mul, mul_inv_cancel, map_one, mul_one]

end TauCeti.DynkinType
