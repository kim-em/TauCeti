/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Basic
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Chamber
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Hom
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Chamber
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Root-span projection compatibility with scalar restriction

For a balanced root pairing $`P` over a field $`L`, the same-field restriction
{name}`RootPairing.restrictScalars'` of $`P` to $`L` acts on {name}`RootPairing.rootSpan` of $`P`
over $`L`. This file records how the root-span projection {name}`RootPairing.rootSpanProj` of $`P`
from {module}`TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Basic` intertwines reflections
and automorphisms of $`P` with those of this restriction.

## Main results

* {forward}`RootPairing.rootSpanProj_reflection`: {name}`RootPairing.rootSpanProj` of $`P`
  intertwines reflections of $`P` with reflections of its restriction
  {name}`RootPairing.restrictScalars'` to $`L`.
* {forward}`RootPairing.restrictScalars'_self_smul_rootSpanProj`:
  {name}`RootPairing.rootSpanProj` of $`P` intertwines the action of $`\operatorname{Aut}(P)` with
  the action of {name}`RootPairing.Aut` of the restriction {name}`RootPairing.restrictScalars'` of
  $`P` to $`L`.
* {forward}`RootPairing.Equiv.weightMap_restrictScalars'_rootSpanProj`:
  {name}`RootPairing.rootSpanProj` of $`P` intertwines an equivalence of root pairings with its
  restriction to the spans of the roots.
* {forward}`RootPairing.rootSpanProj_mem_dominantChamber_iff`: {name}`RootPairing.rootSpanProj` of
  $`P` preserves dominance.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), _Schémas en groupes III_ (SGA 3), Exposé XXI, §§1, 6.
-/

public section

namespace RootPairing

variable {ι L M N : Type*} [Field L] [AddCommGroup M] [AddCommGroup N] [Module L M] [Module L N]
  (P : RootPairing ι L M N) [P.IsBalanced]

/-- Projecting onto the root span intertwines each ambient reflection with the corresponding
reflection of {lean}`P.restrictScalars' L`. -/
@[simp]
theorem rootSpanProj_reflection (i : ι) (x : M) :
    P.rootSpanProj (P.reflection i x) = (P.restrictScalars' L).reflection i (P.rootSpanProj x) := by
  ext
  rw [coe_rootSpanProj_reflection, coe_restrictScalars'_reflection_apply]

/-- Projecting onto the {lean}`L`-span of the roots intertwines the action of {lean}`P.Aut` on
{lean}`M` with the action of {lean}`(P.restrictScalars' L).Aut` on {lean}`P.rootSpan L`. -/
@[simp]
theorem restrictScalars'_self_smul_rootSpanProj (g : P.Aut) (x : M) :
    g.restrictScalars' L • P.rootSpanProj x = P.rootSpanProj (g • x) := by
  ext
  rw [coe_restrictScalars'_smul, coe_rootSpanProj_smul]

/-- *The projection onto the span of the roots is equivariant*: the restriction of an equivalence
of root pairings to the spans of the roots intertwines the two projections. -/
theorem Equiv.weightMap_restrictScalars'_rootSpanProj {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂]
    [AddCommGroup N₂] [Module L M₂] [Module L N₂] {Q : RootPairing ι₂ L M₂ N₂} [Q.IsBalanced]
    (e : P.Equiv Q) (x : M) :
    (e.restrictScalars' L).weightMap (P.rootSpanProj x) = Q.rootSpanProj (e.weightMap x) :=
  Subtype.ext <| by
    rw [Equiv.toHom_restrictScalars', Hom.coe_weightMap_restrictScalars']
    exact (e.toHom.coe_rootSpanProj_weightMap x).symm

/-- The projection of a vector onto the span of the roots is dominant for
{lean}`b.restrictScalars' L` exactly when the vector is dominant for {lean}`b`. -/
theorem rootSpanProj_mem_dominantChamber_iff [Preorder L] (b : P.Base) {x : M} :
    P.rootSpanProj x ∈ dominantChamber (P.restrictScalars' L) (b.restrictScalars' L) ↔
      x ∈ dominantChamber P b := by
  rw [mem_dominantChamber_restrictScalars'_self_iff, coe_rootSpanProj_mem_dominantChamber_iff]

end RootPairing
