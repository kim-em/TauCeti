/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic integers of a number field inside a larger field

Let $`L` be a field of characteristic zero and $`K` an intermediate field of $`L / \mathbb{Q}` of
finite degree over $`\mathbb{Q}`. The elements of $`K` integral over $`\mathbb{Z}`, as the subring
$`\operatorname{integralClosure}(\mathbb{Z}, L) \cap K` of $`L` (an intersection of subrings), are
the image of the ring of integers $`\mathcal{O} K` under the inclusion of $`K`, so they form a
finitely generated $`\mathbb{Z}`-module. For $`L = \mathbb{C}` this is the coefficient ring of
lattices cut out of a complex vector space by integrality conditions inside a number field, such as
Deligne–Serre's lattice of modular forms whose expansions at every cusp lie in the integers of
$`\mathbb{Q}(\zeta_N)`.

## Main results

* {forward}`IntermediateField.instModuleFiniteIntIntegralClosureInfToSubfield`: the algebraic
  integers of an intermediate field finite over $`\mathbb{Q}` form a finitely generated
  $`\mathbb{Z}`-module.
-/

public section

open NumberField

namespace IntermediateField

variable {L : Type*} [Field L] [CharZero L]

/-- In a field {lean}`L` of characteristic zero, the elements of an intermediate field {lean}`K` of
$`L / \mathbb{Q}` finite over $`\mathbb{Q}` that are integral over $`\mathbb{Z}` form a finitely
generated $`\mathbb{Z}`-module: they are the image of the ring of integers {lean}`𝓞 K`. -/
instance instModuleFiniteIntIntegralClosureInfToSubfield (K : IntermediateField ℚ L)
    [FiniteDimensional ℚ K] :
    Module.Finite ℤ ((integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring : Subring L) := by
  have : NumberField K := {}
  -- the inclusion of `K` into `L`, as a `ℤ`-algebra map
  let ι : K →ₐ[ℤ] L := K.val.toRingHom.toIntAlgHom
  have hι : Function.Injective ι := K.val.injective
  let f : 𝓞 K →ₗ[ℤ] ((integralClosure ℤ L).toSubring ⊓ K.toSubfield.toSubring : Subring L) :=
    { toFun x := ⟨ι x, ⟨x.isIntegral_coe.map ι, (x : K).property⟩⟩
      map_add' x y := by ext; simp [ι]
      map_smul' c x := by ext; simp [ι] }
  refine Module.Finite.of_surjective f fun ⟨y, hyO, hyK⟩ ↦ ?_
  exact ⟨⟨⟨y, hyK⟩, (isIntegral_algHom_iff ι hι).mp hyO⟩, rfl⟩

end IntermediateField
