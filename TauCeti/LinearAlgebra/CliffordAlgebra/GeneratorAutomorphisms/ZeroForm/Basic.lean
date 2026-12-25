/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.GeneratorAutomorphisms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Vector-preserving automorphisms for the zero form

The vector stabilizer {name}`CliffordAlgebra.vectorStabilizer` of $`Q` is the group of algebra
automorphisms of the Clifford algebra {name}`CliffordAlgebra` of $`Q` that map the vectors onto
themselves. When the generator map and the scalar map of the Clifford algebra are injective, for
instance when $`2` is invertible in $`R`, it is the image of the orthogonal group of $`Q`
({name}`CliffordAlgebra.orthogonalGroupEquivVectorStabilizer`), with no nondegeneracy hypothesis on
$`Q`. This file works out the degenerate extreme, the zero form, where the Clifford algebra is the
exterior algebra and both maps are injective over every commutative ring.

Every linear automorphism of $`M` is an isometry of the zero form, so the vector stabilizer of
the exterior algebra {name}`ExteriorAlgebra` of $`M` over $`R` is a copy of the group of linear
automorphisms of $`M`, acting through the exterior algebra functor {name}`ExteriorAlgebra.map`
({forward}`TauCeti.ExteriorAlgebra.linearEquivEquivVectorStabilizer`).

In higher rank the vector stabilizer of the exterior algebra is in general a proper subgroup of all
automorphisms: for instance, on $`\bigwedge(R^2)` the assignment $`e_1 \mapsto e_1 + e_1 \land e_2`,
$`e_2 \mapsto e_2` extends to an automorphism that moves the vector $`e_1` out of $`R^2`.

## Main definitions

* {forward}`TauCeti.ExteriorAlgebra.linearEquivEquivVectorStabilizer`: the group isomorphism from
  the linear automorphisms of $`M` onto the vector stabilizer of the exterior algebra
  {name}`ExteriorAlgebra` of $`M` over $`R`.

## Main results

* {forward}`TauCeti.ExteriorAlgebra.toAlgHom_linearEquivEquivVectorStabilizer_apply`: the
  automorphism attached to $`f` is {name}`ExteriorAlgebra.map` applied to $`f`.

## References

* J. Gallier, _Clifford algebras, Clifford groups, and a generalization of the quaternions_,
  arXiv:0805.0311v3, Definition 1.3 and Theorem 1.4.
-/

public section

universe u v

namespace TauCeti.ExteriorAlgebra

open _root_.ExteriorAlgebra

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

variable (R M) in
/-- *The vector stabilizer of the exterior algebra.* Every linear automorphism $`f` of {lean}`M` is
an isometry of the zero form, so it induces an automorphism of {lean}`ExteriorAlgebra R M` that maps
the vectors onto themselves, namely {name}`ExteriorAlgebra.map` applied to $`f`
({forward}`TauCeti.ExteriorAlgebra.toAlgHom_linearEquivEquivVectorStabilizer_apply`). Every
automorphism of the exterior algebra that maps the vectors onto themselves arises from exactly one
$`f`, and composition of automorphisms corresponds to composition of linear maps. This holds over
every commutative ring, with no invertibility assumption on $`2`: it is
{name}`CliffordAlgebra.orthogonalGroupEquivVectorStabilizer` for the zero form, whose generator map
{name}`ExteriorAlgebra.ι` and scalar map are injective over every commutative ring. -/
noncomputable def linearEquivEquivVectorStabilizer :
    (M ≃ₗ[R] M) ≃* CliffordAlgebra.vectorStabilizer (0 : QuadraticForm R M) :=
  -- Every linear automorphism of `M` preserves the zero form.
  (Subgroup.topEquiv.symm.trans <| MulEquiv.subgroupCongr <| Eq.symm <| eq_top_iff.mpr fun _ _ ↦
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun _ ↦ zero_apply _).trans
    (CliffordAlgebra.orthogonalGroupEquivVectorStabilizer _ ι_leftInverse.injective
      (algebraMap_leftInverse M).injective)

/-- On generators, the automorphism attached to {lean}`f` applies {lean}`f`. -/
@[simp]
theorem linearEquivEquivVectorStabilizer_apply_ι (f : M ≃ₗ[R] M) (m : M) :
    (linearEquivEquivVectorStabilizer R M f :
      ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M) (ι R m) = ι R (f m) := by
  rw [linearEquivEquivVectorStabilizer, MulEquiv.trans_apply,
    CliffordAlgebra.orthogonalGroupEquivVectorStabilizer_apply_ι]
  simp

/-- *The vector stabilizer acts through the exterior algebra functor*: the automorphism attached
to a linear automorphism {lean}`f` of {lean}`M` is {name}`ExteriorAlgebra.map` applied to $`f`. -/
@[simp]
theorem toAlgHom_linearEquivEquivVectorStabilizer_apply (f : M ≃ₗ[R] M) :
    ((linearEquivEquivVectorStabilizer R M f : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M) :
      ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M) = map (f : M →ₗ[R] M) :=
  hom_ext <| LinearMap.ext fun m ↦ by simp

/-- The linear automorphism underlying {lean}`φ` in the vector stabilizer of the exterior algebra is
characterized by its action on generators. -/
@[simp]
theorem ι_linearEquivEquivVectorStabilizer_symm_apply
    (φ : CliffordAlgebra.vectorStabilizer (0 : QuadraticForm R M)) (m : M) :
    ι R ((linearEquivEquivVectorStabilizer R M).symm φ m) =
      (φ : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M) (ι R m) := by
  rw [linearEquivEquivVectorStabilizer, MulEquiv.symm_trans_apply]
  simp

end TauCeti.ExteriorAlgebra
