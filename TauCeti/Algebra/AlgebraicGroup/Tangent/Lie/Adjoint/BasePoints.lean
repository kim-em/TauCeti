/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
import TauCeti.Algebra.Lie.Sl2.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base-valued rational points act by Lie automorphisms on the tangent Lie algebra

For a commutative Hopf algebra $`H` over $`R` with finite projective augmentation cotangent space,
{name}`Derivation.adjointLieEquiv` gives the Lie-automorphism action of $`A`-valued points on the
scalar extension $`A \otimes_{R} \operatorname{Lie}(G)` for $`A` an object of {name}`CommAlgCat`
over $`R` in universe $`\max(u, v)`. Specializing along {forward_lean}`R → ULift R` and contracting
the scalar factor shows that every base-valued point $`g` in {name}`WithConv` of the $`R`-algebra
homomorphisms from $`H` to $`R` acts directly on the unextended Lie algebra the $`R`-linear dual of
the cotangent space of $`H` over $`R` by a Lie algebra automorphism
({forward}`Derivation.basePointsAdjointLieEquiv`), with $`R` and $`H` in independent universes.
Consequently, base-valued points carry $`sl_2` triples in $`\operatorname{Lie}(G)` to $`sl_2`
triples ({forward}`IsSl2Triple.basePointsRepresentation_adjointComodule`).

## Main declarations

* {forward}`Derivation.basePointsRepresentation_adjointComodule_bracket`:
  {name (full := TauCeti.Comodule.basePointsRepresentation)}`basePointsRepresentation` of the
  adjoint comodule preserves the Lie bracket.
* {forward}`Derivation.basePointsAdjointLieEquiv`: the Lie algebra automorphism of
  {forward_lean (ns := TauCeti)}`Module.Dual R (Bialgebra.CotangentSpace R H)`
  attached to a base-valued point.
* {forward}`IsSl2Triple.basePointsRepresentation_adjointComodule`: the base-point adjoint action
  carries $`sl_2` triples to $`sl_2` triples.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §10.a and item 10.20.
-/

public section

open scoped TensorProduct
open WithConv

namespace Derivation

open TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The representation of base-valued points on the cotangent-dual Lie algebra preserves the Lie
bracket. -/
@[simp]
theorem basePointsRepresentation_adjointComodule_bracket
    (g : WithConv (H →ₐ[R] R))
    (x y : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g ⁅x, y⁆ =
      ⁅Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g x,
        Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g y⁆ := by
  let := adjointComodule (R := R) (H := H)
  let A : CommAlgCat.{max u v} R := CommAlgCat.of R (ULift.{max u v} R)
  let g' : HopfAlgebra.points (H := H) A := AlgHom.mapValue (Algebra.ofId R A) g
  have hbr := endOfPoint_adjointComodule_bracket A g'
    ((1 : A) ⊗ₜ[R] x) ((1 : A) ⊗ₜ[R] y)
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, g',
    Comodule.endOfPoint_mapValue_algebraOfId_tmul] at hbr
  have hproj := congrArg
    ((TensorProduct.lid R (Module.Dual R (Bialgebra.CotangentSpace R H))).toLinearMap.comp
      ((ULift.algEquiv (R := R) (A := R)).toLinearMap.rTensor
        (Module.Dual R (Bialgebra.CotangentSpace R H)))) hbr
  simpa using hproj

/-- Every base-valued point acts on the cotangent-dual Lie algebra by a Lie algebra automorphism. -/
noncomputable def basePointsAdjointLieEquiv (g : WithConv (H →ₐ[R] R)) :
    LieEquiv R (Module.Dual R (Bialgebra.CotangentSpace R H))
      (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  letI := adjointComodule (R := R) (H := H)
  { toFun := Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g
    invFun := Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g⁻¹
    map_add' := (Comodule.basePointsRepresentation _ g).map_add'
    map_smul' := (Comodule.basePointsRepresentation _ g).map_smul'
    map_lie' := fun {x y} ↦ basePointsRepresentation_adjointComodule_bracket g x y
    left_inv := Representation.inv_self_apply _ g
    right_inv := Representation.self_inv_apply _ g }

/-- {name}`Derivation.basePointsAdjointLieEquiv` acts by {name}`Comodule.basePointsRepresentation`
of the adjoint comodule. -/
@[simp]
theorem basePointsAdjointLieEquiv_apply (g : WithConv (H →ₐ[R] R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    basePointsAdjointLieEquiv (R := R) (H := H) g x =
      Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g x := by
  let := adjointComodule (R := R) (H := H)
  rfl

/-- The underlying linear map of {name}`Derivation.basePointsAdjointLieEquiv` is the base-point
action of the adjoint comodule. -/
@[simp]
theorem basePointsAdjointLieEquiv_toLinearMap (g : WithConv (H →ₐ[R] R)) :
    letI := adjointComodule (R := R) (H := H)
    (basePointsAdjointLieEquiv (R := R) (H := H) g).toLinearMap =
      Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g := by
  let := adjointComodule (R := R) (H := H)
  exact LinearMap.ext fun x ↦ basePointsAdjointLieEquiv_apply g x

/-- The identity point acts as the identity Lie automorphism. -/
@[simp]
theorem basePointsAdjointLieEquiv_one :
    basePointsAdjointLieEquiv (R := R) (H := H) 1 = 1 := by
  let := adjointComodule (R := R) (H := H)
  refine LieEquiv.ext fun x ↦ ?_
  simp [one_apply_eq_self]

/-- Convolution multiplication of base-valued points corresponds to composition of their adjoint
Lie automorphisms. -/
@[simp]
theorem basePointsAdjointLieEquiv_mul (g h : WithConv (H →ₐ[R] R)) :
    basePointsAdjointLieEquiv (R := R) (H := H) (g * h) =
      (basePointsAdjointLieEquiv (R := R) (H := H) h).trans
        (basePointsAdjointLieEquiv (R := R) (H := H) g) := by
  let := adjointComodule (R := R) (H := H)
  refine LieEquiv.ext fun x ↦ ?_
  simp [mul_apply_eq_comp]

/-- The inverse of the adjoint Lie automorphism of {lean}`g` is the automorphism of $`g^{-1}`. -/
@[simp]
theorem basePointsAdjointLieEquiv_symm (g : WithConv (H →ₐ[R] R)) :
    (basePointsAdjointLieEquiv (R := R) (H := H) g).symm =
      basePointsAdjointLieEquiv (R := R) (H := H) g⁻¹ := by
  refine LieEquiv.ext fun x ↦ ?_
  apply (basePointsAdjointLieEquiv (R := R) (H := H) g).symm_apply_eq.mpr
  have h := congrArg
    (fun e : LieEquiv R (Module.Dual R (Bialgebra.CotangentSpace R H))
        (Module.Dual R (Bialgebra.CotangentSpace R H)) => e x)
    (basePointsAdjointLieEquiv_mul (R := R) (H := H) g g⁻¹)
  simpa only [mul_inv_cancel, basePointsAdjointLieEquiv_one, one_apply_eq_self,
    LieEquiv.trans_apply] using h

end Derivation

namespace IsSl2Triple

open TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- Acting by a base-valued point under the adjoint representation carries an $`sl_2` triple in the
tangent Lie algebra to an $`sl_2` triple. -/
theorem basePointsRepresentation_adjointComodule
    {h e f : Module.Dual R (Bialgebra.CotangentSpace R H)} (t : IsSl2Triple h e f)
    (g : WithConv (H →ₐ[R] R)) :
    letI := Derivation.adjointComodule (R := R) (H := H)
    IsSl2Triple
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g h)
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g e)
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g f) := by
  let := Derivation.adjointComodule (R := R) (H := H)
  simpa only [Derivation.basePointsAdjointLieEquiv_apply] using
    t.mapLieEquiv (Derivation.basePointsAdjointLieEquiv (R := R) (H := H) g)

end IsSl2Triple
