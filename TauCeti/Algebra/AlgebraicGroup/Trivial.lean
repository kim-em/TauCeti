/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial affine group

This file records the functor-of-points calculation for the trivial affine group scheme. Its
coordinate Hopf algebra is the base ring $`R`, with Mathlib's canonical Hopf algebra structure on
$`R` over itself. For every commutative $`R`-algebra $`A`, there is exactly one $`R`-algebra
homomorphism
{lean}`∀ (R A : Type) [CommSemiring R] [CommSemiring A] [Algebra R A], Subsingleton (R →ₐ[R] A)`,
namely {name}`Algebra.ofId` applied to $`R` and $`A`; consequently the convolution group of
$`A`-points is the one-element group {name}`PUnit`.

The scheme $`\operatorname{Spec} R` over $`\operatorname{Spec} R` represents the trivial
group-valued functor and is the terminal affine group scheme over $`R`.

## Main declarations

* {forward}`TauCeti.TrivialGroup.finiteTypeCoordinateHopfAlgebra`: the coordinate Hopf algebra $`R`
  of the trivial group, as a finite-type Hopf algebra.
* {forward}`TauCeti.TrivialGroup.pointsMulEquiv`: the convolution group of points is {name}`PUnit`.
* {forward}`TauCeti.TrivialGroup.pointsMulEquiv_mapValue`: the equivalence is natural in the value
  algebra.

## References

This uses Mathlib's {name}`Algebra.ofId`, its instance {name}`Algebra.subsingleton_id` (there is at
most one $`R`-algebra map $`R \to A`), and the canonical Hopf algebra
structure on $`R` over itself from {module}`Mathlib.RingTheory.HopfAlgebra.Basic`.
-/

public section

open WithConv

universe u v w

variable {R : Type u} {A : Type v}
variable [CommSemiring R]

namespace WithConv

section Semiring

variable [Semiring A] [Algebra R A]

/-- The underlying algebra map of a convolution point out of the base ring is {name}`Algebra.ofId`.
The value algebra need not be commutative. -/
@[simp]
theorem ofConv_eq_ofId (f : WithConv (R →ₐ[R] A)) :
    f.ofConv = Algebra.ofId R A :=
  Subsingleton.elim _ _

end Semiring

section CommSemiring

variable [CommSemiring A] [Algebra R A]

/-- The unique convolution point is the identity point. -/
theorem convPoint_eq_one (f : WithConv (R →ₐ[R] A)) : f = 1 :=
  WithConv.ext (Subsingleton.elim _ _)

/-- The identity normal form for trivial-group convolution points, as a simp proposition. -/
@[simp]
theorem convPoint_eq_one_iff (f : WithConv (R →ₐ[R] A)) : f = 1 ↔ True :=
  ⟨fun _ => trivial, fun _ => convPoint_eq_one f⟩

end CommSemiring

end WithConv

variable [CommSemiring A] [Algebra R A]

namespace TauCeti

namespace TrivialGroup

/-- The functor of points of the trivial affine group is the one-element group.

The source is the convolution group of {lean}`R`-algebra maps out of the Hopf algebra {lean}`R`;
since there is only one such algebra map, the convolution group is multiplicatively equivalent to
{name}`PUnit`. -/
noncomputable def pointsMulEquiv : WithConv (R →ₐ[R] A) ≃* PUnit.{1} :=
  letI : Unique (R →ₐ[R] A) :=
    { default := Algebra.ofId R A, uniq _ := Subsingleton.elim _ _ }
  MulEquiv.ofUnique

/-- The equivalence sends every convolution point to the unique element of {name}`PUnit`. -/
@[simp]
theorem pointsMulEquiv_apply (f : WithConv (R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) f = PUnit.unit :=
  Subsingleton.elim _ _

/-- The inverse equivalence sends the unique element of {name}`PUnit` to {lean}`Algebra.ofId R A`.
-/
@[simp]
theorem pointsMulEquiv_symm_apply (u : PUnit.{1}) :
    (pointsMulEquiv (R := R) (A := A)).symm u = toConv (Algebra.ofId R A) :=
  WithConv.ext (Subsingleton.elim _ _)

section Naturality

variable {B : Type w} [CommSemiring B] [Algebra R B]

/-- The trivial-group points equivalence is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B) (f : WithConv (R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := B)
        (AlgHom.mapValue (H := R) φ f) =
      pointsMulEquiv (R := R) (A := A) f :=
  Subsingleton.elim _ _

/-- Naturality of the inverse trivial-group points equivalence in the value algebra. -/
theorem mapValue_pointsMulEquiv_symm_apply (φ : A →ₐ[R] B) (u : PUnit.{1}) :
    AlgHom.mapValue (H := R) φ ((pointsMulEquiv (R := R) (A := A)).symm u) =
      (pointsMulEquiv (R := R) (A := B)).symm u := by
  apply (pointsMulEquiv (R := R) (A := B)).injective
  rw [pointsMulEquiv_mapValue]

end Naturality

/-- The coordinate Hopf algebra {lean}`K` of the trivial affine group over {lean}`K`, as a
finite-type Hopf algebra. -/
noncomputable abbrev finiteTypeCoordinateHopfAlgebra (K : Type u) [CommRing K] :
    FiniteTypeCommHopfAlgCat.{u, u} K :=
  FiniteTypeCommHopfAlgCat.of K K

end TrivialGroup

end TauCeti
