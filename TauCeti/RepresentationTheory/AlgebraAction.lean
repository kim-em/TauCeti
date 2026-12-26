/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.LinearAlgebra.CliffordAlgebra.GeneratorAutomorphisms.ZeroForm.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.Functoriality
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on the symmetric, exterior and tensor algebras

A representation $`\rho` of a group $`G` on a module $`M` extends to actions of $`G` by algebra
automorphisms on the symmetric algebra $`\operatorname{Sym}(M)`, the exterior algebra $`\Lambda(M)`
and the tensor algebra $`T(M)`: the element $`g` acts by the automorphism induced by the linear map
$`\rho g` on the generators, with inverse the automorphism induced by $`\rho g^{-1}`. These are the
monoid homomorphisms {name}`Representation.symmetricAlgebraAut` (in
{module}`TauCeti.RepresentationTheory.SymmetricAlgebra.Basic`),
{forward}`Representation.exteriorAlgebraAut` and {forward}`Representation.tensorAlgebraAut`. The
automorphisms of $`\Lambda(M)` are the images of the linear automorphisms $`\rho g` under the
vector-stabilizer isomorphism {name}`TauCeti.ExteriorAlgebra.linearEquivEquivVectorStabilizer`.

For a finite-dimensional representation $`V`, an object of {name}`FDRep` for $`k` and $`G` the
resulting actions are instances, which define Mathlib's skew monoid algebras
{name (scope := "Mathlib.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra` $`A\ G`
for $`A` the {name}`SymmetricAlgebra`, the {name}`ExteriorAlgebra`
and the {name}`TensorAlgebra` of $`V` over $`k`, written $`\operatorname{Sym}(V) \rtimes G`,
$`\Lambda(V) \rtimes G` and $`T(V) \rtimes G`, with multiplication
$`\operatorname{single}(g, a) \cdot \operatorname{single}(h, b) = \operatorname{single}(g h, a \cdot (g \bullet b))`.
The instance on $`\operatorname{Sym}(V)` is the bundled action
{name}`Representation.symmetricAlgebraMulSemiringAction`. Each action commutes with scalars of $`k`,
so these skew group algebras are $`k`-algebras; with the scalar instances
{name (scope := "TauCeti.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra.smulCommClass_self`
and
{name (scope := "TauCeti.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra.isScalarTower_self_of_isScalarTower`
of {module -checked}`TauCeti.Algebra.SkewMonoidAlgebra.Basic`, every corner of them is a
$`k`-algebra
({name (scope := "TauCeti.RingTheory.Idempotents.Corner.Basic")}`IsIdempotentElem.Corner.instAlgebra`).

For a finite subgroup of $`\operatorname{SL}_2(\mathbb{C})` acting on $`V = \mathbb{C}^2`, suitable
corners of $`\operatorname{Sym}(V) \rtimes G` and $`\Lambda(V) \rtimes G` are the preprojective and
zigzag algebras of its McKay graph, and suitable corners of quotients of $`T(V) \rtimes G` are the
deformed preprojective algebras.

## Main definitions

* {forward}`Representation.exteriorAlgebraAut`, {forward}`Representation.tensorAlgebraAut`: the
  extensions of $`\rho` to algebra automorphisms of $`\Lambda(M)` and $`T(M)`.
* {forward}`FDRep.symmetricAlgebraAction`, {forward}`FDRep.exteriorAlgebraAction`,
  {forward}`FDRep.tensorAlgebraAction`: the corresponding actions of $`G` on
  $`\operatorname{Sym}(V)`, $`\Lambda(V)` and $`T(V)` for $`V` an object of {name}`FDRep`.

## Main results

* {forward}`Representation.exteriorAlgebraAut_ι`, {forward}`Representation.tensorAlgebraAut_ι`: on
  degree one the extension of $`\rho g` is $`\rho g`.
* {forward}`FDRep.symmetricAlgebraAction_smul`, {forward}`FDRep.exteriorAlgebraAction_smul`,
  {forward}`FDRep.tensorAlgebraAction_smul`: $`g \cdot p` is the automorphism attached to $`g`
  applied to $`p`.
* {forward}`FDRep.symmetricAlgebraAction_smulCommClass`,
  {forward}`FDRep.exteriorAlgebraAction_smulCommClass`,
  {forward}`FDRep.tensorAlgebraAction_smulCommClass`: the actions commute with scalars, so that the
  skew group algebras are $`k`-algebras.

## References

* W. Crawley-Boevey and M. P. Holland, _Noncommutative deformations of Kleinian singularities_,
  Duke Math. J. *92* (1998), 605–635, §1.
* R. S. Huerfano and M. Khovanov, _A category for the adjoint representation_, J. Algebra *246*
  (2001), 514–542, §6.2.
-/

public section

namespace Representation

variable {R G M : Type*} [Group G]

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] (ρ : Representation R G M)

/-- The action of {lean}`G` on the tensor algebra $`T(M)` by algebra automorphisms extending
{lean}`ρ`: the element $`g` acts by the automorphism induced by $`\rho g`, with inverse the one
induced by $`\rho g^{-1}`. -/
noncomputable def tensorAlgebraAut : G →* (TensorAlgebra R M ≃ₐ[R] TensorAlgebra R M) where
  toFun g := AlgEquiv.ofAlgHom (TensorAlgebra.map R (ρ g)) (TensorAlgebra.map R (ρ g⁻¹))
    (TensorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
    (TensorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
  map_one' := AlgEquiv.coe_toAlgHom_injective <| TensorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp
  map_mul' g h := AlgEquiv.coe_toAlgHom_injective <| TensorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp

/-- The automorphism of $`T(M)` attached to {lean}`g` is the algebra map induced by {lean}`ρ g`. -/
@[simp]
theorem tensorAlgebraAut_apply (g : G) (p : TensorAlgebra R M) :
    ρ.tensorAlgebraAut g p = TensorAlgebra.map R (ρ g) p :=
  (rfl)

/-- On degree one, the automorphism of $`T(M)` attached to {lean}`g` is {lean}`ρ g`. -/
theorem tensorAlgebraAut_ι (g : G) (m : M) :
    ρ.tensorAlgebraAut g (TensorAlgebra.ι R m) = TensorAlgebra.ι R (ρ g m) := by
  simp

/-- The inverse of the automorphism of $`T(M)` attached to {lean}`g` is the one attached to
$`g^{-1}`. -/
@[simp]
theorem symm_tensorAlgebraAut (g : G) :
    (ρ.tensorAlgebraAut g).symm = ρ.tensorAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R G M)

/-- The action of {lean}`G` on the exterior algebra $`\Lambda(M)` by algebra automorphisms extending
{lean}`ρ`: the element $`g` acts by the automorphism induced by $`\rho g`, with inverse the one
induced by $`\rho g^{-1}`. It is the image of $`\rho g` under the isomorphism
{name}`TauCeti.ExteriorAlgebra.linearEquivEquivVectorStabilizer` of the linear automorphisms of
{lean}`M` with the vector stabilizer of $`\Lambda(M)`. -/
noncomputable def exteriorAlgebraAut : G →* (ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M) :=
  (CliffordAlgebra.vectorStabilizer (0 : QuadraticForm R M)).subtype.comp <|
    (TauCeti.ExteriorAlgebra.linearEquivEquivVectorStabilizer R M).toMonoidHom.comp <|
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).toMonoidHom.comp ρ.asGroupHom

/-- The automorphism of $`\Lambda(M)` attached to {lean}`g` is the algebra map induced by
{lean}`ρ g`. -/
@[simp]
theorem exteriorAlgebraAut_apply (g : G) (p : ExteriorAlgebra R M) :
    ρ.exteriorAlgebraAut g p = ExteriorAlgebra.map (ρ g) p :=
  DFunLike.congr_fun (TauCeti.ExteriorAlgebra.toAlgHom_linearEquivEquivVectorStabilizer_apply _) p

/-- On degree one, the automorphism of $`\Lambda(M)` attached to {lean}`g` is {lean}`ρ g`. -/
theorem exteriorAlgebraAut_ι (g : G) (m : M) :
    ρ.exteriorAlgebraAut g (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (ρ g m) := by
  simp

/-- The inverse of the automorphism of $`\Lambda(M)` attached to {lean}`g` is the one attached to
$`g^{-1}`. -/
@[simp]
theorem symm_exteriorAlgebraAut (g : G) :
    (ρ.exteriorAlgebraAut g).symm = ρ.exteriorAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

end CommRing

end Representation

namespace FDRep

open Representation

variable {k G : Type*} [Field k] [Group G] (V : FDRep k G)

/-- {lean}`G` acts on $`\operatorname{Sym}(V)` by the algebra automorphisms
{lean}`symmetricAlgebraAut V.ρ`; this is the action defining the skew group algebra
$`\operatorname{Sym}(V) \rtimes G`,
that is, {name (scope := "Mathlib.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra`
of {lean}`SymmetricAlgebra k V` and {lean}`G`. It is the bundled form
{name}`Representation.symmetricAlgebraMulSemiringAction` of the induced representation. -/
noncomputable instance symmetricAlgebraAction : MulSemiringAction G (SymmetricAlgebra k V) :=
  symmetricAlgebraMulSemiringAction V.ρ

/-- {lean}`g` acts on $`\operatorname{Sym}(V)` by the automorphism
{lean}`symmetricAlgebraAut V.ρ g`. -/
@[simp]
theorem symmetricAlgebraAction_smul (g : G) (p : SymmetricAlgebra k V) :
    g • p = symmetricAlgebraAut V.ρ g p := by
  rw [symmetricAlgebraAut_apply, ← symmetricAlgebra_apply]
  exact symmetricAlgebraMulSemiringAction_smul V.ρ g p

/-- The action of {lean}`G` on $`\operatorname{Sym}(V)` commutes with scalars, which makes
$`\operatorname{Sym}(V) \rtimes G` a {lean}`k`-algebra. -/
instance symmetricAlgebraAction_smulCommClass : SMulCommClass G k (SymmetricAlgebra k V) :=
  smulCommClass_symmetricAlgebraMulSemiringAction V.ρ

/-- {lean}`G` acts on $`\Lambda(V)` by the algebra automorphisms {lean}`exteriorAlgebraAut V.ρ`;
this is the action defining the skew group algebra
$`\Lambda(V) \rtimes G`,
that is, {name (scope := "Mathlib.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra`
of {lean}`ExteriorAlgebra k V` and {lean}`G`. -/
noncomputable instance exteriorAlgebraAction : MulSemiringAction G (ExteriorAlgebra k V) :=
  MulSemiringAction.compHom (ExteriorAlgebra k V) (exteriorAlgebraAut V.ρ)

/-- {lean}`g` acts on $`\Lambda(V)` by the automorphism {lean}`exteriorAlgebraAut V.ρ g`. -/
@[simp]
theorem exteriorAlgebraAction_smul (g : G) (p : ExteriorAlgebra k V) :
    g • p = exteriorAlgebraAut V.ρ g p :=
  (rfl)

/-- The action of {lean}`G` on $`\Lambda(V)` commutes with scalars, which makes
$`\Lambda(V) \rtimes G` a {lean}`k`-algebra. -/
instance exteriorAlgebraAction_smulCommClass : SMulCommClass G k (ExteriorAlgebra k V) :=
  ⟨fun g c p ↦ by simp only [exteriorAlgebraAction_smul, map_smul]⟩

/-- {lean}`G` acts on $`T(V)` by the algebra automorphisms {lean}`tensorAlgebraAut V.ρ`; this is the
action defining the skew group algebra
$`T(V) \rtimes G`,
that is, {name (scope := "Mathlib.Algebra.SkewMonoidAlgebra.Basic")}`SkewMonoidAlgebra`
of {lean}`TensorAlgebra k V` and {lean}`G`. -/
noncomputable instance tensorAlgebraAction : MulSemiringAction G (TensorAlgebra k V) :=
  MulSemiringAction.compHom (TensorAlgebra k V) (tensorAlgebraAut V.ρ)

/-- {lean}`g` acts on $`T(V)` by the automorphism {lean}`tensorAlgebraAut V.ρ g`. -/
@[simp]
theorem tensorAlgebraAction_smul (g : G) (p : TensorAlgebra k V) :
    g • p = tensorAlgebraAut V.ρ g p :=
  (rfl)

/-- The action of {lean}`G` on $`T(V)` commutes with scalars, which makes $`T(V) \rtimes G` a
{lean}`k`-algebra. -/
instance tensorAlgebraAction_smulCommClass : SMulCommClass G k (TensorAlgebra k V) :=
  ⟨fun g c p ↦ by simp only [tensorAlgebraAction_smul, map_smul]⟩

end FDRep
