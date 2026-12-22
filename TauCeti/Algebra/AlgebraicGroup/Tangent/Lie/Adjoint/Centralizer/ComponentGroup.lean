/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Component groups of centralizers of Lie algebra elements

Let $`G = \operatorname{Spec} H` be an affine group of finite type over an algebraically closed
field $`k`, with Lie algebra $`\mathfrak{g}`, and let $`x \in \mathfrak{g}`. The component group of
the centralizer is the finite group $`A(x) = \pi_0(C_G(x))`, written
{name}`TauCeti.HopfIdeal.ComponentGroup` of {name}`TauCeti.centralizerHopfIdeal` $`H` $`x`
(centralizerHopfIdeal H x, ComponentGroup). By the general theory of component groups of closed
subgroups ({name}`TauCeti.HopfIdeal.quotientMulEquivComponentGroup`) it is
$`C_G(x)(k) \mathbin{/} C_G(x)^\circ(k)`, and {name}`TauCeti.HopfIdeal.componentGroupInclusion` maps
it to $`\pi_0(G)`.

This file supplies the two comparison maps between these groups for different elements and
groups.

* Conjugation: a rational point $`g` gives an isomorphism
  $`A(x) \simeq_{*} A(\operatorname{Ad}(g)\, x)`, sending the component of $`c` to the component of
  $`gcg^{-1}` ({forward}`TauCeti.centralizerComponentGroupConjugationEquiv`). It rests on
  $`C_G(\operatorname{Ad}(g)\, x) = g\, C_G(x)\, g^{-1}`; here $`\operatorname{Ad}` is
  {name (full := TauCeti.Comodule.basePointsRepresentation)}`Comodule.basePointsRepresentation`.
* Homomorphisms: a homomorphism $`\varphi : G' \to G` of affine groups, given by its coordinate
  arrow $`f : H \longrightarrow K` with $`G' = \operatorname{Spec} K`, maps $`C_G'(x)` into
  $`C_G(d\varphi\, x)` and so induces a group homomorphism from $`A_{G'}(x)` to $`A_G(d\varphi\, x)`
  ({forward}`TauCeti.centralizerComponentGroupMap`), sending the component of $`c` to the component
  of $`\varphi(c)`. This map is not asserted to be injective. If the coordinate map of $`\varphi` is
  injective, so that $`\varphi` is surjective on rational points, and $`C_G'(x)` is the full inverse
  image of $`C_G(d\varphi\, x)`, it is surjective
  ({forward}`TauCeti.centralizerComponentGroupMap_surjective`, from
  {name}`TauCeti.HopfIdeal.componentGroupMap_surjective`). In characteristic zero this applies to
  every isogeny ({forward}`TauCeti.centralizerComponentGroupMap_surjective_of_isIsogeny`), in
  particular to central isogenies of semisimple groups, where the map need not be injective: for the
  regular nilpotent of $`\mathfrak{sl}_2` it is the map from $`\pi_0` of the centralizer
  $`\{\pm 1\} \times G_a` in $`\operatorname{SL}_2` onto the trivial component group of the
  centralizer $`G_a` in $`\operatorname{PGL}_2`.

## References

* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_,
  Van Nostrand Reinhold, 1993, §6.1, for the component groups $`A(x)` of centralizers.
* J. S. Milne, _Algebraic Groups_ (2017), Proposition 2.37 and Chapter 10.
-/

public section

open CategoryTheory Derivation WithConv

namespace TauCeti

universe u

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] Derivation.adjointComodule

section Conjugation

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *Conjugation of centralizer component groups.* Conjugation by a rational point {lean}`g` of $`G`
identifies the component group of $`C_G(x)` with that of
$`C_G(\operatorname{Ad}(g)\, x) = g\, C_G(x)\, g^{-1}`. -/
noncomputable def centralizerComponentGroupConjugationEquiv
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    (centralizerHopfIdeal H x).ComponentGroup ≃*
      (centralizerHopfIdeal H (Comodule.basePointsRepresentation (H := H) _ g x)).ComponentGroup :=
  HopfIdeal.componentGroupConjugationEquiv _ _ g
    (centralizerHopfIdeal_basePointsRepresentation x g)

/-- On rational points, conjugation of centralizer component groups sends the component of {lean}`c`
to the component of $`gcg^{-1}`. -/
@[simp]
theorem centralizerComponentGroupConjugationEquiv_rationalComponentMap
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
    (c : CommHopfAlgCat.quotientPointsSubgroup H.obj (centralizerHopfIdeal H x)
      (CommAlgCat.of k k)) :
    centralizerComponentGroupConjugationEquiv x g
        ((centralizerHopfIdeal H x).rationalComponentMap c) =
      HopfIdeal.rationalComponentMap
        (centralizerHopfIdeal H (Comodule.basePointsRepresentation (H := H) _ g x))
        ⟨g * c * g⁻¹, centralizerHopfIdeal_basePointsRepresentation x g ▸
          (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff _ g c).mpr c.property⟩ :=
  HopfIdeal.componentGroupConjugationEquiv_rationalComponentMap _ _ g _ c

end Conjugation

section Map

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- *Centralizer component groups under homomorphisms.* A homomorphism $`\varphi : G' \to G` of
affine groups induces $`\pi_0(C_{G'}(x)) \to \pi_0(C_G(d\varphi\, x))` (a group homomorphism). -/
noncomputable def centralizerComponentGroupMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    (centralizerHopfIdeal K x).ComponentGroup →*
      (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).ComponentGroup :=
  HopfIdeal.componentGroupMap _ _ f ((toBialgHom f).map_centralizerHopfIdeal_le x)

/-- On rational points, the induced map of centralizer component groups sends the component of
{lean}`c` to the component of $`\varphi(c)`. -/
@[simp]
theorem centralizerComponentGroupMap_rationalComponentMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (c : CommHopfAlgCat.quotientPointsSubgroup K.obj (centralizerHopfIdeal K x)
      (CommAlgCat.of k k)) :
    centralizerComponentGroupMap f x ((centralizerHopfIdeal K x).rationalComponentMap c) =
      (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).rationalComponentMap
        ⟨BialgHom.mapDomain (A := k) (toBialgHom f) c,
          CommHopfAlgCat.mapDomain_mem_quotientPointsSubgroup_of_map_le f.hom
            ((toBialgHom f).map_centralizerHopfIdeal_le x) _ c.property⟩ :=
  HopfIdeal.componentGroupMap_rationalComponentMap _ _ f _ c

/-- *Surjectivity of centralizer component group maps.* Let $`\varphi : G' \to G` be a homomorphism
of affine groups whose coordinate map is injective, so that $`\varphi` is surjective on rational
points, and suppose $`C_G'(x)` is the scheme-theoretic inverse image of $`C_G(d\varphi\, x)`. Then
$`\pi_0(C_{G'}(x)) \to \pi_0(C_G(d\varphi\, x))` (a group homomorphism) is surjective. -/
theorem centralizerComponentGroupMap_surjective (f : H ⟶ K)
    (hf : Function.Injective (toBialgHom f))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hx : (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).map (toBialgHom f) =
      centralizerHopfIdeal K x) :
    Function.Surjective (centralizerComponentGroupMap f x) :=
  HopfIdeal.componentGroupMap_surjective _ _ f hf hx

/-- In characteristic zero, an isogeny $`\varphi : G' \to G` induces a surjection
$`\pi_0(C_{G'}(x)) \to \pi_0(C_G(d\varphi\, x))` (a group homomorphism) of centralizer component
groups. This includes central isogenies of semisimple groups, for which the map need not be
injective. -/
theorem centralizerComponentGroupMap_surjective_of_isIsogeny [CharZero k] (f : H ⟶ K)
    (hf : CommHopfAlgCat.IsIsogeny f.hom) (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Function.Surjective (centralizerComponentGroupMap f x) :=
  centralizerComponentGroupMap_surjective f hf.injective x
    (hf.map_centralizerHopfIdeal_of_charZero x)

end Map

end TauCeti
