/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coinvariants of smooth representations

Let $`G` be a topological group with separately continuous multiplication and $`N` a normal
subgroup. The $`N`-coinvariants $`V_N` of a smooth representation $`V` of $`G` form a smooth
representation of the quotient group $`G / N` in the quotient topology: the stabilizer of a class
$`\operatorname{mk}(v)` contains the image of the stabilizer of $`v`. This gives a functor from
smooth representations of $`G` to smooth representations of $`G / N`. For a parabolic subgroup
$`P = M \ltimes N` with Levi factor $`M` take $`G = P`. Restriction
({name}`TauCeti.SmoothRep.resFunctor`) along the canonical composite
$`M \hookrightarrow P \to P / N` then gives the unnormalised Jacquet functor.

## Main definitions

* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsFunctor`: the functor
  $`\operatorname{SmoothRep}(A, G) \Rightarrow \operatorname{SmoothRep}(A, G / N)` sending $`V` to
  $`V_N`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsMkQ`: the projection $`V \longrightarrow V_N`,
  as a morphism of smooth representations of $`G`.

## Main results

* {forward}`Representation.instIsSmoothToCoinvariants`: coinvariants of a smooth representation are
  smooth.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsFunctor_obj_obj`,
  {forward}`TauCeti.SmoothRep.quotientToCoinvariantsFunctor_comp_ι`,
  {forward}`TauCeti.SmoothRep.quotientToCoinvariantsFunctor_map_hom_hom_apply_mk`: the functor
  agrees with Mathlib's {name}`Rep.quotientToCoinvariantsFunctor`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsMkQ_hom_hom_apply`,
  {forward}`TauCeti.SmoothRep.quotientToCoinvariantsMkQ_naturality`: the projection sends $`v` to
  its class and is natural in $`V`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsDesc`: the universal property of the projection.
  A morphism from $`V` to the restriction of a representation of $`G / N` factors through $`V_N`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsFunctor_hom_ext`: the factorization is unique.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsAdjunction`: the functor of coinvariants is left
  adjoint to restriction along $`G \to G / N`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
* C. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften *335*, Springer (2006), §2.4.
-/

public section


open CategoryTheory Representation

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V) (S : Subgroup G) [S.Normal]

/-- The {lean}`S`-coinvariants of a smooth representation of {lean}`G`, as a representation of
{lean}`G`, are smooth: the quotient map onto them is a surjective intertwining map. -/
instance instIsSmoothToCoinvariants [IsSmooth ρ] : IsSmooth (ρ.toCoinvariants S) :=
  IsSmooth.of_surjective (ρ := ρ) (ρ.toCoinvariantsMkQ S) (Coinvariants.mk_surjective _)

end Representation

namespace TauCeti

namespace SmoothRep

universe w u v

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]

/-- *Coinvariants as a functor of smooth representations.* For a normal subgroup {lean}`N`, the
functor sending a smooth representation $`V` of {lean}`G` to its {lean}`N`-coinvariants $`V_N`, a
smooth representation of $`G / N`. It lifts Mathlib's {name}`Rep.quotientToCoinvariantsFunctor`. -/
-- The definition is exposed because the statements below need it: the class `Coinvariants.mk _ v`
-- has the type of a vector of `(quotientToCoinvariantsFunctor A N).obj V` only after unfolding.
@[expose] noncomputable def quotientToCoinvariantsFunctor :
    SmoothRep.{w} A G ⥤ SmoothRep.{w} A (G ⧸ N) :=
  ObjectProperty.lift _ (ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N)
    fun V ↦ inferInstanceAs (IsSmooth (V.obj.ρ.quotientToCoinvariants N))

/-- The representation underlying the coinvariants of {lean}`V` is Mathlib's
{name}`Rep.quotientToCoinvariants`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_obj_obj (V : SmoothRep.{w} A G) :
    ((quotientToCoinvariantsFunctor A N).obj V).obj = V.obj.quotientToCoinvariants N :=
  (rfl)

/-- Taking coinvariants of smooth representations and then forgetting smoothness is taking
coinvariants in {name}`Rep`. -/
theorem quotientToCoinvariantsFunctor_comp_ι :
    quotientToCoinvariantsFunctor.{w} A N ⋙ ι A (G ⧸ N) =
      ι A G ⋙ Rep.quotientToCoinvariantsFunctor A N :=
  (rfl)

/-- On the class of {lean}`v`, the functor of coinvariants applies the underlying map of {lean}`f`
to {lean}`v`. -/
@[simp]
theorem quotientToCoinvariantsFunctor_map_hom_hom_apply_mk {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (v : V.obj) :
    ((quotientToCoinvariantsFunctor A N).map f).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (f.hom.hom v) :=
  -- By definition, the functor applies `Coinvariants.map` to the restriction of `f` to `N`.
  (DFunLike.congr_fun (Rep.hom_ofHom _) _).trans
    (Coinvariants.map_mk (Rep.resMap N.subtype f.hom).hom v)

/-- *The projection $`V \longrightarrow V_N`.* It is a morphism of smooth representations of
{lean}`G`, where the target is the coinvariants restricted along the quotient map $`G \to G / N`. -/
noncomputable def quotientToCoinvariantsMkQ (V : SmoothRep.{w} A G) :
    V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj
      ((quotientToCoinvariantsFunctor A N).obj V) :=
  -- The restriction of the coinvariants along `mk'` is the `G`-representation `toCoinvariants`.
  ObjectProperty.homMk (Rep.toCoinvariantsMkQ V.obj N)

/-- The projection sends {lean}`v` to its class in the coinvariants. This is not a {tactic}`simp`
lemma, because {tactic}`simp` first rewrites the restricted representation in the type of its left
side. -/
theorem quotientToCoinvariantsMkQ_hom_hom_apply (V : SmoothRep.{w} A G) (v : V.obj) :
    (quotientToCoinvariantsMkQ A N V).hom.hom v = Coinvariants.mk (V.obj.ρ.comp N.subtype) v :=
  (rfl)

variable {A N}

/-- *The universal property of the coinvariants.* A morphism from {lean}`V` to the restriction of a
smooth representation {lean}`W` of $`G / N` factors through the projection $`V \longrightarrow V_N`.
-/
noncomputable def quotientToCoinvariantsDesc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    (quotientToCoinvariantsFunctor A N).obj V ⟶ W :=
  ObjectProperty.homMk ((Rep.quotientToCoinvariantsHomEquiv N V.obj W.obj).symm f.hom)

/-- The morphism out of the coinvariants induced by {lean}`f` sends the class of {lean}`v` to
{lean}`f v`. -/
@[simp]
theorem quotientToCoinvariantsDesc_hom_hom_apply_mk {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W)
    (v : V.obj) :
    (quotientToCoinvariantsDesc f).hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      f.hom.hom v :=
  Rep.quotientToCoinvariantsHomEquiv_symm_apply_hom_mk N V.obj W.obj f.hom v

/-- The projection $`V \longrightarrow V_N` followed by the morphism induced by {lean}`f` is
{lean}`f`. Together with {forward}`quotientToCoinvariantsFunctor_hom_ext`, this characterizes the
induced morphism. -/
@[reassoc (attr := simp)]
theorem quotientToCoinvariantsMkQ_desc {V : SmoothRep.{w} A G} {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    quotientToCoinvariantsMkQ A N V ≫
      (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map
        (quotientToCoinvariantsDesc f) = f := by
  -- The restriction of `W` in `SmoothRep` is the restriction of `W.obj` in `Rep` by definition.
  have h := (Rep.toCoinvariantsHomEquiv_apply _ _).symm.trans <|
    (Rep.quotientToCoinvariantsHomEquiv_apply N V.obj W.obj _).symm.trans <|
      (Rep.quotientToCoinvariantsHomEquiv N V.obj W.obj).apply_symm_apply f.hom
  exact ObjectProperty.hom_ext _ h

variable (A N)

/-- *Coinvariants are left adjoint to restriction* along the quotient map $`G \to G / N`. This is
the adjunction {name}`Rep.quotientToCoinvariantsAdjunction` for all representations, restricted to
the smooth ones. The unit is the projection $`V \longrightarrow V_N`, and the counit is the morphism
induced by the identity. -/
noncomputable def quotientToCoinvariantsAdjunction :
    quotientToCoinvariantsFunctor.{w} A N ⊣
      resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N) :=
  -- Both functors commute with the inclusion into all representations by definition.
  (Rep.quotientToCoinvariantsAdjunction A N).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

variable {A N}

/-- The unit of the adjunction is the projection $`V \longrightarrow V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_unit_app (V : SmoothRep.{w} A G) :
    (quotientToCoinvariantsAdjunction A N).unit.app V = quotientToCoinvariantsMkQ A N V := by
  -- The comparison isomorphisms of the restricted adjunction are identities.
  have h : (Rep.quotientToCoinvariantsAdjunction A N).unit.app V.obj ≫
      (Rep.resFunctor (QuotientGroup.mk' N)).map
        (𝟙 ((Rep.quotientToCoinvariantsFunctor A N).obj V.obj)) ≫ 𝟙 _ =
      Rep.toCoinvariantsMkQ V.obj N := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (Category.comp_id _).trans (Rep.quotientToCoinvariantsAdjunction_unit_app N V.obj)
  exact ObjectProperty.hom_ext _ <|
    (Adjunction.map_restrictFullyFaithful_unit_app (L := quotientToCoinvariantsFunctor A N)
      (R := resFunctor A (Subgroup.quotientMkContinuousMonoidHom N))
      (Rep.quotientToCoinvariantsAdjunction A N) (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _) V).trans h

/-- The adjunction sends a morphism out of $`V_N` to its composite with the projection
$`V \longrightarrow V_N`. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} (f : (quotientToCoinvariantsFunctor A N).obj V ⟶ W) :
    (quotientToCoinvariantsAdjunction A N).homEquiv V W f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map f := by
  rw [Adjunction.homEquiv_unit, quotientToCoinvariantsAdjunction_unit_app]

variable (A N) in
/-- The projection $`V \longrightarrow V_N` is natural in {lean}`V`. -/
@[reassoc]
theorem quotientToCoinvariantsMkQ_naturality {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    f ≫ quotientToCoinvariantsMkQ A N W =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map
          ((quotientToCoinvariantsFunctor A N).map f) := by
  simpa only [quotientToCoinvariantsAdjunction_unit_app] using
    ((quotientToCoinvariantsAdjunction A N).unit_naturality f).symm

/-- Two morphisms out of the coinvariants $`V_N` are equal if they agree after the projection
$`V \longrightarrow V_N`. -/
@[ext]
theorem quotientToCoinvariantsFunctor_hom_ext {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)} {f g : (quotientToCoinvariantsFunctor A N).obj V ⟶ W}
    (h : quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map f =
      quotientToCoinvariantsMkQ A N V ≫
        (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).map g) : f = g :=
  ((quotientToCoinvariantsAdjunction A N).homEquiv V W).injective <| by
    rw [quotientToCoinvariantsAdjunction_homEquiv_apply,
      quotientToCoinvariantsAdjunction_homEquiv_apply, h]

/-- The inverse of the adjunction is the morphism given by the universal property. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_homEquiv_symm_apply {V : SmoothRep.{w} A G}
    {W : SmoothRep.{w} A (G ⧸ N)}
    (f : V ⟶ (resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W) :
    ((quotientToCoinvariantsAdjunction A N).homEquiv V W).symm f =
      quotientToCoinvariantsDesc f := by
  rw [Equiv.symm_apply_eq, quotientToCoinvariantsAdjunction_homEquiv_apply,
    quotientToCoinvariantsMkQ_desc]

/-- The counit of the adjunction is the morphism induced by the identity. -/
@[simp]
theorem quotientToCoinvariantsAdjunction_counit_app (W : SmoothRep.{w} A (G ⧸ N)) :
    (quotientToCoinvariantsAdjunction A N).counit.app W =
      quotientToCoinvariantsDesc
        (𝟙 ((resFunctor.{w} A (Subgroup.quotientMkContinuousMonoidHom N)).obj W)) := by
  rw [← Adjunction.homEquiv_symm_id, quotientToCoinvariantsAdjunction_homEquiv_symm_apply]

instance : (quotientToCoinvariantsFunctor.{w} A N).IsLeftAdjoint :=
  (quotientToCoinvariantsAdjunction A N).isLeftAdjoint

end SmoothRep

end TauCeti
