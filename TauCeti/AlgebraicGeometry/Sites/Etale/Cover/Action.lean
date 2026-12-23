/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of a cover act on étale cohomology

Let $`p : Y \longrightarrow X` be a morphism of schemes and $`F` an abelian sheaf on the small étale
site of $`X`. An endomorphism $`a : Y \longrightarrow Y` over $`X`, that is with $`a \gg p = p`,
acts on the étale cohomology $`H^n(Y, p^{-1} F)`: pull back along $`a`, then identify
$`a^{-1} p^{-1} F` with $`(a \gg p)^{-1} F = p^{-1} F` (de Jong–van der Put, §3.6). This is
{forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction`, the map $`a^\natural`, an instance of
the general construction {name}`CategoryTheory.Sheaf.H.coverAction`.

The coefficient identification is {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackOverIso`,
the isomorphism $`p^{-1} \ggg a^{-1} \cong p^{-1}` adjoint to base change along the factorization
$`p = a \gg p`. Its cocycle identity comes from the associativity of base change on small étale
sites ({name}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_associativity`), so the action
reverses composition: $`(a \gg b)^\natural = a^\natural \circ b^\natural`, that is
$`(b \circ a)^\natural = a^\natural \circ b^\natural`. Hence the automorphisms of $`Y` over $`X` act
through the opposite group ({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverActionHom`).
Composed with an anti-homomorphism into these automorphisms, such as
$`\sigma \mapsto \operatorname{Spec} \sigma` for a Galois group, this is a left action.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackOverIso` applied to $`p`, $`a` and $`ha`:
  the isomorphism $`p^{-1} \ggg a^{-1} \cong p^{-1}` of inverse images on small étale sheaves, for
  $`ha : a \gg p = p`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction` applied to $`p`, $`a`, $`ha`, $`F`
  and $`n`: the map $`a^\natural`, an additive endomorphism of $`H^n(Y, p^{-1} F)`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackOverIso_eq_sheafPullbackComp'`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_eq_coverAction`: the two definitions
  in terms of {name}`CategoryTheory.Functor.sheafPullbackComp'` and
  {name}`CategoryTheory.Sheaf.H.coverAction`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_comp`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_id`:
  $`(a \gg b)^\natural = a^\natural \circ b^\natural` and
  $`(\mathbb{1}_Y)^\natural = \operatorname{id}`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_naturality`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction_δ`: naturality in $`F` and
  compatibility with the connecting homomorphisms of short exact sequences of sheaves on $`X`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverActionHom` applied to $`p`, $`F` and $`n`:
  the automorphisms of $`Y` over $`X` act on $`H^n(Y, p^{-1} F)` through the opposite group.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

noncomputable section

/-- For an endomorphism {lean}`a` of {lean}`Y` with $`a \gg p = p`, the isomorphism
$`p^{-1} \ggg a^{-1} \cong p^{-1}` between inverse images of small étale sheaves. It is adjoint to
base change along the factorization $`p = a \gg p`
({name}`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp`). -/
def smallEtalePullbackOverIso (a : Y ⟶ Y) (ha : a ≫ p = p) (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(a.smallEtalePushforward A).IsRightAdjoint] :
    p.smallEtalePullback A ⋙ a.smallEtalePullback A ≅ p.smallEtalePullback A :=
  Functor.sheafPullbackComp' (smallEtaleBaseChangeComp a p p ha.symm).symm A _ _ _

/-- {name}`smallEtalePullbackOverIso` is the composition isomorphism of inverse images adjoint to
the inverse of {lean}`smallEtaleBaseChangeComp a p p ha.symm`. -/
lemma smallEtalePullbackOverIso_eq_sheafPullbackComp' (a : Y ⟶ Y) (ha : a ≫ p = p)
    (A : Type*) [Category* A] [(p.smallEtalePushforward A).IsRightAdjoint]
    [(a.smallEtalePushforward A).IsRightAdjoint] :
    p.smallEtalePullbackOverIso a ha A =
      Functor.sheafPullbackComp' (smallEtaleBaseChangeComp a p p ha.symm).symm A _ _ _ :=
  (rfl)

variable [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]

/-- *Automorphisms of a cover act on étale cohomology.* For a morphism of schemes
$`p : Y \longrightarrow X`, an abelian sheaf {lean}`F` on the small étale site of {lean}`X` and an
endomorphism {lean}`a` of {lean}`Y` over {lean}`X`, the map $`a^\natural`, an additive endomorphism
of $`H^n(Y, p^{-1} F)`: the cohomology pullback along {lean}`a`, followed by the identification
$`a^{-1} p^{-1} F \cong p^{-1} F` of {name}`smallEtalePullbackOverIso` (de Jong–van der Put, §3.6).
The constant sheaf $`\mathbb{Z}` on {lean}`Y` is identified with $`p^{-1} \mathbb{Z}` through
{name}`smallEtalePullbackConstantSheafIso`. -/
def smallEtaleCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n →+
      Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n :=
  Sheaf.H.coverAction (p.smallEtalePullback AddCommGrpCat.{u})
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (a.smallEtalePullback AddCommGrpCat.{u}) (p.smallEtalePullbackOverIso a ha _) F n

/-- $`a^\natural` is the general action {name}`CategoryTheory.Sheaf.H.coverAction` of the pair
$`(a^{-1}, \operatorname{smallEtalePullbackOverIso}(p, a, ha))`. -/
lemma smallEtaleCoverAction_eq_coverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    p.smallEtaleCoverAction a ha F n =
      Sheaf.H.coverAction (p.smallEtalePullback AddCommGrpCat.{u})
        (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
        (a.smallEtalePullback AddCommGrpCat.{u}) (p.smallEtalePullbackOverIso a ha _) F n :=
  (rfl)

variable (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})

/-- *The action reverses composition*: $`(a \gg b)^\natural = a^\natural \circ b^\natural`. Pulling
back along $`a \gg b` first pulls back along {lean}`b`, then along {lean}`a`. -/
theorem smallEtaleCoverAction_comp (a b : Y ⟶ Y) (ha : a ≫ p = p) (hb : b ≫ p = p) (n : ℕ) :
    p.smallEtaleCoverAction (a ≫ b) (by rw [Category.assoc, hb, ha]) F n =
      (p.smallEtaleCoverAction a ha F n).comp (p.smallEtaleCoverAction b hb F n) := by
  ext x
  have hc := Functor.sheafPullbackComp'_assoc (smallEtaleBaseChangeComp b p p hb.symm).symm
    (smallEtaleBaseChangeComp a b).symm (smallEtaleBaseChangeComp a p p ha.symm).symm
    (smallEtaleBaseChangeComp (a ≫ b) p p (by rw [Category.assoc, hb, ha])).symm
    AddCommGrpCat.{u} (smallEtaleTopology X) (smallEtaleTopology Y) (smallEtaleTopology Y)
    (smallEtaleTopology Y) (smallEtaleBaseChangeComp_associativity a b p (a ≫ b) p p rfl hb.symm
      (by rw [Category.assoc, hb, ha]) ha.symm)
  rw [AddMonoidHom.comp_apply, smallEtaleCoverAction_eq_coverAction,
    smallEtaleCoverAction_eq_coverAction, smallEtaleCoverAction_eq_coverAction,
    smallEtalePullbackOverIso_eq_sheafPullbackComp',
    smallEtalePullbackOverIso_eq_sheafPullbackComp',
    smallEtalePullbackOverIso_eq_sheafPullbackComp', ← Sheaf.H.coverAction_comp_apply, ← hc,
    Sheaf.H.coverAction_congr]

/-- The identity of {lean}`Y` acts by the identity. -/
@[simp]
theorem smallEtaleCoverAction_id (n : ℕ) :
    p.smallEtaleCoverAction (𝟙 Y) (Category.id_comp p) F n = AddMonoidHom.id _ := by
  have hc := Functor.sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId'
    (smallEtaleBaseChangeComp (𝟙 Y) p p (Category.id_comp p).symm).symm
    (smallEtaleBaseChangeId Y) AddCommGrpCat.{u} (smallEtaleTopology X) (smallEtaleTopology Y)
    (smallEtaleBaseChangeComp_id_comp p (Category.id_comp p).symm)
  rw [smallEtaleCoverAction_eq_coverAction, smallEtalePullbackOverIso_eq_sheafPullbackComp', hc,
    Sheaf.H.coverAction_congr, Sheaf.H.coverAction_id]

/-- $`(a \gg b)^\natural(x) = a^\natural(b^\natural(x))`. -/
theorem smallEtaleCoverAction_comp_apply (a b : Y ⟶ Y) (ha : a ≫ p = p) (hb : b ≫ p = p)
    {n : ℕ} (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    p.smallEtaleCoverAction (a ≫ b) (by rw [Category.assoc, hb, ha]) F n x =
      p.smallEtaleCoverAction a ha F n (p.smallEtaleCoverAction b hb F n x) := by
  rw [smallEtaleCoverAction_comp p F a b ha hb, AddMonoidHom.comp_apply]

/-- The action is natural in the coefficient sheaf on {lean}`X`. -/
theorem smallEtaleCoverAction_naturality (a : Y ⟶ Y) (ha : a ≫ p = p)
    {F₁ F₂ : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    p.smallEtaleCoverAction a ha F₂ n
        (Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n
        (p.smallEtaleCoverAction a ha F₁ n x) :=
  Sheaf.H.coverAction_naturality _ _ _ _ f x

/-- The action commutes with the connecting homomorphisms of a short exact sequence of abelian
sheaves on {lean}`X`, pulled back to {lean}`Y`. -/
theorem smallEtaleCoverAction_δ (a : Y ⟶ Y) (ha : a ≫ p = p)
    {S : ShortComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj S.X₃) n₀) :
    p.smallEtaleCoverAction a ha S.X₁ n₁
        (Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ h x) =
      Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ h
        (p.smallEtaleCoverAction a ha S.X₃ n₀ x) :=
  Sheaf.H.coverAction_δ _ _ _ _ _ n₀ n₁ h x

/-- *The automorphisms of {lean}`Y` over {lean}`X` act on $`H^n(Y, p^{-1} F)`*, through the opposite
group, since $`(a \gg b)^\natural = a^\natural \circ b^\natural`. The automorphism $`g` acts by
$`h^\natural`, for $`h : Y \longrightarrow Y` the morphism underlying $`g`. -/
def smallEtaleCoverActionHom (n : ℕ) :
    (Aut (Over.mk p))ᵐᵒᵖ →*
      AddMonoid.End (Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) where
  toFun g := p.smallEtaleCoverAction g.unop.asIso.hom.left (Over.w g.unop.asIso.hom) F n
  map_one' := by
    simp only [MulOpposite.unop_one, Aut.one_asIso, Iso.refl_hom, Over.id_left]
    exact smallEtaleCoverAction_id p F n
  map_mul' g h := by
    simp only [MulOpposite.unop_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left]
    exact smallEtaleCoverAction_comp p F _ _ _ _ n

/-- An automorphism {lean}`g` of {lean}`Y` over {lean}`X` acts by $`h^\natural`, for
$`h : Y \longrightarrow Y` the morphism underlying $`g`. -/
@[simp]
theorem smallEtaleCoverActionHom_apply (n : ℕ) (g : (Aut (Over.mk p))ᵐᵒᵖ)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    p.smallEtaleCoverActionHom F n g x =
      p.smallEtaleCoverAction g.unop.asIso.hom.left (Over.w g.unop.asIso.hom) F n x :=
  (rfl)

end

end AlgebraicGeometry.Scheme.Hom
