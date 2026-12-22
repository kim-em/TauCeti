/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.RingTheory.GrothendieckRing

import TauCeti.Algebra.Ring.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective $`K_0` of a product of rings

Projective $`K_0` turns finite products of rings into products of groups:

```
K₀(R × S) ≃ K₀(R) × K₀(S).
```

The isomorphism is computed on the idempotent model of $`K_0` ({name}`TauCeti.IdempotentMonoid`). A
matrix over $`R \times S` is a pair of matrices of the same size over $`R` and over $`S`
({name}`Matrix.prodEquiv`), it is idempotent exactly when both components are, and two idempotents
over $`R \times S` are equivalent exactly when their components are
({name}`Matrix.idempotentEquivalent_prod_iff`). So the idempotent monoid of $`R \times S` is the
product of those of $`R` and $`S` ({name}`TauCeti.IdempotentMonoid.prodEquiv`), and passing to group
completions gives the isomorphism of $`K_0`. It sends the class $`[eR^n]` of an idempotent $`e` over
$`R \times S` to the classes of its two components {name}`Matrix.map` of $`e` along {name}`Prod.fst`
and {name}`Matrix.map` of $`e` along {name}`Prod.snd`. When $`R` and $`S` live in the same universe,
its two components are the maps of $`K_0` induced by the two projections
({name}`TauCeti.KZero.map`), that is, extension of scalars along $`R \times S \to R` and
$`R \times S \to S`. In particular the free module of rank one goes to the pair of free modules of
rank one.

The zero-ring value $`K_0(0) = 0`, the empty case of the product formula, is the instance
{name (scope := "TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Rank")}`TauCeti.FiniteProjectiveModules.subsingleton_splitK0`
applied to $`R^{mop}`.

## Main definitions

* {forward}`TauCeti.KZero.prodEquiv` applied to $`R` and $`S`: the isomorphism
  $`K_0(R \times S) \simeq_{+} K_0(R) \times K_0(S)`.

## Main results

* {forward}`TauCeti.KZero.prodEquiv_toKZero`,
  {forward}`TauCeti.KZero.prodEquiv_symm_toKZero_toKZero`: on the classes $`[eR^n]` of idempotents,
  the isomorphism takes components, and its inverse pairs them.
  {forward}`TauCeti.KZero.prodEquiv_of_ofIdempotent` and
  {forward}`TauCeti.KZero.prodEquiv_symm_of_ofIdempotent_of_ofIdempotent` state the same on the
  classes {name (full := TauCeti.SplitK0.of)}`SplitK0.of` of
  {name (full := TauCeti.FiniteProjectiveModules.ofIdempotent)}`ofIdempotent` applied to $`e` and
  $`he`, the simp normal form of
  $`\operatorname{toKZero}(\_, \operatorname{mk}(e, he))`.
* {forward}`TauCeti.KZero.toAddMonoidHom_prodEquiv`, {forward}`TauCeti.KZero.prodEquiv_apply_fst`,
  {forward}`TauCeti.KZero.prodEquiv_apply_snd`: the components of the isomorphism are the maps
  induced by the two projections.
* {forward}`TauCeti.KZero.prodEquiv_of_finiteProjectiveModulesRegular`:
  $`[R \times S] \mapsto ([R], [S])`.

## References

* C. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2: $`K_0` of a finite
  product of rings is the product of the $`K_0` groups.
* J. Rosenberg, _Algebraic K-Theory and Its Applications_, §1.2, for the idempotent description.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Algebra

universe u v

namespace KZero

/-! ### Projective $`K_0` of a product -/

section Prod

variable (R : Type u) (S : Type v) [Ring R] [Ring S]

/-- *$`K_0` of a product of rings.* $`K_0(R \times S) \simeq_{+} K_0(R) \times K_0(S)`, sending the
class $`[eR^n]` of an idempotent matrix $`e` over $`R \times S` to the classes of its two components
({forward}`TauCeti.KZero.prodEquiv_toKZero`), and the free module of rank one to the pair of free
modules of rank one ({forward}`TauCeti.KZero.prodEquiv_of_finiteProjectiveModulesRegular`). -/
def prodEquiv : KZero (R × S) ≃+ KZero R × KZero S :=
  (IdempotentMonoid.kZeroEquiv (R × S)).symm.trans <|
    (GrothendieckAddGroup.congr (IdempotentMonoid.prodEquiv R S)).trans <|
      GrothendieckAddGroup.prodEquiv.trans
        ((IdempotentMonoid.kZeroEquiv R).prodCongr (IdempotentMonoid.kZeroEquiv S))

variable {R S}

/-- {name}`TauCeti.KZero.prodEquiv` sends the class of an element {lean}`x` of the idempotent monoid
of $`R \times S` to the classes of its images under the two projections. -/
@[simp]
theorem prodEquiv_toKZero (x : IdempotentMonoid (R × S)) :
    prodEquiv R S (IdempotentMonoid.toKZero (R × S) x) =
      (IdempotentMonoid.toKZero R (IdempotentMonoid.map (NonUnitalRingHom.fst R S) x),
        IdempotentMonoid.toKZero S (IdempotentMonoid.map (NonUnitalRingHom.snd R S) x)) := by
  rw [← IdempotentMonoid.kZeroEquiv_of, prodEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply, AddEquiv.trans_apply, GrothendieckAddGroup.congr_of,
    IdempotentMonoid.prodEquiv_apply, AddEquiv.trans_apply, GrothendieckAddGroup.prodEquiv_of]
  -- `AddEquiv.prodCongr` acts componentwise; Mathlib states no apply lemma for it.
  exact Prod.ext (IdempotentMonoid.kZeroEquiv_of _ _) (IdempotentMonoid.kZeroEquiv_of _ _)

/-- The inverse of {name}`TauCeti.KZero.prodEquiv` sends the pair of classes of {lean}`x` in the
idempotent monoid of {lean}`R` and {lean}`y` in that of {lean}`S` to the class of the element of the
idempotent monoid of $`R \times S` with components {lean}`x` and {lean}`y`. -/
@[simp]
theorem prodEquiv_symm_toKZero_toKZero (x : IdempotentMonoid R) (y : IdempotentMonoid S) :
    (prodEquiv R S).symm (IdempotentMonoid.toKZero R x, IdempotentMonoid.toKZero S y) =
      IdempotentMonoid.toKZero (R × S) ((IdempotentMonoid.prodEquiv R S).symm (x, y)) := by
  have h := (IdempotentMonoid.prodEquiv R S).apply_symm_apply (x, y)
  rw [IdempotentMonoid.prodEquiv_apply, Prod.mk.injEq] at h
  rw [AddEquiv.symm_apply_eq, prodEquiv_toKZero, h.1, h.2]

/-- {name}`TauCeti.KZero.prodEquiv` sends the class of the column range of an idempotent matrix
{lean}`e` over $`R \times S` to the classes of the column ranges of its components. This is
{name}`TauCeti.KZero.prodEquiv_toKZero` in the simp normal form
{name}`TauCeti.IdempotentMonoid.toKZero_mk` produces. -/
@[simp]
theorem prodEquiv_of_ofIdempotent {ι : Type*} [Fintype ι] {e : Matrix ι ι (R × S)}
    (he : IsIdempotentElem e) :
    prodEquiv R S (SplitK0.of.{max u v} (FiniteProjectiveModules.ofIdempotent e he)) =
      (SplitK0.of.{u} (FiniteProjectiveModules.ofIdempotent (e.map Prod.fst)
          (he.matrix_map (NonUnitalRingHom.fst R S))),
        SplitK0.of.{v} (FiniteProjectiveModules.ofIdempotent (e.map Prod.snd)
          (he.matrix_map (NonUnitalRingHom.snd R S)))) := by
  simpa only [IdempotentMonoid.toKZero_mk, IdempotentMonoid.map_mk, NonUnitalRingHom.coe_fst,
    NonUnitalRingHom.coe_snd] using prodEquiv_toKZero (IdempotentMonoid.mk e he)

/-- The inverse of {name}`TauCeti.KZero.prodEquiv` sends the pair of classes of the column ranges of
idempotent matrices {lean}`e₁` over {lean}`R` and {lean}`e₂` over {lean}`S` to the class of the
column range of the idempotent matrix over $`R \times S` with components {lean}`e₁` and {lean}`e₂`.
This is {name}`TauCeti.KZero.prodEquiv_symm_toKZero_toKZero` in the simp normal form
{name}`TauCeti.IdempotentMonoid.toKZero_mk` produces. -/
@[simp]
theorem prodEquiv_symm_of_ofIdempotent_of_ofIdempotent {ι : Type*} [Fintype ι]
    {e₁ : Matrix ι ι R} {e₂ : Matrix ι ι S} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) :
    (prodEquiv R S).symm (SplitK0.of.{u} (FiniteProjectiveModules.ofIdempotent e₁ he₁),
        SplitK0.of.{v} (FiniteProjectiveModules.ofIdempotent e₂ he₂)) =
      SplitK0.of.{max u v} (FiniteProjectiveModules.ofIdempotent
        ((Matrix.prodEquiv ι ι R S).symm (e₁, e₂)) (he₁.matrix_prodEquiv_symm he₂)) := by
  simpa only [IdempotentMonoid.toKZero_mk, IdempotentMonoid.prodEquiv_symm_mk_mk] using
    prodEquiv_symm_toKZero_toKZero (IdempotentMonoid.mk e₁ he₁) (IdempotentMonoid.mk e₂ he₂)

/-- {name}`TauCeti.KZero.prodEquiv` sends the class of the free right $`R \times S`-module of rank
one to the classes of the free modules of rank one over {lean}`R` and over {lean}`S`. -/
theorem prodEquiv_of_finiteProjectiveModulesRegular :
    prodEquiv R S (SplitK0.of.{max u v} (finiteProjectiveModulesRegular (R × S)ᵐᵒᵖ)) =
      (SplitK0.of.{u} (finiteProjectiveModulesRegular Rᵐᵒᵖ),
        SplitK0.of.{v} (finiteProjectiveModulesRegular Sᵐᵒᵖ)) := by
  rw [← IdempotentMonoid.toKZero_mk_one, ← IdempotentMonoid.toKZero_mk_one,
    ← IdempotentMonoid.toKZero_mk_one, prodEquiv_toKZero, IdempotentMonoid.map_mk,
    IdempotentMonoid.map_mk]
  congr <;> exact Matrix.map_one _ rfl rfl

end Prod

section Components

variable (R S : Type u) [Ring R] [Ring S]

/-- As an additive map, {name}`TauCeti.KZero.prodEquiv` is the pair of the maps of $`K_0` induced by
the two projections $`R \times S \to R` and $`R \times S \to S`, extension of scalars along them. -/
theorem toAddMonoidHom_prodEquiv :
    (prodEquiv R S).toAddMonoidHom =
      (map (RingHom.fst R S)).prod (map (RingHom.snd R S)) := by
  -- On the idempotent model both sides take the two components of an idempotent over `R × S`.
  refine (AddMonoidHom.cancel_right (f := (IdempotentMonoid.kZeroEquiv (R × S)).toAddMonoidHom)
    (IdempotentMonoid.kZeroEquiv (R × S)).surjective).1 <|
      GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using IdempotentMonoid.ind with | mk n e he =>
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.prod_apply,
    map_kZeroEquiv_of_mk]
  simp only [IdempotentMonoid.kZeroEquiv_of, prodEquiv_toKZero, IdempotentMonoid.map_mk,
    NonUnitalRingHom.coe_fst, NonUnitalRingHom.coe_snd, RingHom.coe_fst, RingHom.coe_snd]

/-- The first component of {name}`TauCeti.KZero.prodEquiv` is the map of $`K_0` induced by the first
projection $`R \times S \to R`, extension of scalars along it. -/
theorem prodEquiv_apply_fst (x : KZero (R × S)) :
    (prodEquiv R S x).1 = map (RingHom.fst R S) x :=
  congrArg Prod.fst (DFunLike.congr_fun (toAddMonoidHom_prodEquiv R S) x)

/-- The second component of {name}`TauCeti.KZero.prodEquiv` is the map of $`K_0` induced by the
second projection $`R \times S \to S`, extension of scalars along it. -/
theorem prodEquiv_apply_snd (x : KZero (R × S)) :
    (prodEquiv R S x).2 = map (RingHom.snd R S) x :=
  congrArg Prod.snd (DFunLike.congr_fun (toAddMonoidHom_prodEquiv R S) x)

end Components

end KZero

end TauCeti
