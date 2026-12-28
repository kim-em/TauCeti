/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction

set_option doc.verso true

/-!
# Hodge cohomology of functors on algebras

Let $`k` be a commutative ring and $`N` a functor from commutative $`k`-algebras to abelian groups.
Its _Hodge cohomology_ in degree $`q` is
```
  H^q_Hdg(N) = Ext^q((A, A^ι) ↦ N(A ⊕ A^ι), (A, A^ι) ↦ ⋀_A A^ι),
```
the {name}`CategoryTheory.Abelian.Ext` group, in the abelian category of functors from Hodge pairs
over $`k` ({name}`TauCeti.CommAlgCat.HodgePair`) to abelian groups, from $`N` evaluated on the
square-zero extensions $`A \oplus A^\iota` to the exterior algebras $`\bigwedge_A A^\iota`. It is a
$`k`-module through the action of $`k` on the exterior algebras. For a set-valued functor $`X` on
$`k`-algebras one writes $`H^q_{\mathrm{Hdg}}(X)` for the Hodge cohomology of the composite of
$`X` with the free abelian group functor
{name (scope := "Mathlib.Algebra.Category.Grp.Adjunctions")}`AddCommGrpCat.free`;
this file works with $`N` directly.

These groups stand in for the coherent cohomology groups $`H^q(X, \Omega^p)` of a smooth variety,
the scaling $`s_t` playing the part of the grading by $`p`; no comparison with coherent cohomology
is made here.

## Main definitions

* {forward}`CategoryTheory.Functor.HodgeCohomology` of $`N` in degree $`q`: the Hodge cohomology
  $`H^q_{\mathrm{Hdg}}(N)`, a $`k`-module.
* {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback` along $`\alpha` in degree $`q`: the
  $`k`-linear pull-back $`H^q_{\mathrm{Hdg}}(N) \to H^q_{\mathrm{Hdg}}(N')` along a natural
  transformation $`\alpha : N' \longrightarrow N`.
* {forward}`CategoryTheory.Functor.hodgeCohomologyScale` of $`N` by $`t` in degree $`q`: the
  scaling $`s_t` of $`H^q_{\mathrm{Hdg}}(N)`, induced by the scaling
  $`(a, m) \mapsto (a, t \cdot m)` of Hodge pairs ({name}`TauCeti.CommAlgCat.HodgePair.scaleEnd`)
  on the square-zero extensions.

## Main results

* {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback_id`,
  {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback_comp`: pull-back is the identity along
  $`\mathbb{1}_N` and reverses composition;
  {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback_add` and
  {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback_zero` make it additive in the natural
  transformation.
* {forward}`CategoryTheory.Functor.hodgeCohomologyScale_one`,
  {forward}`CategoryTheory.Functor.hodgeCohomologyScale_mul`: scaling by $`1` is the identity, and
  scaling by $`c \cdot d` is scaling by $`c`, then by $`d`.
* {forward}`CategoryTheory.NatTrans.hodgeCohomologyPullback_comp_hodgeCohomologyScale`: pull-backs
  commute with the scalings.

## References

* ShortProof: [grh-lean](https://github.com/lsernau/grh-lean) at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grh-commit], file
  [src/Lib/Cohomology/Hodge/Site.lean][grh-site] (declarations [New.Variety.hodgeCoeff][grh-153],
  [New.Variety.HodgeH][grh-241], [New.Variety.HodgeH.map][grh-245],
  [New.Variety.HodgeH.scale][grh-264]); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  $`k`-module structure is taken from {name}`TauCeti.Abelian.ExtWithAction`.

## Provenance

Adapted from Hodge/Basic.lean of
[Tau Ceti pull request #47241](https://github.com/TauCetiProject/TauCeti/pull/47241) by
Dharmavati213, with its Hodge pairs replaced by {name}`TauCeti.CommAlgCat.HodgePair` and its
exterior coefficient functor by {name}`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp`; the
supporting lemmas
{name}`TauCeti.Abelian.ExtWithAction.precompLinearMap_mk₀_id`,
{name}`TauCeti.Abelian.ExtWithAction.precompLinearMap_mk₀_comp` and
{name}`TauCeti.CommAlgCat.HodgePair.scaleEnd_one`, {name}`TauCeti.CommAlgCat.HodgePair.scaleEnd_mul`
come from the same pull request.

[grh-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
[grh-site]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean
[grh-153]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean#L153
[grh-241]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean#L241
[grh-245]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean#L245
[grh-264]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Hodge/Site.lean#L264
-/

public section

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t u

namespace CategoryTheory

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

namespace Functor

/-- The _Hodge cohomology_ $`H^q_{\mathrm{Hdg}}(N)` of a functor {lean}`N` from commutative
{lean}`k`-algebras to abelian groups: the {name}`Ext` group
$`\operatorname{Ext}^q((A, A^\iota) \mapsto N(A \oplus A^\iota), (A, A^\iota) \mapsto {\textstyle\bigwedge_A} A^\iota)`
in the category of functors from Hodge pairs over {lean}`k` to abelian groups, with the
{lean}`k`-module structure induced by the action of {lean}`k` on the exterior algebras. -/
abbrev HodgeCohomology (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) : Type t :=
  ExtWithAction (HodgePair.exteriorAction (k := k)) (HodgePair.sqZeroExt ⋙ N) q

/-- The _scaling_ $`s_c`, a $`k`-linear map from $`H^q_{\mathrm{Hdg}}(N)` to
$`H^q_{\mathrm{Hdg}}(N)`, by $`c : k`, induced by the natural endomorphism
$`(a, m) \mapsto (a, c \cdot m)` of the square-zero extensions, that is, by the scaling
{lean}`TauCeti.CommAlgCat.HodgePair.scaleEnd c` of Hodge pairs. -/
noncomputable def hodgeCohomologyScale (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (c : k)
    (q : ℕ) : N.HodgeCohomology.{t} q →ₗ[k] N.HodgeCohomology.{t} q :=
  ExtWithAction.precompLinearMap _
    (Ext.mk₀ (whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N))) (zero_add q)

variable (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) {q : ℕ}

/-- The scaling is precomposition with the scaling of the square-zero extensions. -/
@[simp]
lemma toExt_hodgeCohomologyScale (c : k) (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.hodgeCohomologyScale c q x) =
      (Ext.mk₀ (whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N))).comp
        (ExtWithAction.toExt _ x) (zero_add q) :=
  ExtWithAction.toExt_precompLinearMap _ _ _ x

/-- Scaling by $`1` is the identity. -/
@[simp]
lemma hodgeCohomologyScale_one (q : ℕ) : N.hodgeCohomologyScale.{t} 1 q = LinearMap.id := by
  simp [hodgeCohomologyScale]

/-- Scaling by $`c \cdot d` is scaling by {lean}`c`, then by {lean}`d`. -/
lemma hodgeCohomologyScale_mul (c d : k) (q : ℕ) :
    N.hodgeCohomologyScale.{t} (c * d) q =
      (N.hodgeCohomologyScale d q).comp (N.hodgeCohomologyScale c q) := by
  simp [hodgeCohomologyScale, HodgePair.scaleEnd_mul, ExtWithAction.precompLinearMap_mk₀_comp]

end Functor

namespace NatTrans

variable {N N' N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {q : ℕ}

/-- The _pull-back_ (a $`k`-linear map from $`H^q_{\mathrm{Hdg}}(N)` to $`H^q_{\mathrm{Hdg}}(N')`)
along a natural transformation $`\alpha : N' \longrightarrow N`: precomposition with {lean}`α`
evaluated on the square-zero extensions. -/
noncomputable def hodgeCohomologyPullback (α : N' ⟶ N) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₗ[k] N'.HodgeCohomology.{t} q :=
  ExtWithAction.precompLinearMap _ (Ext.mk₀ (Functor.whiskerLeft HodgePair.sqZeroExt α))
    (zero_add q)

/-- The pull-back is precomposition with {lean}`α` on the square-zero extensions. -/
@[simp]
lemma toExt_hodgeCohomologyPullback (α : N' ⟶ N) (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (hodgeCohomologyPullback α q x) =
      (Ext.mk₀ (Functor.whiskerLeft HodgePair.sqZeroExt α)).comp (ExtWithAction.toExt _ x)
        (zero_add q) :=
  ExtWithAction.toExt_precompLinearMap _ _ _ x

/-- The pull-back along the identity is the identity. -/
@[simp]
lemma hodgeCohomologyPullback_id (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    hodgeCohomologyPullback.{t} (𝟙 N) q = LinearMap.id := by
  simp [hodgeCohomologyPullback]

/-- Pull-back reverses composition. -/
lemma hodgeCohomologyPullback_comp (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) :
    hodgeCohomologyPullback.{t} (α ≫ β) q =
      (hodgeCohomologyPullback α q).comp (hodgeCohomologyPullback β q) := by
  simp [hodgeCohomologyPullback, ExtWithAction.precompLinearMap_mk₀_comp]

/-- Pull-back is additive in the natural transformation. -/
@[simp]
lemma hodgeCohomologyPullback_add (α β : N' ⟶ N) (q : ℕ) :
    hodgeCohomologyPullback.{t} (α + β) q =
      hodgeCohomologyPullback α q + hodgeCohomologyPullback β q := by
  have h : Functor.whiskerLeft HodgePair.sqZeroExt (α + β) =
      Functor.whiskerLeft HodgePair.sqZeroExt α + Functor.whiskerLeft HodgePair.sqZeroExt β := by
    ext
    simp
  ext x
  apply (ExtWithAction.toExt _).injective
  simp [h, Ext.mk₀_add, Ext.add_comp]

/-- Pull-back along the zero natural transformation is zero. -/
@[simp]
lemma hodgeCohomologyPullback_zero (q : ℕ) :
    hodgeCohomologyPullback.{t} (0 : N' ⟶ N) q = 0 := by
  have h : Functor.whiskerLeft HodgePair.sqZeroExt (0 : N' ⟶ N) = 0 := by
    ext
    simp
  ext x
  apply (ExtWithAction.toExt _).injective
  simp [h, Ext.mk₀_zero, Ext.zero_comp]

/-- Pull-backs commute with the scalings. -/
lemma hodgeCohomologyPullback_comp_hodgeCohomologyScale (α : N' ⟶ N) (c : k) (q : ℕ) :
    (hodgeCohomologyPullback.{t} α q).comp (N.hodgeCohomologyScale c q) =
      (N'.hodgeCohomologyScale c q).comp (hodgeCohomologyPullback α q) := by
  rw [hodgeCohomologyPullback, Functor.hodgeCohomologyScale, Functor.hodgeCohomologyScale,
    ← ExtWithAction.precompLinearMap_mk₀_comp, ← ExtWithAction.precompLinearMap_mk₀_comp]
  exact congrArg (fun f ↦ ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add q))
    (Functor.whiskerLeft_comp_whiskerRight (HodgePair.scaleEnd c)
      (Functor.whiskerLeft HodgePair.sqZeroExt α))

end NatTrans

end CategoryTheory
