/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Comap
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# Root data along a homomorphism with bijective differential

Let $`f : G \to G'` be a smooth homomorphism of Lie groups whose Lie map
$`df : \mathfrak{g} \to \mathfrak{g}'` is bijective, for instance the quotient map of a compact Lie
group by a finite central subgroup, such as $`\operatorname{SU}(2) \to \operatorname{SO}(3)`. Let
$`T' \le G'` be a closed subgroup, for instance a maximal torus, and $`T = f^{-1}(T')` its preimage.
For a central quotient of a compact connected group and a maximal torus $`T'`, the preimage is the
maximal torus of $`G` over $`T'`, since the center of a compact connected group lies in each of its
maximal tori. The Lie algebra of $`T` is $`df^{-1}(\mathfrak{t}')`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_comap`), so $`df` restricts to a linear isomorphism
$`e : \mathfrak{t} \simeq \mathfrak{t}'` ({name}`TauCeti.Lie.lieSubalgebraOfSubgroupComapEquiv`).
Let $`B` and $`B'` be forms on $`\mathfrak{g}` and $`\mathfrak{g}'` with
$`B'(\operatorname{df}(X), \operatorname{df}(Y)) = B(X, Y)`. This file shows that $`f` carries the
root data of $`T` attached to $`B` to the corresponding data of $`T'`:

* *root planes*: a root plane $`V` of $`\mathfrak{t}` with root $`\alpha` and rotation $`J` gives
  the root plane $`\operatorname{df}(V)` of $`\mathfrak{t}'` with root $`\alpha \circ e^{-1}` and
  rotation $`df \circ J \circ df^{-1}` ({forward}`TauCeti.IsRootPlane.map_lieMap`);
* *root characters*: the root character $`\chi'` of $`\operatorname{df}(V)` satisfies
  $`\chi'(f x) = \chi(x)` for the root character $`\chi` of $`V`
  ({forward}`TauCeti.IsRootPlane.rootCharacter_map_lieMap_apply`);
* *coroots*: $`c \in \mathfrak{t}` satisfies $`\alpha(c) = 2` and is $`B`-orthogonal to
  $`\ker \alpha` exactly when $`e c \in \mathfrak{t}'` has these properties for
  $`\alpha \circ e^{-1}` and $`B'` ({forward}`TauCeti.Lie.coroot_lieMap_iff`);
* *integral functionals*: $`\exp(e(X)) = f(\exp(X))`
  ({name}`TauCeti.Lie.lieExp_lieSubalgebraOfSubgroupComapEquiv`), so $`e` carries the period lattice
  $`(2\pi)^{-1} \ker(\exp)` of $`T` into that of $`T'`, and a functional $`\mathcal{l}` on
  $`\mathfrak{t}'` taking values in $`2\pi\mathbb{Z}` on the kernel of the exponential of $`T'`
  gives the functional $`\mathcal{l} \circ e` with the same property on $`T`
  ({forward}`TauCeti.Lie.exists_apply_eq_intCast_mul_lieSubalgebraOfSubgroupComapEquiv`);
* *rank-one homomorphisms*: if $`\varphi : \operatorname{SU}(2) \to G` is a rank-one homomorphism of
  the root $`\alpha` with root vectors $`u, w` ({name}`TauCeti.IsRankOneMorphism`), then the
  composite $`f \circ \varphi` is a rank-one homomorphism of the root $`\alpha \circ e^{-1}` with
  root vectors $`\operatorname{df}(u), \operatorname{df}(w)`
  ({forward}`TauCeti.IsRankOneMorphism.comp`). Its differential is $`df \circ d\varphi`
  ({name}`lieMap_comp`), so it sends $`\operatorname{diag}(i, -i)` to the image $`e \alpha\lor` of
  the coroot.

The converse of the integrality statement fails, and the composite rank-one homomorphism may acquire
a kernel. Take $`f : \operatorname{SU}(2) \to \operatorname{SO}(3)`, the diagonal torus $`T` of
$`\operatorname{SU}(2)` with Lie algebra $`\mathbb{R} H`, $`H = \operatorname{diag}(i, -i)`, and its
root $`\alpha` with $`\alpha(H) = 2`. Since $`\exp(t H) = 1` exactly for $`t \in 2\pi\mathbb{Z}`,
the functional $`\alpha / 2` takes values in $`2\pi\mathbb{Z}` on the kernel of the exponential of
$`T`. But $`\exp(\pi H) = -1`, so the exponential of $`e(\pi H)` is $`f(-1) = 1`, while
$`(\alpha / 2) \circ e^{-1}` takes the value $`\pi` there. The rank-one homomorphism
$`id : \operatorname{SU}(2) \to \operatorname{SU}(2)` is injective, while its composite with $`f`
has kernel $`\{\pm 1\}`; every rank-one homomorphism has kernel in $`\{\pm 1\}`
({name}`ContMDiffMonoidMorphism.ker_le_center_of_lieMap_ne_zero`).

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §§ 1–2 and § 7.
* B. Conrad and C. Landesman, _Compact Lie Groups_, Appendices Q and R (central isogenies, roots,
  coroots and their integrality).
-/

public section

noncomputable section

open Module (Dual)
open Real
open scoped ContDiff Manifold

/-! ### Root planes, root characters, coroots and integrality -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E'] [LieGroup I' ∞ G'] [T2Space G']
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {B' : LinearMap.BilinForm ℝ (LeftInvariantDerivation I' G')}
  {f : ContMDiffMonoidMorphism I I' ∞ G G'} {T' : Subgroup G'}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

/-- *Coroots along a homomorphism with bijective differential.* Let
$`B'(\operatorname{df}(X), \operatorname{df}(Y)) = B(X, Y)`, let {lean}`α` be a functional on the
Lie algebra $`\mathfrak{t}` of $`f^{-1}(T')`, and let $`e : \mathfrak{t} \simeq \mathfrak{t}'` be
the restriction of $`df`. Then $`e(c)` satisfies the coroot conditions for $`\alpha \circ e^{-1}`
and {lean}`B'`, value $`2` and orthogonality to the kernel, exactly when {lean}`c` satisfies them
for {lean}`α` and {lean}`B`. -/
theorem coroot_lieMap_iff (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y)
    (α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule)
    (c : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule) :
    ((α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap)
          (lieSubalgebraOfSubgroupComapEquiv f hf hT' c) = 2 ∧
        ∀ X : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule,
          (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap) X = 0 →
            B' (X : LeftInvariantDerivation I' G') (lieSubalgebraOfSubgroupComapEquiv f hf hT' c) =
              0) ↔
      α c = 2 ∧ ∀ X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule,
        α X = 0 → B (X : LeftInvariantDerivation I G) c = 0 :=
  coroot_map_iff _ (fun X Y ↦ by
    rw [coe_lieSubalgebraOfSubgroupComapEquiv_apply, coe_lieSubalgebraOfSubgroupComapEquiv_apply,
      hB]) α c

/-- *Integral functionals pull back along a homomorphism with bijective differential.* If a
functional {lean}`ℓ` on the Lie algebra of {lean}`T'` takes values in $`2\pi\mathbb{Z}` on the
kernel of the exponential, then so does $`\mathcal{l} \circ e` on the Lie algebra of $`f^{-1}(T')`,
where $`e` is the restriction of $`df`: the exponential of $`e(X)` is $`f(\exp X)`, which is $`1`
when $`\exp X = 1`.
-/
theorem exists_apply_eq_intCast_mul_lieSubalgebraOfSubgroupComapEquiv
    (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    {ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I') T').toSubmodule}
    (hℓ : ∀ Y : (lieSubalgebraOfSubgroup (I := I') T').toSubmodule,
      lieExp (I := I') (Y : LeftInvariantDerivation I' G') = 1 → ∃ n : ℤ, ℓ Y = n * (2 * π))
    (X : (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule)
    (hX : lieExp (I := I) (X : LeftInvariantDerivation I G) = 1) :
    ∃ n : ℤ, ℓ (lieSubalgebraOfSubgroupComapEquiv f hf hT' X) = n * (2 * π) :=
  hℓ _ (by rw [lieExp_lieSubalgebraOfSubgroupComapEquiv, hX, map_one])

end TauCeti.Lie

namespace TauCeti.IsRootPlane

open Lie

variable {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule}
  {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

/-- *Root planes along a homomorphism with bijective differential.* Let
$`B'(\operatorname{df}(X), \operatorname{df}(Y)) = B(X, Y)`. If {lean}`V` is a root plane of the Lie
algebra $`\mathfrak{t}` of $`f^{-1}(T')` with root {lean}`α` and rotation {lean}`J`, then
$`\operatorname{df}(V)` is a root plane of the Lie algebra $`\mathfrak{t}'` of {lean}`T'`, with root
$`\alpha \circ e^{-1}` for the restriction $`e : \mathfrak{t} \simeq \mathfrak{t}'` of $`df`, and
rotation $`df \circ J \circ df^{-1}`. -/
theorem map_lieMap (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule
      α V J)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y) :
    IsRootPlane B' (lieSubalgebraOfSubgroup (I := I') T').toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap)
      (V.map ((LieEquiv.ofBijective (lieMap f) hf).toLinearEquiv :
        LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I' G'))
      (((LieEquiv.ofBijective (lieMap f) hf).toLinearEquiv.submoduleMap V).conj J) :=
  h.map (LieEquiv.ofBijective (lieMap f) hf) hB _
    (coe_lieSubalgebraOfSubgroupComapEquiv_apply f hf hT') _ (LinearEquiv.submoduleMap_apply _ V)

variable [IsMulCommutative T'] [IsMulCommutative (T'.comap f.toMonoidHom)]

/-- *Root characters along a homomorphism with bijective differential.* Let {lean}`T'` be a closed
connected commutative subgroup whose preimage $`f^{-1}(T')` is connected and commutative too. The
root character $`\chi'` of the root plane $`\operatorname{df}(V)` of {lean}`T'`
({name}`TauCeti.IsRootPlane.map_lieMap`) takes the value $`\chi(x)` at $`f(x)`, where $`\chi` is the
root character of {lean}`V`: $`\chi = \chi' \circ f` on $`f^{-1}(T')`. -/
theorem rootCharacter_map_lieMap_apply (hf : Function.Bijective (lieMap f))
    (hT' : IsClosed (T' : Set G')) (hconn' : IsPreconnected (T' : Set G'))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule
      α V J)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y)
    (hconn : IsPreconnected ((T'.comap f.toMonoidHom : Subgroup G) : Set G)) (hV : V ≠ ⊥)
    (x : T'.comap f.toMonoidHom) :
    (h.map_lieMap hf hT' hB).rootCharacter hT' hconn'
        (mt Submodule.map_eq_bot_iff.1 hV) ⟨f x, x.property⟩ =
      h.rootCharacter (hT'.preimage f.contMDiff_toFun.continuous) hconn hV x :=
  h.rootCharacter_map_apply _ hconn hV _ (h.map_lieMap hf hT' hB) hT' hconn' _
    (fun x ↦ ⟨f x, x.property⟩)
    (fun X x hX ↦ by rw [lieExp_lieSubalgebraOfSubgroupComapEquiv, hX]) x

end TauCeti.IsRootPlane

end General

/-! ### Rank-one homomorphisms -/

section RankOne

namespace TauCeti.IsRankOneMorphism

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [T2Space G']
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {B' : LinearMap.BilinForm ℝ (LeftInvariantDerivation I' G')}
  {f : ContMDiffMonoidMorphism I I' ∞ G G'} {T' : Subgroup G'}
  {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule}
  {u w : LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

-- Use the operator-norm topology under which `GL(2, ℂ)` is a Lie group, as in
-- `TauCeti.RepresentationTheory.SU2.LieGroup`.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
  TauCeti.normedAlgebraRatOfReal

open scoped Matrix.Norms.Operator

variable {φ : ContMDiffMonoidMorphism 𝓘(ℝ, SU2.lieAlgebra.toSubmodule) I ∞
  (GLSpecialUnitary (Fin 2) ℂ) G}

/-- *Rank-one homomorphisms along a homomorphism with bijective differential.* Let
$`B'(\operatorname{df}(X), \operatorname{df}(Y)) = B(X, Y)`, and let
$`\varphi : \operatorname{SU}(2) \to G` be a rank-one homomorphism of the root {lean}`α` of the Lie
algebra $`\mathfrak{t}` of $`f^{-1}(T')` with root vectors $`u, w`. Then the composite
$`f \circ \varphi` is a rank-one homomorphism of the root $`\alpha \circ e^{-1}` of the Lie algebra
of {lean}`T'` with root vectors $`\operatorname{df}(u), \operatorname{df}(w)`, where
$`e : \mathfrak{t} \simeq \mathfrak{t}'` is the restriction of $`df`. -/
theorem comp (hf : Function.Bijective (lieMap f)) (hT' : IsClosed (T' : Set G'))
    (hφ : IsRankOneMorphism B
      (lieSubalgebraOfSubgroup (I := I) (T'.comap f.toMonoidHom)).toSubmodule α u w φ)
    (hB : ∀ X Y, B' (lieMap f X) (lieMap f Y) = B X Y) :
    IsRankOneMorphism B' (lieSubalgebraOfSubgroup (I := I') T').toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupComapEquiv f hf hT').symm.toLinearMap) (lieMap f u)
      (lieMap f w) (f.comp φ) :=
  -- The differential of the composite is `df ∘ dφ`.
  hφ.map (f.comp φ) (lieMap f).toLinearMap hf.1
    (fun X ↦ by rw [lieMap_comp, LieHom.comp_apply, LieHom.coe_toLinearMap]) _
    (coe_lieSubalgebraOfSubgroupComapEquiv_apply f hf hT') fun X Y ↦ by
      rw [coe_lieSubalgebraOfSubgroupComapEquiv_apply,
        coe_lieSubalgebraOfSubgroupComapEquiv_apply, hB]

end TauCeti.IsRankOneMorphism

end RankOne
