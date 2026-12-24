/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RankOne
public import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character
public import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Geometry.Lie.Adjoint.LieMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Root data under conjugation of a torus

Let $`T` be a subgroup of a Lie group $`G`, for instance a maximal torus, with Lie algebra
$`\mathfrak{t} \subseteq \mathfrak{g}`, and let $`g \in G`. The Lie algebra of the conjugate
$`T' = g T g^{-1}` is $`\operatorname{Ad}(g)\, \mathfrak{t}`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_map_conj`), through the linear isomorphism
$`e = \operatorname{Ad}(g) : \mathfrak{t} \simeq \mathfrak{t}'`
({name}`TauCeti.Lie.lieSubalgebraOfSubgroupMapConjEquiv`). This file shows that conjugation by $`g`
carries all the root data of $`T` attached to an $`\operatorname{Ad}(g)`-invariant form $`B` on
$`\mathfrak{g}` to the corresponding data of $`T'`:

* *root planes*: a root plane $`V` of $`\mathfrak{t}` with root $`\alpha` and rotation $`J` gives
  the root plane $`\operatorname{Ad}(g)\, V` of $`\mathfrak{t}'` with root $`\alpha \circ e^{-1}`
  and rotation $`\operatorname{Ad}(g) \circ J \circ \operatorname{Ad}(g^{-1})`
  ({forward}`TauCeti.IsRootPlane.map_conj`);
* *root characters*: the root character of the conjugate plane is the root character of $`V`
  composed with the inverse conjugation, $`\chi'(g x g^{-1}) = \chi(x)`
  ({forward}`TauCeti.IsRootPlane.rootCharacter_map_conj_apply`);
* *coroots*: $`c \in \mathfrak{t}` satisfies $`\alpha(c) = 2` and is $`B`-orthogonal to
  $`\ker \alpha` exactly when $`e c \in \mathfrak{t}'` has these properties for
  $`\alpha \circ e^{-1}` ({forward}`TauCeti.Lie.coroot_map_conj_iff`);
* *period lattices and integral functionals*: $`\exp(e X) = 1` exactly when $`\exp X = 1`
  ({name}`TauCeti.Lie.lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff`), so $`e` carries the
  period lattice $`(2\pi)^{-1} \ker(\exp)` of $`T` onto that of $`T'`, and
  $`\mathcal{l} \in \mathfrak{t}^*` takes values in $`2\pi\mathbb{Z}` on the kernel of the
  exponential exactly when $`\mathcal{l} \circ e^{-1}` does
  ({forward}`TauCeti.Lie.exists_apply_eq_intCast_mul_map_conj_iff`);
* *rank-one homomorphisms*: if $`\varphi : \operatorname{SU}(2) \to G` is a rank-one homomorphism of
  the root $`\alpha` with root vectors $`u, w` ({name}`TauCeti.IsRankOneMorphism`), then its
  conjugate $`x \mapsto g \varphi(x) g^{-1}` is a rank-one homomorphism of the root
  $`\alpha \circ e^{-1}` with root vectors $`\operatorname{Ad}(g)\, u, \operatorname{Ad}(g)\, w`
  ({forward}`TauCeti.IsRankOneMorphism.map_conj`). Its differential is
  $`\operatorname{Ad}(g) \circ d\varphi` ({name}`ContMDiffMonoidMorphism.lieMap_conj`), so it sends
  $`\operatorname{diag}(i, -i)` to the conjugate coroot.

An invariant form obtained by averaging over a compact group, as in
{name (scope := "TauCeti.Geometry.Lie.Adjoint.InvariantForm")}`TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant`,
is $`\operatorname{Ad}(g)`-invariant for every $`g`. Nothing here uses compactness, maximality or
connectedness of $`T` beyond what the root character itself needs.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 1 and Chapter V, §§ 1–2.
* B. Conrad and C. Landesman, _Compact Lie Groups_, Appendix R (roots, coroots and their
  integrality).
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
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} {T : Subgroup G} {g : G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.IsRootPlane

open Lie

variable {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
  {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

/-- *Root planes of a conjugate subgroup.* Let {lean}`B` be invariant under $`\operatorname{Ad}(g)`.
If {lean}`V` is a root plane of the Lie algebra $`\mathfrak{t}` of {lean}`T` with root {lean}`α` and
rotation {lean}`J`, then $`\operatorname{Ad}(g)\, V` is a root plane of the Lie algebra
$`\operatorname{Ad}(g)\, \mathfrak{t}` of $`g T g^{-1}`, with root
$`\alpha \circ \operatorname{Ad}(g^{-1})` and rotation
$`\operatorname{Ad}(g) \circ J \circ \operatorname{Ad}(g^{-1})`. -/
theorem map_conj (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J)
    (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y) :
    IsRootPlane B
      (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap)
      (V.map ((Ad (I := I) g).toLinearEquiv : LeftInvariantDerivation I G →ₗ[ℝ] _))
      (((Ad (I := I) g).toLinearEquiv.submoduleMap V).conj J) :=
  h.map (Ad (I := I) g) hB _ (coe_lieSubalgebraOfSubgroupMapConjEquiv_apply T g) _
    (LinearEquiv.submoduleMap_apply _ V)

variable [IsMulCommutative T]
  (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J)
  (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y)
  (hT : IsClosed (T : Set G)) (hconn : IsPreconnected (T : Set G)) (hV : V ≠ ⊥)

/-- *Root characters of a conjugate torus.* The root character of the conjugate root plane
$`\operatorname{Ad}(g)\, V` of $`g T g^{-1}` takes the value $`\chi(x)` at $`g x g^{-1}`, where
$`\chi` is the root character of {lean}`V`: conjugation by {lean}`g` carries $`\chi` to the root
character of $`\operatorname{Ad}(g)\, V`. -/
theorem rootCharacter_map_conj_apply (x : T) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    (h.map_conj hB).rootCharacter (Subgroup.isClosed_map_conj hT g)
        (Subgroup.isPreconnected_map_conj hconn g) (mt Submodule.map_eq_bot_iff.1 hV)
        ⟨g * x * g⁻¹, Subgroup.mem_map.2 ⟨x, x.property, rfl⟩⟩ =
      h.rootCharacter hT hconn hV x := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact h.rootCharacter_map_apply hT hconn hV _ (h.map_conj hB) _ _ _
    (fun x ↦ ⟨g * x * g⁻¹, Subgroup.mem_map.2 ⟨x, x.property, rfl⟩⟩)
    (fun X x hX ↦ by rw [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, ← conj_lieExp, hX]) x

end TauCeti.IsRootPlane

namespace TauCeti.Lie

/-- *Torus conjugation transports coroots.* Let {lean}`B` be invariant under
$`\operatorname{Ad}(g)`, let {lean}`α` be a functional on the Lie algebra $`\mathfrak{t}` of
{lean}`T`, and let
$`e = \operatorname{Ad}(g) : \mathfrak{t} \simeq \operatorname{Ad}(g)\, \mathfrak{t}` be the
isomorphism onto the Lie algebra of $`g T g^{-1}`. Then $`e(c)` satisfies the coroot conditions for
$`\alpha \circ e^{-1}`, value $`2` and {lean}`B`-orthogonality to the kernel, exactly when {lean}`c`
satisfies them for {lean}`α`. -/
theorem coroot_map_conj_iff (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y)
    (α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    ((α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap)
          (lieSubalgebraOfSubgroupMapConjEquiv T g c) = 2 ∧
        ∀ X : (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule,
          (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap) X = 0 →
            B (X : LeftInvariantDerivation I G) (lieSubalgebraOfSubgroupMapConjEquiv T g c) = 0) ↔
      α c = 2 ∧ ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        α X = 0 → B (X : LeftInvariantDerivation I G) c = 0 :=
  coroot_map_iff _ (fun X Y ↦ by
    rw [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply,
      coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, hB]) α c

/-- *Torus conjugation transports integral functionals.* A functional {lean}`ℓ` on the Lie algebra
of {lean}`T` takes values in $`2\pi\mathbb{Z}` on the kernel of the exponential exactly when
$`\ell \circ \operatorname{Ad}(g^{-1})` does on the Lie algebra of $`g T g^{-1}`. -/
theorem exists_apply_eq_intCast_mul_map_conj_iff
    (ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    (∀ X : (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule,
        lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 →
          ∃ n : ℤ, ℓ ((lieSubalgebraOfSubgroupMapConjEquiv T g).symm X) = n * (2 * π)) ↔
      ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 → ∃ n : ℤ, ℓ X = n * (2 * π) := by
  set e := lieSubalgebraOfSubgroupMapConjEquiv (I := I) T g
  refine ⟨fun hℓ X hX ↦ ?_, fun hℓ X hX ↦ ?_⟩
  · simpa only [LinearEquiv.symm_apply_apply] using
      hℓ (e X) ((lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff X).2 hX)
  · obtain ⟨X, rfl⟩ := e.surjective X
    rw [LinearEquiv.symm_apply_apply]
    exact hℓ X ((lieExp_lieSubalgebraOfSubgroupMapConjEquiv_eq_one_iff X).1 hX)

end TauCeti.Lie

end General

/-! ### Rank-one homomorphisms -/

section RankOne

namespace TauCeti.IsRankOneMorphism

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} {T : Subgroup G} {g : G}
  {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule} {u w : LeftInvariantDerivation I G}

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

/-- *Torus conjugation transports rank-one homomorphisms.* Let {lean}`B` be invariant under
$`\operatorname{Ad}(g)`, and let $`\varphi : \operatorname{SU}(2) \to G` be a rank-one homomorphism
of the root {lean}`α` of the Lie algebra $`\mathfrak{t}` of {lean}`T` with root vectors $`u, w`.
Then its conjugate $`x \mapsto g \varphi(x) g^{-1}` is a rank-one homomorphism of the root
$`\alpha \circ \operatorname{Ad}(g^{-1})` of the Lie algebra of $`g T g^{-1}` with root vectors
$`\operatorname{Ad}(g)\, u, \operatorname{Ad}(g)\, w`. -/
theorem map_conj (hφ : IsRankOneMorphism B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α u w φ)
    (hB : ∀ X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y) :
    IsRankOneMorphism B
      (lieSubalgebraOfSubgroup (I := I) (T.map (MulAut.conj g).toMonoidHom)).toSubmodule
      (α ∘ₗ (lieSubalgebraOfSubgroupMapConjEquiv T g).symm.toLinearMap) (Ad (I := I) g u)
      (Ad (I := I) g w) (φ.conj g) :=
  -- The differential of the conjugate is `Ad g ∘ dφ`.
  hφ.map (φ.conj g) (Ad (I := I) g).toLinearEquiv.toLinearMap
    (Ad (I := I) g).toLinearEquiv.injective
    (fun X ↦ by
      rw [φ.lieMap_conj, LieHom.comp_apply, LieEquiv.coe_toLieHom, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv]) _
    (coe_lieSubalgebraOfSubgroupMapConjEquiv_apply T g) fun X Y ↦ by
      rw [coe_lieSubalgebraOfSubgroupMapConjEquiv_apply,
        coe_lieSubalgebraOfSubgroupMapConjEquiv_apply, hB]

end TauCeti.IsRankOneMorphism

end RankOne
