/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.Lie.Coadjoint.RootPlane
public import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Group
import TauCeti.Algebra.Lie.InvariantForm.RankOne
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane
import TauCeti.Geometry.Lie.Subgroup.Weyl.Faithful
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank-one representatives of root reflections

Let $`G` be a finite-dimensional real Lie group with Lie algebra $`\mathfrak{g}` of left-invariant
derivations, let $`t \subseteq \mathfrak{g}` be a subspace and $`\alpha \in t^*`. A *root pair* of
$`t` is a pair $`x, y \in \mathfrak{g}` that every $`H \in t` rotates by the angle $`\alpha(H)`,

$`[H, x] = \alpha(H) y`,  $`[H, y] = -\alpha(H) x`;

it is *normalized* when its bracket $`Z = [x, y]` lies in $`t` with $`\alpha(Z) = 1`. For a positive
definite invariant form, $`x, y, Z` then span a copy of $`\mathfrak{so}(3) \cong \mathfrak{su}(2)`
({name}`LinearMap.BilinForm.exists_injective_lieHom_soThree_of_lie_eq_smul`). The results below use
only the first equation and the normalization. They give $`[x, H] = -\alpha(H) y` for $`H \in t` and
$`[x, Z] = -y`, so $`\operatorname{ad}(x)` kills the hyperplane $`\ker \alpha` of $`t` and rotates
the plane spanned by $`Z` and $`y`. By the adjoint-exponential formula
$`\operatorname{Ad}(\exp(X)) = \exp(\operatorname{ad}(X))`, the one-parameter subgroup of $`x` acts
on $`t` by

$`\operatorname{Ad}(\exp(\theta x)) H = H - \alpha(H) ((1 - \cos \theta) Z + \sin \theta \, y)`

({forward}`TauCeti.Lie.Ad_lieExp_smul_apply_of_lie_eq_smul`). At $`\theta = \pi` this is the *root
reflection*

$`\operatorname{Ad}(\exp(\pi x)) H = H - \alpha(H) \alpha^\vee`,  $`\alpha^\vee = 2 Z`,

which fixes $`\ker \alpha` and sends the coroot $`\alpha^\vee` (with $`\alpha(\alpha^\vee) = 2`) to
its negative ({forward}`TauCeti.Lie.Ad_lieExp_pi_smul_apply_of_lie_eq_smul`). So
$`n_{\alpha} = \exp(\pi(x))` is a group element realizing the reflection of the root $`\alpha`:

* when $`t` is the Lie algebra of a closed connected subgroup $`T`, such as a torus, $`n_{\alpha}`
  normalizes $`T` ({forward}`TauCeti.Lie.lieExp_pi_smul_mem_normalizer_of_lie_eq_smul`), since an
  element normalizes such a subgroup once its adjoint action maps the Lie algebra into itself;
* for every $`X \in t` with $`\alpha(X) = 0`, $`\operatorname{ad}(x)` kills $`X`, so the whole
  one-parameter subgroup of $`x`, and with it $`n_{\alpha}`, lies in the identity component
  $`Z_G(X)^0` of the adjoint stabilizer of $`X`
  ({name}`TauCeti.Lie.lieExp_smul_mem_connectedComponentIn_stabilizer_continuousAdjointRepresentation`).

For a maximal torus $`T` of a compact Lie group and a symmetric positive definite invariant form
$`B` on $`\mathfrak{g}`, every nonzero real root plane of $`T` ({name}`TauCeti.IsRootPlane`) with
nonzero root $`\alpha` contains a normalized root pair, a rescaling of $`v, J v` for any $`v \ne 0`
in the plane ({name}`TauCeti.IsRootPlane.exists_injective_lieHom_soThree`). Hence every real root
$`\alpha` of $`T` has a representative $`n_{\alpha}` in the normalizer $`N(T)` whose class in the
Weyl group $`N(T) / T` acts on $`\mathfrak{t}` as the $`B`-orthogonal reflection in $`\ker \alpha`,
that is, as {name}`Module.reflection` along the coroot $`\alpha^\vee \in \mathfrak{t}`, the element
with $`\alpha(\alpha^\vee) = 2` that is $`B`-orthogonal to $`\ker \alpha`; and $`n_{\alpha}` lies in
$`Z_G(X)^0` whenever $`\alpha(X) = 0`
({forward}`TauCeti.Lie.IsMaximalTorus.exists_weylAdjointRepresentation_eq_reflection`). When $`G` is
also connected, the Weyl group acts faithfully on $`\mathfrak{t}`, so the reflection is a single
element of the Weyl group
({forward}`TauCeti.Lie.IsMaximalTorus.existsUnique_weylAdjointRepresentation_eq_reflection`). No
integration of $`\mathfrak{su}(2)` to a homomorphism $`\operatorname{SU}(2) \to G` is needed for
this: $`n_{\alpha}` is an exponential.

## Main results

* {forward}`TauCeti.Lie.Ad_lieExp_smul_apply_of_lie_eq_smul`: the one-parameter subgroup of a
  normalized root pair acts on $`t` by a rotation in the plane of $`Z` and $`y`.
* {forward}`TauCeti.Lie.Ad_lieExp_pi_smul_apply_of_lie_eq_smul`: $`\exp(\pi(x))` acts on $`t` by the
  root reflection $`H \mapsto H - \alpha(H) (2 Z)`.
* {forward}`TauCeti.Lie.lieExp_pi_smul_mem_normalizer_of_lie_eq_smul`: $`\exp(\pi(x))` normalizes a
  closed connected subgroup with Lie algebra $`t`.
* {forward}`TauCeti.Lie.IsMaximalTorus.exists_weylAdjointRepresentation_eq_reflection`: every real
  root of a maximal torus of a compact Lie group has a representative in the normalizer acting on
  $`\mathfrak{t}` by the orthogonal reflection in the root, lying in $`Z_G(X)^0` whenever
  $`\alpha(X) = 0`.
* {forward}`TauCeti.Lie.IsMaximalTorus.existsUnique_weylAdjointRepresentation_eq_reflection`: for a
  compact connected Lie group, exactly one element of the Weyl group acts by this reflection.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, § 2 and Chapter V, § 2 (the subgroups of rank one
  and the reflections of the Weyl group).
* E. Meinrenken, _Lie groups and Lie algebras_, lecture notes, Proposition 12.5 (the Weyl group
  contains the root reflections).
-/

public section

noncomputable section

open Module (Dual)
open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The one-parameter subgroup of a normalized root pair -/

section RootPair

variable {t : Submodule ℝ (LeftInvariantDerivation I G)} {α : Dual ℝ t}
  {x y : LeftInvariantDerivation I G}

/-- *The one-parameter subgroup of a normalized root pair rotates {lean}`t`.* Let
$`[X, x] = \alpha(X) y` for every $`X \in t`, and let $`Z = [x, y]` lie in {lean}`t` with
$`\alpha(Z) = 1`. Then $`\exp(\theta(x))` fixes $`\ker \alpha` and acts on {lean}`t` by
$`\operatorname{Ad}(\exp(\theta x)) X = X - \alpha(X) ((1 - \cos \theta) Z + \sin \theta \, y)`. -/
theorem Ad_lieExp_smul_apply_of_lie_eq_smul
    (hx : ∀ X : t, ⁅(X : LeftInvariantDerivation I G), x⁆ = α X • y)
    (hxy : ⁅x, y⁆ ∈ t)
    (hα : α ⟨⁅x, y⁆, hxy⟩ = 1) (θ : ℝ) (X : t) :
    Ad (I := I) (lieExp (I := I) (θ • x)) X =
      (X : LeftInvariantDerivation I G) - α X • ((1 - cos θ) • ⁅x, y⁆ + sin θ • y) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have := FiniteDimensional.completeSpace ℝ (LeftInvariantDerivation I G)
  -- `ad x` sends `Z = ⁅x, y⁆` to `-y` and `-y` to `-Z`, so `exp (θ x)` rotates `Z` towards `-y`.
  have hxZ : ⁅x, ⁅x, y⁆⁆ = -y := by
    rw [← lie_skew, hx ⟨_, hxy⟩, hα, one_smul]
  have hZ : Ad (I := I) (lieExp (I := I) (θ • x)) ⁅x, y⁆ = cos θ • ⁅x, y⁆ + sin θ • -y := by
    have hAd := LeftInvariantDerivation.Ad_lieExp_apply (I := I) (θ • x) ⁅x, y⁆
    dsimp only at hAd
    rw [hAd]
    refine ContinuousLinearMap.exp_apply_eq_cos_smul_add_sin_smul _ ?_ ?_
    · simp [hxZ]
    · simp only [LinearMap.coe_toContinuousLinearMap', LieAlgebra.ad_apply, lie_neg, smul_lie]
  -- `ad x` kills the component `X - α(X) Z` of `X` in `ker α`.
  have hX₀ : Ad (I := I) (lieExp (I := I) (θ • x)) ((X : LeftInvariantDerivation I G) -
      α X • ⁅x, y⁆) = (X : LeftInvariantDerivation I G) - α X • ⁅x, y⁆ := by
    refine Ad_lieExp_apply_eq_self_of_lie_eq_zero ?_
    have h₀ := hx (X - α X • ⟨_, hxy⟩)
    simp only [map_sub, map_smul, hα, smul_eq_mul, mul_one, sub_self, zero_smul,
      Submodule.coe_sub, Submodule.coe_smul] at h₀
    rw [smul_lie, ← lie_skew, h₀, neg_zero, smul_zero]
  have hdecomp : (X : LeftInvariantDerivation I G) =
      ((X : LeftInvariantDerivation I G) - α X • ⁅x, y⁆) + α X • ⁅x, y⁆ := by abel
  rw [hdecomp, map_add, map_smul, hX₀, hZ]
  module

/-- *$`\exp(\pi(x))` acts on {lean}`t` by the root reflection.* Let $`[X, x] = \alpha(X) y` for
every $`X \in t`, and let {lean}`⁅x, y⁆` lie in {lean}`t` with {lean}`α ⟨⁅x, y⁆, hxy⟩ = 1`. Then
$`\exp(\pi(x))` acts on {lean}`t` by $`X \mapsto X - \alpha(X) \alpha^\vee`, the reflection fixing
$`\ker \alpha` along the coroot $`\alpha^\vee = 2 [x, y]`, for which $`\alpha(\alpha^\vee) = 2`. -/
theorem Ad_lieExp_pi_smul_apply_of_lie_eq_smul
    (hx : ∀ X : t, ⁅(X : LeftInvariantDerivation I G), x⁆ = α X • y)
    (hxy : ⁅x, y⁆ ∈ t)
    (hα : α ⟨⁅x, y⁆, hxy⟩ = 1) (X : t) :
    Ad (I := I) (lieExp (I := I) (π • x)) X =
      (X : LeftInvariantDerivation I G) - α X • (2 : ℝ) • ⁅x, y⁆ := by
  rw [Ad_lieExp_smul_apply_of_lie_eq_smul hx hxy hα, cos_pi, sin_pi]
  module

/-- *$`\exp(\pi(x))` normalizes {lean}`T`.* Let {lean}`T` be a closed preconnected subgroup, such as
a torus, with Lie algebra $`\mathfrak{t}`. If $`[X, x] = \alpha(X) y` for every
$`X \in \mathfrak{t}`, and {lean}`⁅x, y⁆` lies in $`\mathfrak{t}` with {lean}`α ⟨⁅x, y⁆, hxy⟩ = 1`,
then $`\exp(\pi(x))` lies in the normalizer of {lean}`T`. -/
theorem lieExp_pi_smul_mem_normalizer_of_lie_eq_smul {T : Subgroup G}
    (hT : IsClosed (T : Set G)) (hconn : IsPreconnected (T : Set G))
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hx : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      ⁅(X : LeftInvariantDerivation I G), x⁆ = α X • y)
    (hxy : ⁅x, y⁆ ∈ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (hα : α ⟨⁅x, y⁆, hxy⟩ = 1) :
    lieExp (I := I) (π • x) ∈ Subgroup.normalizer (T : Set G) := by
  refine (mem_normalizer_iff_forall_Ad_mem (I := I) hT hconn).mpr fun X hX ↦ ?_
  have h := Ad_lieExp_pi_smul_apply_of_lie_eq_smul hx hxy hα ⟨X, hX⟩
  dsimp only at h
  rw [h]
  exact sub_mem hX (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hxy))

end RootPair

/-! ### Root reflections of a maximal torus -/

section MaximalTorus

variable [CompactSpace G]

/-- A nonzero root plane of a maximal torus with nonzero root contains a normalized root pair: the
images $`x, y` of $`\hat{e}_0, \hat{e}_1` under its rank-one homomorphism $`so(3) \to \mathfrak{g}`.
-/
private theorem IsMaximalTorus.exists_lie_eq_smul_of_isRootPlane {T : Subgroup G}
    (hT : IsMaximalTorus T) {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
    (hB : B.lieInvariant (LeftInvariantDerivation I G))
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J) (hα : α ≠ 0)
    (hV : V ≠ ⊥) :
    ∃ x y : LeftInvariantDerivation I G,
      (∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
        ⁅(X : LeftInvariantDerivation I G), x⁆ = α X • y) ∧
      ∃ hxy : ⁅x, y⁆ ∈ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule, α ⟨_, hxy⟩ = 1 := by
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨f, -, ⟨c, -, hf₀, hf₁⟩, hf₂, hα₁⟩ :=
    h.exists_injective_lieHom_soThree hBs hBp hB hα hw (hT.lie_mem_of_isRootPlane h w)
  have hxy : ⁅f (soThreeEquiv ℝ (Pi.single 0 1)), f (soThreeEquiv ℝ (Pi.single 1 1))⁆ =
      f (soThreeEquiv ℝ (Pi.single 2 1)) := by
    rw [← LieHom.map_lie, lie_soThreeEquiv_single_zero_one]
  refine ⟨_, _, fun X ↦ ?_, hxy ▸ hf₂, (congrArg α (Subtype.ext hxy)).trans hα₁⟩
  rw [hf₀, hf₁, lie_smul, h.lie_apply, smul_comm]

/-- *Every real root of a maximal torus has a rank-one representative of its reflection.* Let
{lean}`T` be a maximal torus of a compact Lie group with Lie algebra $`\mathfrak{t}`, let {lean}`B`
be a symmetric positive definite invariant form on $`\mathfrak{g}`, and let {lean}`V` be a nonzero
real root plane of $`\mathfrak{t}` with nonzero root {lean}`α`. Then there are a coroot
$`\alpha^\vee \in \mathfrak{t}`, the unique element with $`\alpha(\alpha^\vee) = 2` that is
{lean}`B`-orthogonal to $`\ker \alpha`, and an element $`n` of the normalizer of {lean}`T` whose
class in the Weyl group $`N(T) / T` acts on $`\mathfrak{t}` by the reflection
$`X \mapsto X - \alpha(X) \alpha^\vee`; moreover $`n` lies in the identity component of the adjoint
stabilizer $`Z_G(X)` of every $`X \in \mathfrak{t}` with $`\alpha(X) = 0`. -/
theorem IsMaximalTorus.exists_weylAdjointRepresentation_eq_reflection {T : Subgroup G}
    [IsMulCommutative T] (hT : IsMaximalTorus T)
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J) (hα : α ≠ 0)
    (hV : V ≠ ⊥) :
    ∃ (c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (hc : α c = 2),
      (∀ X, α X = 0 → B (X : LeftInvariantDerivation I G) c = 0) ∧
      (∀ c', α c' = 2 → (∀ X, α X = 0 → B (X : LeftInvariantDerivation I G) c' = 0) → c' = c) ∧
      ∃ n : Subgroup.normalizer (T : Set G),
        T.weylAdjointRepresentation (I := I) n = (Module.reflection hc).toLinearMap ∧
        ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule, α X = 0 →
          (n : G) ∈ connectedComponentIn
            ((continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer
              (X : LeftInvariantDerivation I G) : Set G) 1 := by
  obtain ⟨x, y, hx, hxy, hα₁⟩ := hT.exists_lie_eq_smul_of_isRootPlane hBs hBp hB h hα hV
  -- The coroot `c = 2 ⁅x, y⁆` and the representative `exp (π x)`.
  obtain ⟨c, hcdef⟩ : ∃ c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      c = (2 : ℝ) • ⟨⁅x, y⁆, hxy⟩ := ⟨_, rfl⟩
  have hc : α c = 2 := by rw [hcdef, map_smul, hα₁, smul_eq_mul, mul_one]
  -- `B(X, ⁅x, y⁆) = α(X) B(y, y)` vanishes on `ker α`.
  have hcB (X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (hX : α X = 0) :
      B (X : LeftInvariantDerivation I G) c = 0 := by
    rw [hcdef, Submodule.coe_smul, map_smul, Submodule.coe_mk,
      hB.apply_lie_eq_mul_of_lie_eq_smul hx X, hX, zero_mul, smul_zero]
  have hn := lieExp_pi_smul_mem_normalizer_of_lie_eq_smul hT.isTorus.isClosed
    hT.isTorus.isConnected.isPreconnected hx hxy hα₁
  refine ⟨c, hc, hcB, fun c' hc' hc'B ↦ ?_, ⟨_, hn⟩, ?_, fun X hX ↦ ?_⟩
  · exact LinearMap.BilinForm.eq_of_apply_eq_of_forall_ker_orthogonal hBp.anisotropic
      (hc'.trans hc.symm) hc'B hcB
  · refine LinearMap.ext fun X ↦ Subtype.ext ?_
    rw [LinearEquiv.coe_toLinearMap, Module.reflection_apply,
      Subgroup.coe_weylAdjointRepresentation_mk_apply,
      Ad_lieExp_pi_smul_apply_of_lie_eq_smul hx hxy hα₁, hcdef]
    simp
  · -- `ad x` kills `X ∈ ker α`, so the one-parameter subgroup of `x` fixes `X`.
    exact lieExp_smul_mem_connectedComponentIn_stabilizer_continuousAdjointRepresentation (I := I)
      (by rw [← lie_skew, hx X, hX, zero_smul, neg_zero]) π

/-- *The reflection of a real root is a well-defined element of the Weyl group.* Let {lean}`T` be a
maximal torus of a compact connected Lie group, {lean}`B` a symmetric positive definite invariant
form on $`\mathfrak{g}`, and {lean}`V` a nonzero real root plane of $`\mathfrak{t}` with nonzero
root {lean}`α`. Then exactly one element of the Weyl group $`N(T) / T` acts on $`\mathfrak{t}` by
the reflection $`X \mapsto X - \alpha(X) \alpha^\vee` along the coroot $`\alpha^\vee`, the element
of $`\mathfrak{t}` with $`\alpha(\alpha^\vee) = 2` that is {lean}`B`-orthogonal to $`\ker \alpha`.
-/
theorem IsMaximalTorus.existsUnique_weylAdjointRepresentation_eq_reflection [ConnectedSpace G]
    {T : Subgroup G} [IsMulCommutative T] (hT : IsMaximalTorus T)
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)} (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant (LeftInvariantDerivation I G))
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J) (hα : α ≠ 0)
    (hV : V ≠ ⊥) :
    ∃ (c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (hc : α c = 2),
      (∀ X, α X = 0 → B (X : LeftInvariantDerivation I G) c = 0) ∧
      ∃! w : T.normalizerQuotient,
        T.weylAdjointRepresentation (I := I) w = (Module.reflection hc).toLinearMap := by
  obtain ⟨c, hc, hcB, -, n, hn, -⟩ :=
    hT.exists_weylAdjointRepresentation_eq_reflection hBs hBp hB h hα hV
  -- The Weyl group of a maximal torus of a compact connected Lie group acts faithfully on `𝔱`.
  exact ⟨c, hc, hcB, n, hn, fun w hw ↦ hT.weylAdjointRepresentation_injective I (hw.trans hn.symm)⟩

end MaximalTorus

end TauCeti.Lie
