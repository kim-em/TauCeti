/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.Lie.Coadjoint.RootPlane
public import TauCeti.Geometry.Lie.Subgroup.Torus
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.RankOne
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of coroots and the Cartan integers of torus characters

Let $`T` be a maximal torus of a compact Lie group $`G`, with Lie algebra
$`\mathfrak{t} \subseteq \mathfrak{g}`, and let $`B` be a symmetric positive definite invariant form
on $`\mathfrak{g}`. For a nonzero real root plane of $`\mathfrak{t}` with nonzero root $`\alpha`,
the *coroot* $`\alpha^\vee \in \mathfrak{t}` is the element with $`\alpha(\alpha^\vee) = 2` that is
$`B`-orthogonal to $`\ker \alpha`, so $`\alpha^\vee = 2 a / B(a, a)` for the $`B`-dual
$`a \in \mathfrak{t}` of $`\alpha`. This file proves the integral normalization of these data, with
the circle period $`2\pi` of {name}`Circle.exp`, $`t \mapsto e^{it}`. Call
$`\mathcal{l} \in \mathfrak{t}^*` _integral_ when $`\ell(X) \in 2\pi\mathbb{Z}` whenever
$`\exp X = 1`, and call $`X \in \mathfrak{t}` an *integral cocharacter* when $`\exp(2\pi X) = 1`,
that is, when $`X` lies in the period lattice $`\Lambda_{\mathbb{Z}} = (2\pi)^{-1} \ker(\exp)`.

* *The coroot is an integral cocharacter*: $`\exp_G(2\pi \alpha^\vee) = 1`
  ({forward}`TauCeti.Lie.IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane`). The rank-one
  homomorphism $`\varphi_{\alpha} : \operatorname{SU}(2) \to G` of the root has differential sending
  $`\operatorname{diag}(i, -i)` to $`\alpha^\vee`
  ({name}`TauCeti.IsRootPlane.exists_contMDiffMonoidMorphism`), so it sends
  $`\operatorname{diag}(e^{is}, e^{-is})` to $`\exp_G(s \alpha^\vee)`
  ({name}`ContMDiffMonoidMorphism.map_torusExp`), and
  $`\operatorname{diag}(e^{2\pi i}, e^{-2\pi i}) = 1`
  ({name}`ContMDiffMonoidMorphism.lieExp_two_pi_smul_lieMap_torusGenerator`).
* *The differential of a character is integral.* If $`\chi : T \to S^1` satisfies
  $`\chi(\exp X) = e^{i \ell(X)}` for $`X \in \mathfrak{t}`, that is $`d\chi = i \ell`, then
  $`\mathcal{l}` is integral
  ({forward}`TauCeti.Lie.exists_apply_eq_intCast_mul_of_apply_lieExp_eq_circleExp`). The roots are
  integral in this sense
  ({name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Root.Character")}`TauCeti.IsRootPlane.exists_apply_eq_intCast_mul_of_lieExp_eq_one`).
* *Integral functionals pair integrally with integral cocharacters*
  ({forward}`TauCeti.Lie.exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one`). So the pairing
  $`\ell(\alpha^\vee)` of the real differential of every character of $`T` with every coroot is an
  integer. In terms of $`B` this is the integrality of the Cartan integer $`2 B(a, l) / B(a, a)`,
  where $`l` is the $`B`-dual of $`\mathcal{l}`
  ({forward}`TauCeti.Lie.IsMaximalTorus.exists_int_two_mul_apply_eq_mul_of_isRootPlane`). For the
  root $`\beta` of another root plane, $`\beta(\alpha^\vee)` is the usual Cartan integer.
* *The root reflection preserves both lattices.* The reflection
  $`s_{\alpha} X = X - \alpha(X) \alpha^\vee` of $`\mathfrak{t}`, by which the Weyl group element of
  the root acts
  ({name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Root.Reflection")}`TauCeti.Lie.IsMaximalTorus.exists_weylAdjointRepresentation_eq_reflection`),
  maps the period lattice to itself ({forward}`TauCeti.Lie.lieExp_two_pi_smul_reflection_eq_one`),
  and its transpose $`\ell \mapsto \ell \circ s_{\alpha} = \ell - \ell(\alpha^\vee) \alpha` maps
  integral functionals to integral functionals
  ({forward}`TauCeti.Lie.exists_apply_reflection_eq_intCast_mul_of_lieExp_eq_one`). Both statements
  are proved for any integral $`\alpha` and integral cocharacter $`c` with $`\alpha(c) = 2`, which
  the root and its coroot are.

## Main results

* {forward}`TauCeti.Lie.IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane`:
  $`\exp_G(2\pi \alpha^\vee) = 1`.
* {forward}`TauCeti.Lie.exists_apply_eq_intCast_mul_of_apply_lieExp_eq_circleExp`: the differential
  of a character is integral.
* {forward}`TauCeti.Lie.exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one`: an integral
  functional takes integer values on integral cocharacters.
* {forward}`TauCeti.Lie.IsMaximalTorus.exists_int_two_mul_apply_eq_mul_of_isRootPlane`: the Cartan
  integer $`2 B(a, l) / B(a, a)` of an integral functional is an integer.
* {forward}`TauCeti.Lie.lieExp_two_pi_smul_reflection_eq_one`,
  {forward}`TauCeti.Lie.exists_apply_reflection_eq_intCast_mul_of_lieExp_eq_one`: the reflection
  along an integral cocharacter preserves the period lattice and the integral functionals.

## References

* B. Conrad and C. Landesman, _Compact Lie Groups_, Appendix R, Proposition R.2.1 and its proof
  (integrality of coroots and of the pairing of characters with coroots).
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 2 (the subgroups $`\operatorname{SU}(2)` attached to
  the roots).
-/

public section

noncomputable section

open Module (Dual)
open Real
open scoped ContDiff Manifold

namespace TauCeti.Lie

/-! ### Integral functionals and integral cocharacters -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- *The differential of a character is integral on the kernel of the exponential.* Let {lean}`T` be
a closed subgroup of {lean}`G` and $`\chi : T \to S^1` a map with {lean}`χ 1 = 1` whose real
differential is {lean}`ℓ`, that is $`\chi(\exp X) = e^{i \ell(X)}` for every {lean}`X` in the Lie
algebra of {lean}`T`. Then $`\ell(X) \in 2\pi\mathbb{Z}` whenever $`\exp X = 1`. -/
theorem exists_apply_eq_intCast_mul_of_apply_lieExp_eq_circleExp {T : Subgroup G}
    (hT : IsClosed (T : Set G)) {F : Type*} [FunLike F T Circle] [OneHomClass F T Circle] (χ : F)
    {ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hχ : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      χ ⟨lieExp (I := I) (X : LeftInvariantDerivation I G),
          lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT
            ((LieSubalgebra.mem_toSubmodule _).1 X.property)⟩ =
        Circle.exp (ℓ X))
    {X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hX : lieExp (I := I) (X : LeftInvariantDerivation I G) = 1) :
    ∃ n : ℤ, ℓ X = n * (2 * π) := by
  rw [← Circle.exp_eq_one, ← hχ X, ← map_one χ]
  exact congrArg χ (Subtype.ext hX)

variable {t : Submodule ℝ (LeftInvariantDerivation I G)} {α ℓ : Dual ℝ t} {c : t}

/-- *Integral functionals pair integrally with integral cocharacters.* Let $`\mathcal{l} \in t^*`
take values in $`2\pi\mathbb{Z}` on the kernel of the exponential, as the real differential of a
character does ({name}`exists_apply_eq_intCast_mul_of_apply_lieExp_eq_circleExp`), and let
$`c \in t` satisfy $`\exp(2\pi c) = 1`. Then $`\mathcal{l}(c)` is an integer. -/
theorem exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one
    (hℓ : ∀ X : t, lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 →
      ∃ n : ℤ, ℓ X = n * (2 * π))
    (hc : lieExp (I := I) ((2 * π) • (c : LeftInvariantDerivation I G)) = 1) :
    ∃ n : ℤ, ℓ c = n := by
  obtain ⟨n, hn⟩ := hℓ ((2 * π) • c) hc
  refine ⟨n, mul_right_cancel₀ two_pi_pos.ne' ?_⟩
  rw [map_smul, smul_eq_mul] at hn
  linear_combination hn

/-- *A reflection along an integral cocharacter preserves the integral functionals.* Let
$`\alpha, \mathcal{l} \in t^*` take values in $`2\pi\mathbb{Z}` on the kernel of the exponential,
and let $`c \in t` satisfy $`\alpha(c) = 2` and $`\exp(2\pi c) = 1`. Then
$`\mathcal{l} \circ s = \mathcal{l} - \mathcal{l}(c) \alpha`, the transform of {lean}`ℓ` under the
reflection $`s X = X - \alpha(X) c`, also takes values in $`2\pi\mathbb{Z}` on the kernel of the
exponential. For a root {lean}`α` of a maximal torus and its coroot $`c = \alpha^\vee`
({forward}`IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane`), $`s` is the root reflection.
-/
theorem exists_apply_reflection_eq_intCast_mul_of_lieExp_eq_one
    (hα : ∀ X : t, lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 →
      ∃ n : ℤ, α X = n * (2 * π))
    (hℓ : ∀ X : t, lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 →
      ∃ n : ℤ, ℓ X = n * (2 * π))
    (hc : α c = 2) (hc₁ : lieExp (I := I) ((2 * π) • (c : LeftInvariantDerivation I G)) = 1)
    {X : t} (hX : lieExp (I := I) (X : LeftInvariantDerivation I G) = 1) :
    ∃ n : ℤ, ℓ (Module.reflection hc X) = n * (2 * π) := by
  obtain ⟨m, hm⟩ := exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one hℓ hc₁
  obtain ⟨k, hk⟩ := hℓ X hX
  obtain ⟨j, hj⟩ := hα X hX
  refine ⟨k - j * m, ?_⟩
  rw [Module.reflection_apply, map_sub, map_smul, smul_eq_mul, hk, hj, hm]
  push_cast
  ring

/-- *A reflection along an integral cocharacter preserves the period lattice.* Let {lean}`T` be a
commutative subgroup with Lie algebra $`\mathfrak{t}`, let $`\alpha \in \mathfrak{t}^*` take values
in $`2\pi\mathbb{Z}` on the kernel of the exponential, and let $`c \in \mathfrak{t}` satisfy
$`\alpha(c) = 2` and $`\exp(2\pi c) = 1`. If $`X \in \mathfrak{t}` satisfies $`\exp(2\pi X) = 1`,
then so does its reflection $`s X = X - \alpha(X) c`. For a root {lean}`α` of a maximal torus and
its coroot $`c = \alpha^\vee` ({forward}`IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane`),
$`s` is the root reflection. -/
theorem lieExp_two_pi_smul_reflection_eq_one {T : Subgroup G} [IsMulCommutative T]
    {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    {c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hα : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 → ∃ n : ℤ, α X = n * (2 * π))
    (hc : α c = 2) (hc₁ : lieExp (I := I) ((2 * π) • (c : LeftInvariantDerivation I G)) = 1)
    {X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hX : lieExp (I := I) ((2 * π) • (X : LeftInvariantDerivation I G)) = 1) :
    lieExp (I := I) ((2 * π) • (Module.reflection hc X : LeftInvariantDerivation I G)) = 1 := by
  -- `α(X)` is an integer `n`, since `α` is integral and `2π X` lies in the kernel of `exp`.
  obtain ⟨n, hαX⟩ := exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one hα hX
  -- So `2π s X = 2π X - n (2π c)` is a difference of commuting elements of the kernel.
  have hcomm : ⁅(2 * π) • (X : LeftInvariantDerivation I G),
      -((n : ℝ) • (2 * π) • (c : LeftInvariantDerivation I G))⁆ = 0 :=
    lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (K := T)
      (Submodule.smul_mem _ _ X.property)
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ c.property)))
  have hpow : lieExp (I := I) ((n : ℝ) • (2 * π) • (c : LeftInvariantDerivation I G)) = 1 := by
    rw [Int.cast_smul_eq_zsmul, lieExp_zsmul, hc₁, one_zpow]
  have heq : (2 * π) • (Module.reflection hc X : LeftInvariantDerivation I G) =
      (2 * π) • (X : LeftInvariantDerivation I G) +
        -((n : ℝ) • (2 * π) • (c : LeftInvariantDerivation I G)) := by
    simp only [Module.reflection_apply, Submodule.coe_sub, Submodule.coe_smul, hαX]
    module
  rw [heq, lieExp_add_of_lie_eq_zero hcomm, lieExp_neg, hX, hpow, inv_one, one_mul]

end Integral

/-! ### Coroots of a maximal torus -/

section Coroot

-- The rank-one homomorphisms `SU(2) → G` are constructed for models in `Type`.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  {T : Subgroup G} {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
  {α : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
  {V : Submodule ℝ (LeftInvariantDerivation I G)} {J : Module.End ℝ V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- *The coroot is an integral cocharacter.* Let {lean}`T` be a maximal torus of a compact Lie group
with Lie algebra $`\mathfrak{t}`, let {lean}`B` be a symmetric positive definite invariant form on
$`\mathfrak{g}`, and let {lean}`V` be a nonzero real root plane of $`\mathfrak{t}` with nonzero root
{lean}`α`. The coroot $`\alpha^\vee \in \mathfrak{t}`, the element with $`\alpha(\alpha^\vee) = 2`
that is {lean}`B`-orthogonal to $`\ker \alpha`, satisfies $`\exp_G(2\pi \alpha^\vee) = 1`. -/
theorem IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane (hT : IsMaximalTorus T)
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
    (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J) (hα : α ≠ 0)
    (hV : V ≠ ⊥) {c : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule} (hc : α c = 2)
    (hcB : ∀ X, α X = 0 → B (X : LeftInvariantDerivation I G) c = 0) :
    lieExp (I := I) ((2 * π) • (c : LeftInvariantDerivation I G)) = 1 := by
  have := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- The differential of the rank-one homomorphism `φ_α` sends `diag(i, -i)` to the coroot.
  obtain ⟨φ, -, hφt, hφα, hφB, -⟩ :=
    h.exists_contMDiffMonoidMorphism hBs hBp hB hα hv (hT.lie_mem_of_isRootPlane h v)
  obtain rfl : (⟨_, hφt⟩ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) = c :=
    LinearMap.BilinForm.eq_of_apply_eq_of_forall_ker_orthogonal hBp.anisotropic
      (hφα.trans hc.symm) hφB hcB
  exact φ.lieExp_two_pi_smul_lieMap_torusGenerator

/-- *The Cartan integer of an integral functional.* In the setting of
{name}`IsMaximalTorus.lieExp_two_pi_smul_eq_one_of_isRootPlane`, let $`a, l \in \mathfrak{t}` be the
{lean}`B`-duals of the root {lean}`α` and of a functional $`\mathcal{l} \in \mathfrak{t}^*` taking
values in $`2\pi\mathbb{Z}` on the kernel of the exponential, for instance the real differential of
a character of {lean}`T`. Then $`2 B(a, l) / B(a, a)`, the pairing $`\ell(\alpha^\vee)`, is an
integer. -/
theorem IsMaximalTorus.exists_int_two_mul_apply_eq_mul_of_isRootPlane (hT : IsMaximalTorus T)
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef)
    (hB : B.lieInvariant (LeftInvariantDerivation I G))
    (h : IsRootPlane B (lieSubalgebraOfSubgroup (I := I) T).toSubmodule α V J) (hα : α ≠ 0)
    (hV : V ≠ ⊥) {ℓ : Dual ℝ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (hℓ : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      lieExp (I := I) (X : LeftInvariantDerivation I G) = 1 → ∃ n : ℤ, ℓ X = n * (2 * π))
    {a l : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule}
    (ha : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      B (a : LeftInvariantDerivation I G) X = α X)
    (hl : ∀ X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule,
      B (l : LeftInvariantDerivation I G) X = ℓ X) :
    ∃ n : ℤ, 2 * B (a : LeftInvariantDerivation I G) l = n * B a a := by
  have haa : B (a : LeftInvariantDerivation I G) a ≠ 0 := by
    refine fun h0 ↦ hα (LinearMap.ext fun X ↦ ?_)
    rw [← ha, Submodule.coe_eq_zero.mp (hBp.anisotropic _ h0), Submodule.coe_zero,
      LinearMap.map_zero₂, LinearMap.zero_apply]
  have hBsymm (X Y : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
      B (X : LeftInvariantDerivation I G) Y = B (Y : LeftInvariantDerivation I G) X :=
    hBs.eq _ _
  -- The coroot is `α^∨ = (2 / B(a, a)) a`, an integral cocharacter.
  have hc : α ((2 / B (a : LeftInvariantDerivation I G) a) • a) = 2 := by
    rw [map_smul, ← ha, smul_eq_mul, div_mul_cancel₀ _ haa]
  obtain ⟨n, hn⟩ := exists_apply_eq_intCast_of_lieExp_two_pi_smul_eq_one hℓ
    (hT.lieExp_two_pi_smul_eq_one_of_isRootPlane hBs hBp hB h hα hV hc
      fun X hX ↦ by rw [Submodule.coe_smul, map_smul, hBsymm X a, ha X, hX, smul_zero])
  refine ⟨n, ?_⟩
  rw [map_smul, ← hl, smul_eq_mul, hBsymm l a] at hn
  field_simp at hn
  linear_combination hn

end Coroot

end TauCeti.Lie
