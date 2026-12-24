/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental vector fields on smooth principal bundles

Let $`P` be a $`C^n` principal $`G`-bundle over a manifold $`B` modelled on $`IB`, with structure
group $`G` modelled on $`IG`. Its charted total space {forward_lean}`TauCeti.ManifoldTotalSpace G P`
carries the smooth fibrewise right action
$`\operatorname{MulAction}(G^{\mathrm{mop}}, \operatorname{ManifoldTotalSpace}(G, P))`
({name}`TauCeti.ManifoldTotalSpace.instMulAction`,
{name}`TauCeti.PrincipalBundle.contMDiff_op_smul`,
{name}`TauCeti.PrincipalBundle.instContMDiffConstSMul`), so every Lie algebra element
$`\xi \in \operatorname{GroupLieAlgebra}(IG, G)` directly generates the fundamental vector field
$`\xi^\sharp`, that is {name}`TauCeti.rightFundamentalVectorField` of $`\xi` for the product model
of $`IB` and $`IG`, on {forward_lean (ns := TauCeti.PrincipalBundle)}`ManifoldTotalSpace G P`
without a wrapper definition.

This file connects the general right-action theory of
{module}`TauCeti.Geometry.Lie.FundamentalVectorField.Right` to the smooth principal-bundle geometry
of {module}`TauCeti.Geometry.Manifold.FiberBundle.Principal`:

* *Regularity, equivariance, bracket, and exponential flow*: $`\xi^\sharp` is $`C^m` whenever
  $`m + 1 \le n`, satisfies
  $`d(R_g)_x(\xi^\sharp(x)) = (\operatorname{Ad}(g^{-1}) \xi)^\sharp(x \cdot g)` and
  $`[\xi^\sharp, \eta^\sharp] = [\xi, \eta]^\sharp`, and over $`\mathbb{R}` has integral curves
  $`t \mapsto x \cdot \exp(t \xi)` with initial velocity $`\xi^\sharp(x)` at $`0`.
* *Verticality, freeness, and the vertical-fibre isomorphism*: on a $`C^1` principal bundle,
  $`\xi^\sharp(x)` lies in the kernel of
  $`\operatorname{mfderiv}(\operatorname{prod}(IB, IG), IB, \operatorname{proj}, x)`
  ({forward}`TauCeti.PrincipalBundle.mfderiv_proj_rightFundamentalVectorField`), the map
  $`\xi \mapsto \xi^\sharp(x)` is injective
  ({forward}`TauCeti.PrincipalBundle.rightFundamentalVectorField_injective`), and its corestriction
  {forward}`TauCeti.PrincipalBundle.verticalLinearEquiv` is a linear equivalence between
  $`\operatorname{GroupLieAlgebra}(IG, G)` and the vertical tangent space
  $`\ker(\operatorname{mfderiv}(\operatorname{proj}, x))`.
* *Fibre coordinates*: over the base set of a trivialization, the fibre coordinate carries
  $`\xi^\sharp` to the left-invariant vector field of $`\xi`
  ({forward}`TauCeti.PrincipalBundle.mfderiv_fiberCoord_rightFundamentalVectorField`), as does every
  map to the group which turns the right action into right multiplication
  ({forward}`TauCeti.PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul`).
* *Naturality under bundle maps and trivial-bundle formula*: equivariant principal-bundle
  diffeomorphisms ({forward_lean (ns := TauCeti.PrincipalBundle)}`diffeomorphOfEquivariant`) and
  canonical pullback lifts ({name (full := Bundle.Pullback.lift)}`Pullback.lift`) intertwine
  fundamental vector fields, and under the product diffeomorphism
  {name}`TauCeti.ManifoldTotalSpace.diffeomorphProd` from
  {forward_lean (ns := TauCeti.PrincipalBundle)}`ManifoldTotalSpace G (Bundle.Trivial B G)` to
  $`B \times G` the fundamental vector field of $`\xi` at $`(b, g)` is
  $`(0, \operatorname{mulInvariantVectorField}(\xi, g))`
  ({forward}`TauCeti.PrincipalBundle.mfderiv_diffeomorphProd_rightFundamentalVectorField`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.rightFundamentalLinearMap`: the linear map
  $`\xi \mapsto \xi^\sharp(x)` from $`\operatorname{GroupLieAlgebra}(IG, G)` into
  $`\operatorname{TangentSpace}(\operatorname{prod}(IB, IG), x)`.
* {forward}`TauCeti.PrincipalBundle.verticalLinearEquiv`: the canonical linear isomorphism
  $`\operatorname{GroupLieAlgebra}(IG, G) \simeq_{\Bbbk} \ker(\operatorname{mfderiv}(\operatorname{proj}, x))`
  onto the vertical tangent space at $`x`.

## Main results

* {forward}`TauCeti.PrincipalBundle.contMDiff_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.mfderiv_op_smul_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.mlieBracket_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.isMIntegralCurve_op_mulInvariantExp_smul`,
  {forward}`TauCeti.PrincipalBundle.tangentMap_op_mulInvariantExp_smul_zero`: smoothness,
  right-translation equivariance, Lie bracket homomorphism, and exponential flow on
  {forward_lean (ns := TauCeti.PrincipalBundle)}`ManifoldTotalSpace G P`.
* {forward}`TauCeti.PrincipalBundle.mfderiv_proj_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.rightFundamentalVectorField_injective`,
  {forward}`TauCeti.PrincipalBundle.range_rightFundamentalLinearMap_eq_ker_mfderiv_proj`:
  verticality, pointwise freeness, and exactness at the vertical tangent space.
* {forward}`TauCeti.PrincipalBundle.exists_eq_mfderiv_add_rightFundamentalVectorField`: at a point
  of a local section $`s`, every tangent vector $`w` is $`ds(d\pi(w))` plus a vertical vector
  $`\xi^\sharp`.
* {forward}`TauCeti.PrincipalBundle.mfderiv_diffeomorphOfEquivariant_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.mfderiv_pullbackLift_rightFundamentalVectorField`,
  {forward}`TauCeti.PrincipalBundle.mfderiv_diffeomorphProd_rightFundamentalVectorField`: naturality
  under equivariant equivalences and pullback lifts, and the formula $`(0, dL_g \xi)` on
  $`B \times G`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter I, §5, Proposition 5.1 and Chapter II, §1 (fundamental vector fields and vertical tangent
  spaces of principal bundles).
* I. Kolář, P. W. Michor, and J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §10–§11.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle

section Field

variable {n : ℕ∞ω} {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable [ContMDiffMul IG n G] in
/-- On a $`C^1` principal bundle with $`C^n` group multiplication, the fundamental vector field
{name}`rightFundamentalVectorField` of {lean}`ξ` is $`C^m` whenever $`m + 1 \le n`. -/
theorem contMDiff_rightFundamentalVectorField {m : ℕ∞ω} [IsManifold IB 1 B] [IsManifold IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] (hmn : m + 1 ≤ n) (ξ : GroupLieAlgebra IG G) :
    ContMDiff (IB.prod IG) (IB.prod IG).tangent m
      (fun x : ManifoldTotalSpace G P =>
        (⟨x, rightFundamentalVectorField (IB.prod IG) ξ x⟩ :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :=
  TauCeti.contMDiff_rightFundamentalVectorField hmn (contMDiff_op_smul (n := n)) ξ

omit [PrincipalBundle G P] in
/-- At a transported point {lean}`ManifoldTotalSpace.homeomorph G P ⟨b, p⟩`, the fundamental vector
field agrees with the derivative at $`1` of the fibrewise orbit map
$`g \mapsto \langle b, op g \cdot p\rangle`. -/
theorem rightFundamentalVectorField_homeomorph (b : B) (p : P b) (ξ : GroupLieAlgebra IG G) :
    rightFundamentalVectorField (IB.prod IG) ξ (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) =
      mfderiv IG (IB.prod IG)
        (fun g : G => ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) 1 ξ := by
  rw [rightFundamentalVectorField_apply]
  congr 2
  funext g
  exact ManifoldTotalSpace.smul_homeomorph (op g) ⟨b, p⟩

/-- *Right-translation equivariance on a principal bundle.* For a principal {lean}`G`-bundle with a
$`C^1` Lie group {lean}`G`, right translation by {lean}`g` transforms the fundamental vector field
of {lean}`ξ` into that of $`\operatorname{Ad}(g^{-1}) \xi`. -/
theorem mfderiv_op_smul_rightFundamentalVectorField [LieGroup IG 1 G]
    (g : G) (ξ : GroupLieAlgebra IG G) (x : ManifoldTotalSpace G P) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y : ManifoldTotalSpace G P => op g • y) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) =
      rightFundamentalVectorField (IB.prod IG) (Lie.adjointContinuousLinearMap g⁻¹ ξ)
        (op g • x) :=
  TauCeti.mfderiv_op_smul_rightFundamentalVectorField
    ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_orbit (n := 1) one_ne_zero x 1)
    (mdifferentiableAt_orbit (n := 1) one_ne_zero (op g • x) 1) ξ

/-- A map {lean}`f` from the total space to the group which turns the right action on the orbit of
{lean}`x` into right multiplication, $`f(x \cdot g) = f(x) \cdot g`, carries the fundamental vector
field of {lean}`ξ` at {lean}`x` to the left-invariant vector field of {lean}`ξ`. -/
theorem mfderiv_rightFundamentalVectorField_of_apply_op_smul [ContMDiffMul IG 1 G]
    {f : ManifoldTotalSpace G P → G}
    {x : ManifoldTotalSpace G P} (hf : MDifferentiableAt (IB.prod IG) IG f x)
    (hfx : ∀ g : G, f (op g • x) = f x * g) (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IG f x (rightFundamentalVectorField (IB.prod IG) ξ x) =
      mulInvariantVectorField ξ (f x) := by
  have hfun : f ∘ (fun g : G ↦ op g • x) = (f x * ·) := funext hfx
  rw [rightFundamentalVectorField_apply, ← mfderiv_comp_apply_of_eq (1 : G) hf
    (mdifferentiableAt_orbit one_ne_zero x 1) (by simp), hfun,
    GroupLieAlgebra.mulInvariantVectorField_apply]

open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord) in
/-- Over the base set of its trivialization, the fibre coordinate
{name}`TauCeti.ManifoldTotalSpace.fiberCoord` carries the fundamental vector field of {lean}`ξ` to
the left-invariant vector field of {lean}`ξ`. -/
theorem mfderiv_fiberCoord_rightFundamentalVectorField [ContMDiffMul IG 1 G]
    [ContMDiffFiberBundle 1 G P IB IG] {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : ((ManifoldTotalSpace.homeomorph G P).symm x).proj ∈ (trivializationAt G P b₀).baseSet)
    (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IG (fiberCoord G P b₀) x (rightFundamentalVectorField (IB.prod IG) ξ x) =
      mulInvariantVectorField ξ (fiberCoord G P b₀ x) :=
  mfderiv_rightFundamentalVectorField_of_apply_op_smul
    ((contMDiffAt_fiberCoord hx).mdifferentiableAt one_ne_zero) (fiberCoord_op_smul hx) ξ

/-- *Lie bracket homomorphism on a principal bundle.* On a $`C^2` principal {lean}`G`-bundle with a
$`C^3` Lie group {lean}`G`, $`[\xi^\sharp, \eta^\sharp] = [\xi, \eta]^\sharp`. -/
theorem mlieBracket_rightFundamentalVectorField [CompleteSpace EB] [CompleteSpace EG]
    [LieGroup IG (minSmoothness 𝕜 3) G] [IsManifold IB (minSmoothness 𝕜 2) B]
    [ContMDiffFiberBundle (minSmoothness 𝕜 2) G P IB IG] (ξ η : GroupLieAlgebra IG G) :
    VectorField.mlieBracket (IB.prod IG)
        (rightFundamentalVectorField (M := ManifoldTotalSpace G P) (IB.prod IG) ξ)
        (rightFundamentalVectorField (IB.prod IG) η) =
      rightFundamentalVectorField (IB.prod IG) ⁅ξ, η⁆ := by
  have h23 : minSmoothness 𝕜 2 ≤ minSmoothness 𝕜 3 := minSmoothness_monotone (by norm_num)
  have : LieGroup IG (minSmoothness 𝕜 2) G := LieGroup.of_le h23
  exact TauCeti.mlieBracket_rightFundamentalVectorField
    (contMDiff_op_smul (n := minSmoothness 𝕜 2)) ξ η

/-! ### Verticality, freeness, and the vertical-fibre isomorphism -/

section Vertical

omit [PrincipalBundle G P] in
variable (IB IG) in
/-- Evaluation of fundamental vector fields at {lean}`x : ManifoldTotalSpace G P`, bundled as a
{lean}`𝕜`-linear map
{lean}`fun ξ : GroupLieAlgebra IG G ↦ rightFundamentalVectorField (IB.prod IG) ξ x`. -/
def rightFundamentalLinearMap (x : ManifoldTotalSpace G P) :
    GroupLieAlgebra IG G →ₗ[𝕜] TangentSpace (IB.prod IG) x where
  toFun ξ := rightFundamentalVectorField (IB.prod IG) ξ x
  map_add' ξ η := congrFun (rightFundamentalVectorField_add ξ η) x
  map_smul' c ξ := congrFun (rightFundamentalVectorField_smul c ξ) x

omit [PrincipalBundle G P] in
@[simp]
theorem rightFundamentalLinearMap_apply (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    rightFundamentalLinearMap IB IG x ξ = rightFundamentalVectorField (IB.prod IG) ξ x :=
  (rfl)

variable [ContMDiffMul IG 1 G]

/-- *Fundamental vector fields on a principal bundle are vertical.* The derivative of the bundle
projection annihilates {lean}`rightFundamentalVectorField (IB.prod IG) ξ x` at every point
{lean}`x`. -/
@[simp]
theorem mfderiv_proj_rightFundamentalVectorField (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) = 0 := by
  have hproj : MDifferentiableAt (IB.prod IG) IB
      (fun y : ManifoldTotalSpace G P => ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x :=
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG x).mdifferentiableAt one_ne_zero
  have hconst : ((fun y : ManifoldTotalSpace G P =>
      ((ManifoldTotalSpace.homeomorph G P).symm y).proj) ∘ fun g : G => op g • x) =
        fun _ : G => ((ManifoldTotalSpace.homeomorph G P).symm x).proj := by
    funext g
    simp
  rw [rightFundamentalVectorField_apply, ← mfderiv_comp_apply_of_eq (1 : G) hproj
    (mdifferentiableAt_orbit (n := 1) one_ne_zero x 1) (by simp) ξ, hconst, mfderiv_const]
  rfl

variable [ContMDiffFiberBundle 1 G P IB IG]

/-- *Pointwise freeness at the infinitesimal level.* At every point {lean}`x` of a $`C^1` principal
bundle, the map {lean}`fun ξ : GroupLieAlgebra IG G ↦ rightFundamentalVectorField (IB.prod IG) ξ x`
is injective. -/
theorem rightFundamentalVectorField_injective (x : ManifoldTotalSpace G P) :
    Function.Injective fun ξ : GroupLieAlgebra IG G =>
      rightFundamentalVectorField (IB.prod IG) ξ x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  intro ξ η h
  dsimp only at h
  rw [rightFundamentalVectorField_homeomorph, rightFundamentalVectorField_homeomorph] at h
  exact mfderiv_totalSpaceMk_smul_injective IB IG (n := 1) one_ne_zero p 1 h

/-- A fundamental vector field on a principal bundle vanishes at a point {lean}`x` if and only if
its generating Lie algebra element is zero. -/
@[simp]
theorem rightFundamentalVectorField_eq_zero_iff (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    rightFundamentalVectorField (IB.prod IG) ξ x = 0 ↔ ξ = 0 :=
  ⟨fun h => rightFundamentalVectorField_injective x
    (h.trans (congrFun rightFundamentalVectorField_zero x).symm),
    by rintro rfl; simp⟩

/-- Two Lie algebra elements generate the same tangent vector at {lean}`x` if and only if they are
equal. -/
@[simp]
theorem rightFundamentalVectorField_eq_iff (x : ManifoldTotalSpace G P)
    (ξ η : GroupLieAlgebra IG G) :
    rightFundamentalVectorField (IB.prod IG) ξ x =
      rightFundamentalVectorField (IB.prod IG) η x ↔ ξ = η :=
  (rightFundamentalVectorField_injective x).eq_iff

/-- *Exactness at the vertical tangent space.* At every point {lean}`x` of a $`C^1` principal
bundle, the range of $`\xi \mapsto \xi^\sharp(x)` equals the kernel of the derivative of the bundle
projection. -/
theorem range_rightFundamentalLinearMap_eq_ker_mfderiv_proj (x : ManifoldTotalSpace G P) :
    LinearMap.range (rightFundamentalLinearMap IB IG x) =
      (mfderiv (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P =>
          ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x).ker := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  · intro w hw
    obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
    have hw' : w ∈ (mfderiv IG (IB.prod IG)
        (fun g : G => ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) 1).range := by
      rwa [← ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk_smul_one G IB IG (n := 1)
        one_ne_zero p]
    obtain ⟨ξ, hξ⟩ := hw'
    exact ⟨ξ, (rightFundamentalVectorField_homeomorph b p ξ).trans hξ⟩

/-- *Tangent vectors along a local section.* Let {lean}`s` be a map from the base into the total
space which is a section near {lean}`b`, that is $`\pi(s(y)) = y` for $`y` near {lean}`b`, and
differentiable at {lean}`b`. Every tangent vector {lean}`w` at {lean}`s b` is the image
$`ds(d\pi(w))` of its projection plus a vertical vector, the fundamental vector field of some
$`\xi`. -/
theorem exists_eq_mfderiv_add_rightFundamentalVectorField {s : B → ManifoldTotalSpace G P}
    {b : B} (hs : MDifferentiableAt IB (IB.prod IG) s b)
    (hsec : (fun y ↦ ((ManifoldTotalSpace.homeomorph G P).symm (s y)).proj) =ᶠ[𝓝 b] id)
    (w : TangentSpace (IB.prod IG) (s b)) :
    ∃ ξ : GroupLieAlgebra IG G, w = mfderiv IB (IB.prod IG) s b
        (mfderiv (IB.prod IG) IB
          (fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj)
          (s b) w) +
      rightFundamentalVectorField (IB.prod IG) ξ (s b) := by
  set proj := fun y : ManifoldTotalSpace G P ↦ ((ManifoldTotalSpace.homeomorph G P).symm y).proj
  have hπ : MDifferentiableAt (IB.prod IG) IB proj (s b) :=
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG _).mdifferentiableAt one_ne_zero
  -- Since `proj ∘ s = id` near `b`, the vector `w - ds (dπ w)` is vertical.
  have hsec' : proj ∘ s =ᶠ[𝓝 b] id := hsec
  have hcomp := mfderiv_comp_apply_of_eq b hπ hs rfl (mfderiv (IB.prod IG) IB proj (s b) w)
  rw [hsec'.mfderiv_eq, mfderiv_id] at hcomp
  have hvert : w - mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB proj (s b) w) ∈
      (mfderiv (IB.prod IG) IB proj (s b)).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, ← hcomp, sub_eq_zero]
    -- `hcomp` holds up to the cast between the tangent spaces at `b` and at `π (s b) = b`.
    rfl
  rw [← range_rightFundamentalLinearMap_eq_ker_mfderiv_proj] at hvert
  obtain ⟨ξ, hξ⟩ := hvert
  exact ⟨ξ, by rw [← rightFundamentalLinearMap_apply, hξ, add_sub_cancel]⟩

variable (IB IG) in
/-- *The canonical vertical-fibre isomorphism $`\mathfrak{g} \simeq_{\Bbbk} V_x P`.* At every point
{lean}`x` of a $`C^1` principal {lean}`G`-bundle, evaluation of fundamental vector fields identifies
{lean}`GroupLieAlgebra IG G` linearly with the vertical tangent space
$`\ker(\operatorname{mfderiv}(\operatorname{proj}, x))`. -/
def verticalLinearEquiv (x : ManifoldTotalSpace G P) :
    GroupLieAlgebra IG G ≃ₗ[𝕜]
      (mfderiv (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P =>
          ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x).ker :=
  (LinearEquiv.ofInjective (rightFundamentalLinearMap IB IG x)
    (rightFundamentalVectorField_injective x)).trans
    (LinearEquiv.ofEq _ _ (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj x))

@[simp]
theorem coe_verticalLinearEquiv_apply (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G) :
    (verticalLinearEquiv IB IG x ξ : TangentSpace (IB.prod IG) x) =
      rightFundamentalVectorField (IB.prod IG) ξ x :=
  (rfl)

@[simp]
theorem verticalLinearEquiv_symm_mk (x : ManifoldTotalSpace G P)
    (ξ : GroupLieAlgebra IG G)
    (hξ : rightFundamentalVectorField (IB.prod IG) ξ x ∈
      (mfderiv (IB.prod IG) IB
        (fun y : ManifoldTotalSpace G P =>
          ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x).ker) :
    (verticalLinearEquiv IB IG x).symm
        ⟨rightFundamentalVectorField (IB.prod IG) ξ x, hξ⟩ = ξ :=
  (verticalLinearEquiv IB IG x).symm_apply_eq.2 rfl

@[simp]
theorem rightFundamentalVectorField_verticalLinearEquiv_symm
    (x : ManifoldTotalSpace G P)
    (v : (mfderiv (IB.prod IG) IB
      (fun y : ManifoldTotalSpace G P =>
        ((ManifoldTotalSpace.homeomorph G P).symm y).proj) x).ker) :
    rightFundamentalVectorField (IB.prod IG)
        ((verticalLinearEquiv IB IG x).symm v) x = (v : TangentSpace (IB.prod IG) x) :=
  congrArg Subtype.val ((verticalLinearEquiv IB IG x).apply_symm_apply v)

end Vertical

/-! ### Naturality under equivariant equivalences, pullback lifts, and trivializations -/

section Naturality

/-- *Naturality under equivariant principal-bundle equivalences.* When $`n \ne 0`, the differential
of {name}`diffeomorphOfEquivariant` sends $`\xi^\sharp(x)` to
$`\xi^\sharp(\operatorname{diffeomorphOfEquivariant}(x))`. -/
theorem mfderiv_diffeomorphOfEquivariant_rightFundamentalVectorField {Q : B → Type*}
    [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
    [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q] [LieGroup IG n G] (hn : n ≠ 0)
    (e : ∀ b, P b ≃ Q b) (he : ∀ b (g : G) (p : P b), e b (op g • p) = op g • e b p)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) n
      (ManifoldTotalSpace.fiberwiseMap (F := G) (F' := G) fun b => e b))
    (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) (diffeomorphOfEquivariant G e he hf) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) =
      rightFundamentalVectorField (IB.prod IG) ξ (diffeomorphOfEquivariant G e he hf x) :=
  mfderiv_rightFundamentalVectorField_of_map_op_smul
    ((diffeomorphOfEquivariant G e he hf).mdifferentiable hn x)
    (mdifferentiableAt_orbit hn x 1)
    (fun g => diffeomorphOfEquivariant_op_smul e he hf g x) ξ

/-- *Naturality under pullback lifts.* For a $`C^n` map $`f : B' \to B` ($`n \ne 0`), the canonical
map {lean}`Bundle.Pullback.lift f` between charted total spaces sends the fundamental vector field
of {lean}`ξ` on {lean}`f *ᵖ P` to the fundamental vector field of {lean}`ξ` on {lean}`P`. -/
theorem mfderiv_pullbackLift_rightFundamentalVectorField
    {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
    [TopologicalSpace B'] [ChartedSpace HB' B'] [∀ b, Nonempty (P b)]
    [ContMDiffMul IG n G] (hn : n ≠ 0) (f : C^n⟮IB', B'; IB, B⟯)
    (z : ManifoldTotalSpace G ((f : B' → B) *ᵖ P)) (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB'.prod IG) (IB.prod IG)
        (fun w : ManifoldTotalSpace G ((f : B' → B) *ᵖ P) =>
          ManifoldTotalSpace.homeomorph G P
            (Pullback.lift f ((ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)).symm w)))
        z (rightFundamentalVectorField (IB'.prod IG) ξ z) =
      rightFundamentalVectorField (IB.prod IG) ξ
        (ManifoldTotalSpace.homeomorph G P
          (Pullback.lift f ((ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)).symm z))) := by
  have hlift : MDifferentiableAt (IB'.prod IG) (IB.prod IG)
      (fun w : ManifoldTotalSpace G ((f : B' → B) *ᵖ P) =>
        ManifoldTotalSpace.homeomorph G P
          (Pullback.lift f ((ManifoldTotalSpace.homeomorph G ((f : B' → B) *ᵖ P)).symm w))) z :=
    (ManifoldTotalSpace.contMDiff_pullbackLift n IG f f.contMDiff z).mdifferentiableAt hn
  exact mfderiv_rightFundamentalVectorField_of_map_op_smul hlift
    (mdifferentiableAt_orbit (n := n) hn z 1)
    (fun g => ManifoldTotalSpace.pullbackLift_smul f (op g) z) ξ

/-- *Fundamental vector fields on the trivial principal bundle $`B \times G`.* Under
{name}`ManifoldTotalSpace.diffeomorphProd`, the fundamental vector field of
{lean}`ξ : GroupLieAlgebra IG G` at {lean}`x` with coordinates $`(b, g) \in B \times G` is
$`(0, \operatorname{mulInvariantVectorField}(\xi, g))`: zero along {lean}`B` and the left-invariant
vector field of {lean}`ξ` along {lean}`G`. -/
theorem mfderiv_diffeomorphProd_rightFundamentalVectorField [ContMDiffMul IG n G] (hn : n ≠ 0)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (ξ : GroupLieAlgebra IG G) :
    mfderiv (IB.prod IG) (IB.prod IG) (ManifoldTotalSpace.diffeomorphProd n B G IB IG) x
        (rightFundamentalVectorField (IB.prod IG) ξ x) =
      ((0 : TangentSpace IB (ManifoldTotalSpace.diffeomorphProd n B G IB IG x).1),
        mulInvariantVectorField ξ (ManifoldTotalSpace.diffeomorphProd n B G IB IG x).2) := by
  obtain ⟨⟨b, g⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  have hdiff : MDifferentiableAt (IB.prod IG) (IB.prod IG)
      (ManifoldTotalSpace.diffeomorphProd n B G IB IG)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) :=
    ((ManifoldTotalSpace.diffeomorphProd n B G IB IG).contMDiff _).mdifferentiableAt hn
  have horbit : MDifferentiableAt IG (IB.prod IG)
      (fun h : G => op h • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) 1 :=
    mdifferentiableAt_orbit (n := n) hn _ 1
  have hsmul (h : G) : (op h • g : Bundle.Trivial B G b) = g * h :=
    division_eq_iff.1
      ((division_trivial (B := B) (G := G) (b := b) g (g * h)).trans (inv_mul_cancel_left g h))
  have hcomp : (ManifoldTotalSpace.diffeomorphProd n B G IB IG ∘
      fun h : G => op h • ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) =
        fun h : G => (b, g * h) := by
    funext h
    rw [Function.comp_apply, ManifoldTotalSpace.smul_homeomorph,
      ManifoldTotalSpace.diffeomorphProd_homeomorph, hsmul]
  have h1 := (mfderiv_comp_apply_of_eq (1 : G) hdiff horbit (by simp) ξ).symm
  rw [rightFundamentalVectorField_apply]
  refine h1.trans ?_
  rw [hcomp]
  have hmul : MDifferentiableAt IG IG (fun h : G => g * h) 1 :=
    ((contMDiffAt_const (c := g)).mul contMDiffAt_id).mdifferentiableAt hn
  have hp := DFunLike.congr_fun
    (mfderiv_prodMk (mdifferentiableAt_const (I := IG) (I' := IB) (c := b)) hmul) ξ
  -- `TangentSpace (IB.prod IG)` is definitionally `EB × EG`, so `.prod` evaluates componentwise.
  erw [ContinuousLinearMap.prod_apply] at hp
  apply Prod.ext
  · exact (congrArg Prod.fst hp).trans (by rw [mfderiv_const, zero_apply]; rfl)
  · have hg : (ManifoldTotalSpace.diffeomorphProd n B G IB IG
        (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩)).2 = g :=
      congrArg Prod.snd (ManifoldTotalSpace.diffeomorphProd_homeomorph n IB IG ⟨b, g⟩)
    exact (congrArg Prod.snd hp).trans
      (congrArg (fun k : G => (mulInvariantVectorField ξ k : EG)) hg.symm)

end Naturality

end Field

section Real

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG (minSmoothness ℝ 3) G] [T2Space G]
  [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- *The exponential flow on a principal bundle.* For every point {lean}`x` of the charted total
space, $`t \mapsto op (\exp(t \xi)) \cdot x` is an integral curve of
{lean}`rightFundamentalVectorField (M := ManifoldTotalSpace G P) (IB.prod IG) ξ`. -/
theorem isMIntegralCurve_op_mulInvariantExp_smul
    (ξ : GroupLieAlgebra IG G) (x : ManifoldTotalSpace G P) :
    IsMIntegralCurve (fun t : ℝ => op (mulInvariantExp (t • ξ)) • x)
      (rightFundamentalVectorField (IB.prod IG) ξ) := by
  have : LieGroup IG 1 G := LieGroup.of_le (I := IG) (G := G) (m := 1) (n := minSmoothness ℝ 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)
  exact TauCeti.isMIntegralCurve_op_mulInvariantExp_smul
    (fun y => mdifferentiableAt_orbit (n := 1) one_ne_zero y 1) ξ x

/-- *Initial velocity of a fibrewise exponential curve on a principal bundle.* The tangent map of
$`t \mapsto op (\exp(t \xi)) \cdot x` sends $`\langle0, 1\rangle` to
{lean}`(⟨x, rightFundamentalVectorField (IB.prod IG) ξ x⟩ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))`.
-/
theorem tangentMap_op_mulInvariantExp_smul_zero
    (ξ : GroupLieAlgebra IG G) (x : ManifoldTotalSpace G P) :
    tangentMap 𝓘(ℝ, ℝ) (IB.prod IG) (fun t : ℝ => op (mulInvariantExp (t • ξ)) • x) ⟨0, 1⟩ =
      ⟨x, rightFundamentalVectorField (IB.prod IG) ξ x⟩ := by
  have : LieGroup IG 1 G := LieGroup.of_le (I := IG) (G := G) (m := 1) (n := minSmoothness ℝ 3)
    ((by norm_num : (1 : ℕ∞ω) ≤ 3).trans le_minSmoothness)
  exact TauCeti.tangentMap_op_mulInvariantExp_smul_zero
    (mdifferentiableAt_orbit (n := 1) one_ne_zero x 1) ξ

end Real

end TauCeti.PrincipalBundle
