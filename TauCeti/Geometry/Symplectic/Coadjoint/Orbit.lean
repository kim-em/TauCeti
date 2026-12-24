/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Symplectic.Coadjoint.LieGroup
public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import TauCeti.Geometry.Symplectic.Coadjoint
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kirillov–Kostant–Souriau form on a homogeneous coadjoint orbit

Let $`G` be a real Lie group with finite-dimensional boundaryless model and Lie algebra
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)`, and fix $`\nu \in \mathfrak{g}^*`. The coset
space $`G / G_{\nu}` of its coadjoint stabilizer
$`G_{\nu} = \{g \mid \operatorname{Ad}^*_g \nu = \nu\}` is a smooth manifold on which $`G` acts
smoothly by left multiplication
({module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit`). This file makes
$`G / G_{\nu}` a symplectic manifold: the coadjoint orbit of $`\nu` with its intrinsic homogeneous
smooth structure, whose points are cosets rather than covectors.

*The KKS form.* The left-invariant Kirillov form $`\sigma_{\nu}` on $`G`
({name}`Module.Dual.leftInvariantKirillovForm`), with
$`\sigma_{\nu}(\xi^L, \eta^L) = \nu([\xi, \eta])` for left-invariant vector fields, is closed and
invariant under right translation by $`G_{\nu}`, and its kernel at $`g` is the left translate
$`d(L_g)(\mathfrak{g}_{\nu})` of the infinitesimal stabilizer
$`\mathfrak{g}_{\nu} = \{\xi \mid [\xi, \nu] = 0\}`. That translate is exactly the kernel of the
differential of the projection $`\pi : G \to G / G_{\nu}`
({name}`Module.Dual.ker_mfderiv_quotientMk_stabilizer_coadjointRepresentation`): the curves
$`t \mapsto g \exp(t \xi)` with $`\xi \in \mathfrak{g}_{\nu}` stay in the coset $`g G_{\nu}`, and
both spaces have the dimension of $`\mathfrak{g}_{\nu}`, the Lie algebra of $`G_{\nu}`. Hence
$`\sigma_{\nu}` is basic for $`\pi` and descends to a unique two-form $`\omega_{\nu}` on
$`G / G_{\nu}` with $`\pi^* \omega_{\nu} = \sigma_{\nu}`
({forward}`Module.Dual.coadjointOrbitForm`), which is symplectic
({forward}`Module.Dual.isSymplectic_coadjointOrbitForm`) and invariant under the action of $`G`.

*The orbit map.* The injective equivariant map $`[g] \mapsto \operatorname{Ad}^*_g \nu`
({name}`Representation.orbitMap` of the coadjoint representation) is a coadjoint-equivariant moment
map of $`\omega_{\nu}` for the action of $`G`
({forward}`Module.Dual.isEquivariantMomentMap_coadjointOrbitForm`), in the conventions
$`d\langle\mu, \xi\rangle = \iota_{\xi_O} \omega_{\nu}` and
$`\mu(g \cdot x) = \operatorname{Ad}^*_g(\mu(x))`. Consequently $`\omega_{\nu}` takes the defining
KKS values on generators,

$`\omega_{\nu}(\xi_O, \eta_O) = \mu([\xi, \eta])` at the point $`\mu` of the orbit,

({forward}`Module.Dual.eval₂_coadjointOrbitForm_fundamentalVectorField`), in particular
$`\nu([\xi, \eta])` at the coset of the identity
({forward}`Module.Dual.eval₂_coadjointOrbitForm_fundamentalVectorField_one`), and the differential
of the orbit map in the direction $`\xi_O` is the infinitesimal coadjoint action. The differential
of the orbit map is injective at every point
({forward}`Module.Dual.injective_differential_orbitMap_coadjointRepresentation`), so the orbit map
is an injective immersion into $`\mathfrak{g}^*`. The orbit has dimension
$`\dim \mathfrak{g} - \dim \mathfrak{g}_{\nu}`, which is even.

## Main definitions

* {forward}`Module.Dual.coadjointOrbitForm` applied to ν: the Kirillov–Kostant–Souriau form on
  $`G / G_{\nu}`.

## Main results

* {forward}`Module.Dual.isBasic_leftInvariantKirillovForm`: $`\sigma_{\nu}` is basic for
  $`G \to G / G_{\nu}`.
* {forward}`Module.Dual.mpullback_quotientMk_coadjointOrbitForm`,
  {forward}`Module.Dual.eq_coadjointOrbitForm_iff`: $`\omega_{\nu}` is the unique two-form pulling
  back to $`\sigma_{\nu}`.
* {forward}`Module.Dual.isSymplectic_coadjointOrbitForm`: $`\omega_{\nu}` is symplectic.
* {forward}`Module.Dual.mpullback_smul_coadjointOrbitForm`: $`G` acts by symplectomorphisms.
* {forward}`Module.Dual.isSymplecticMap_smul_coadjointOrbitForm`: the same, as symplectic maps.
* {forward}`Module.Dual.isEquivariantMomentMap_coadjointOrbitForm`: the orbit map is an equivariant
  moment map.
* {forward}`Module.Dual.eval₂_coadjointOrbitForm_mfderiv_mulInvariantVectorField`:
  $`\omega_{\nu}(d\pi\, \xi^L, d\pi\, \eta^L) = \nu([\xi, \eta])`.
* {forward}`Module.Dual.eval₂_coadjointOrbitForm_fundamentalVectorField`:
  $`\omega_{\nu}(\xi_O, \eta_O) = \mu([\xi, \eta])`.
* {forward}`Module.Dual.injective_differential_orbitMap_coadjointRepresentation`: the orbit map is
  an immersion; {forward}`Module.Dual.injective_mfderiv_orbitMap_coadjointRepresentation_components`
  is the same statement read in a basis of $`\mathfrak{g}`.
* {forward}`Module.Dual.even_finrank_quotientModelSpace`: the orbit has even dimension.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 22 (coadjoint orbits and their moment maps).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 14 (the KKS form and its pullback to the group).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)}

variable (ν)

/-- *A coadjoint orbit has even dimension.* Its dimension
$`\dim \mathfrak{g} - \dim \mathfrak{g}_{\nu}` is that of the algebraic tangent model
$`\mathfrak{g} / \mathfrak{g}_{\nu}`, which carries the nondegenerate alternating form
$`[\xi], [\eta] \mapsto \nu([\xi, \eta])`. -/
theorem even_finrank_quotientModelSpace :
    Even (finrank ℝ
      (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))) := by
  rw [finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator]
  exact even_finrank_quotient_lieAnnihilator ν

variable {ν}

/-- The kernel of the left-invariant Kirillov form of {lean}`ν` at {lean}`g` is the kernel of the
differential of the projection onto the coadjoint orbit $`G / G_{\nu}`. -/
theorem ker_bilinFormAt_leftInvariantKirillovForm_eq_ker_mfderiv (g : G) :
    LinearMap.ker (ν.leftInvariantKirillovForm.bilinFormAt g) =
      (mfderiv I
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) g).ker := by
  rw [ker_bilinFormAt_leftInvariantKirillovForm,
    ker_mfderiv_quotientMk_stabilizer_coadjointRepresentation]

variable (ν)

/-- *The left-invariant Kirillov form is basic* for the projection $`G \to G / G_{\nu}`. -/
theorem isBasic_leftInvariantKirillovForm :
    RoughForm.IsBasic (V := ℝ)
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
      ν.leftInvariantKirillovForm.val :=
  -- Right translation by `G_ν` acts transitively on the fibres and preserves `σ_ν`, and vertical
  -- vectors lie in the kernel of `σ_ν`.
  SmoothTwoForm.isBasic_of_mpullback_eq_of_ker_mfderiv_le
    (τ := fun h : (coadjointRepresentation ℝ I G).stabilizer ν ↦ (· * (h : G)))
    (ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff.mdifferentiable
      (by simp))
    (fun h ↦ (contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp))
    (fun h ↦ funext fun g ↦ QuotientGroup.mk_mul_of_mem g h.property)
    (fun x y hxy ↦ .inr ⟨⟨x⁻¹ * y, QuotientGroup.eq.1 hxy⟩, mul_inv_cancel_left x y⟩)
    (fun x ↦ (ker_bilinFormAt_leftInvariantKirillovForm_eq_ker_mfderiv x).ge) fun h ↦ by
      simpa only [SmoothForm.coe_mpullback] using congrArg Subtype.val
        (ν.mpullback_mul_right_leftInvariantKirillovForm_of_mem_stabilizer h.property)

/-! ### The Kirillov–Kostant–Souriau form -/

/-- *The Kirillov–Kostant–Souriau form* $`\omega_{\nu}` on the coadjoint orbit $`G / G_{\nu}`: the
descent of the left-invariant Kirillov form $`\sigma_{\nu}` along the projection
$`G \to G / G_{\nu}`, the unique two-form with $`\pi^* \omega_{\nu} = \sigma_{\nu}`
({forward}`Module.Dual.eq_coadjointOrbitForm_iff`). On generators it is
$`\omega_{\nu}(\xi_O, \eta_O) = \mu([\xi, \eta])` at the point $`\mu` of the orbit
({forward}`Module.Dual.eval₂_coadjointOrbitForm_fundamentalVectorField`). -/
def coadjointOrbitForm :
    SmoothTwoForm 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :=
  SmoothForm.descendedForm ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    QuotientGroup.mk_surjective
    ν.leftInvariantKirillovForm ν.isBasic_leftInvariantKirillovForm

/-- The KKS form pulls back to the left-invariant Kirillov form along the projection
$`G \to G / G_{\nu}`. -/
@[simp]
theorem mpullback_quotientMk_coadjointOrbitForm
    (hπ : ContMDiff I
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :
    SmoothForm.mpullback QuotientGroup.mk hπ ν.coadjointOrbitForm = ν.leftInvariantKirillovForm :=
  SmoothForm.mpullback_descendedForm

/-- *Uniqueness of the KKS form*: it is the only two-form on $`G / G_{\nu}` pulling back to the
left-invariant Kirillov form along the projection. -/
theorem eq_coadjointOrbitForm_iff
    {η : SmoothTwoForm
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)}
    (hπ : ContMDiff I
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :
    η = ν.coadjointOrbitForm ↔ SmoothForm.mpullback QuotientGroup.mk hπ η =
      ν.leftInvariantKirillovForm :=
  SmoothForm.eq_descendedForm_iff

/-- The Kirillov–Kostant–Souriau form of the zero functional vanishes. -/
@[simp]
theorem coadjointOrbitForm_zero :
    (0 : Module.Dual ℝ (GroupLieAlgebra I G)).coadjointOrbitForm = 0 := by
  rw [eq_comm, eq_coadjointOrbitForm_iff 0
      (isSubmersion_quotientMk_stabilizer_coadjointRepresentation 0).contMDiff,
    map_zero, leftInvariantKirillovForm_zero]

/-- The KKS form evaluates on images under the differential of the projection $`G \to G / G_{\nu}`
as the left-invariant Kirillov form: $`\omega_{\nu}(d\pi\, v, d\pi\, w) = \sigma_{\nu}(v, w)`. -/
theorem eval₂_coadjointOrbitForm_mfderiv (g : G) (v w : TangentSpace I g) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm
        (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
        (mfderiv I
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          QuotientGroup.mk g v)
        (mfderiv I
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          QuotientGroup.mk g w) =
      SmoothBundleForm.eval₂ ν.leftInvariantKirillovForm g v w :=
  SmoothTwoForm.eval₂_descendedForm_mfderiv g v w

/-- On the images of left-invariant vector fields under the projection $`G \to G / G_{\nu}`, the KKS
form is the Kirillov form: $`\omega_{\nu}(d\pi\, \xi^L(g), d\pi\, \eta^L(g)) = \nu([\xi, \eta])` at
every {lean}`g`. -/
theorem eval₂_coadjointOrbitForm_mfderiv_mulInvariantVectorField (ξ η : GroupLieAlgebra I G)
    (g : G) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm
        (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
        (mfderiv I _ (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
          g (mulInvariantVectorField ξ g))
        (mfderiv I _ (QuotientGroup.mk : G → G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
          g (mulInvariantVectorField η g)) =
      ν ⁅ξ, η⁆ := by
  rw [eval₂_coadjointOrbitForm_mfderiv, eval₂_leftInvariantKirillovForm_mulInvariantVectorField]

/-- *The KKS form is symplectic.* -/
theorem isSymplectic_coadjointOrbitForm : ν.coadjointOrbitForm.IsSymplectic :=
  -- `σ_ν` is closed, and its kernel is exactly the kernel of the differential of the projection.
  SmoothTwoForm.isSymplectic_descendedForm_iff.2
    ⟨ν.isClosed_leftInvariantKirillovForm, ker_bilinFormAt_leftInvariantKirillovForm_eq_ker_mfderiv⟩

/-- *{lean}`G` acts on its coadjoint orbit by symplectomorphisms*: left translation by {lean}`g`
preserves the KKS form. -/
@[simp]
theorem mpullback_smul_coadjointOrbitForm (g : G)
    (hg : ContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞
      fun x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν ↦ g • x) :
    SmoothForm.mpullback (g • ·) hg ν.coadjointOrbitForm = ν.coadjointOrbitForm := by
  have hπ := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation.contMDiff
  rw [eq_coadjointOrbitForm_iff ν hπ, SmoothForm.mpullback_mpullback_of_comp_eq hπ hg
    contMDiff_mul_left hπ (funext fun h ↦ MulAction.Quotient.smul_coe _ g h),
    mpullback_quotientMk_coadjointOrbitForm, mpullback_mul_left_leftInvariantKirillovForm]

/-- *{lean}`G` acts on its coadjoint orbit by symplectomorphisms*, as symplectic maps: the KKS form
pairs $`d(g \cdot) u` and $`d(g \cdot) v` at $`g \cdot x` as it pairs $`u` and {lean}`v` at
{lean}`x`. -/
theorem isSymplecticMap_smul_coadjointOrbitForm (g : G) :
    ν.coadjointOrbitForm.IsSymplecticMap ν.coadjointOrbitForm (g • ·) :=
  (SmoothTwoForm.isSymplecticMap_iff_mpullback_eq _).2
    (ν.mpullback_smul_coadjointOrbitForm g (ContMDiffSMul.contMDiff_const_smul (I := I) g))

/-! ### The orbit map as a moment map -/

/-- *The orbit map is a moment map.* For the action of {lean}`G` on its coadjoint orbit by left
multiplication, the orbit map $`[g] \mapsto \operatorname{Ad}^*_g \nu` is a coadjoint-equivariant
moment map of the KKS form: $`d\langle\mu, \xi\rangle = \iota_{\xi_O} \omega_{\nu}`. This is the
moment map $`g \mapsto \operatorname{Ad}^*_g \nu` of $`\sigma_{\nu}` on {lean}`G`
({name}`Module.Dual.isEquivariantMomentMap_leftInvariantKirillovForm`), descended along the
projection. -/
theorem isEquivariantMomentMap_coadjointOrbitForm :
    ν.coadjointOrbitForm.IsEquivariantMomentMap
      ((coadjointRepresentation ℝ I G).orbitMap ν) where
  contMDiff := ν.contMDiff_orbitMap_coadjointRepresentation_apply
  isHamiltonianVectorField ξ := SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ by
    have : T2Space G := I.t2Space_of_lieGroup ∞
    have hπ := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (by simp) g v
    have hcomp : (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y ξ) ∘ QuotientGroup.mk =
        fun h : G ↦ coadjointRepresentation ℝ I G h ν ξ :=
      funext fun h ↦ by rw [comp_apply, Representation.orbitMap_mk]
    -- The generator `ξ_O([g])` is the image of the generator `ξ_G(g)` of left multiplication.
    rw [InfinitesimalAction.fundamental_apply,
      ← Subgroup.mfderiv_quotientMk_fundamentalVectorField
        (isClosed_stabilizer_coadjointRepresentation I ν) g ξ,
      eval₂_coadjointOrbitForm_mfderiv, ← mvfderiv_comp_apply g
        ((ν.contMDiff_orbitMap_coadjointRepresentation_apply ξ).mdifferentiableAt (by simp))
        (hπ.contMDiff.mdifferentiableAt (by simp)), hcomp,
      ← InfinitesimalAction.fundamental_apply]
    exact ν.isEquivariantMomentMap_leftInvariantKirillovForm.eval₂_apply ξ g u
  apply_smul := (coadjointRepresentation ℝ I G).orbitMap_smul ν

/-- *The KKS form on generators.* At a point {lean}`x` of the coadjoint orbit with image
$`\mu = \operatorname{Ad}^*_g \nu` in $`\mathfrak{g}^*`, the KKS form pairs the generators of
{lean}`ξ` and {lean}`η` to $`\mu([\xi, \eta])`; at the coset of the identity this is the Kirillov
form {lean}`ν ⁅ξ, η⁆`. -/
theorem eval₂_coadjointOrbitForm_fundamentalVectorField
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm x
        (fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ x)
        (fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) η x) =
      (coadjointRepresentation ℝ I G).orbitMap ν x ⁅ξ, η⁆ := by
  simpa only [InfinitesimalAction.fundamental_apply] using SmoothTwoForm.momentCocycle_eq_zero_iff.1
    (ν.isEquivariantMomentMap_coadjointOrbitForm.momentCocycle_eq_zero x) ξ η

/-- *The KKS form at the base point.* At the coset of the identity, the KKS form pairs the
generators of {lean}`ξ` and {lean}`η` to {lean}`ν ⁅ξ, η⁆`. -/
theorem eval₂_coadjointOrbitForm_fundamentalVectorField_one (ξ η : GroupLieAlgebra I G) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm
        ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)
        (fundamentalVectorField _ ξ _) (fundamentalVectorField _ η _) =
      ν ⁅ξ, η⁆ := by
  rw [eval₂_coadjointOrbitForm_fundamentalVectorField, Representation.orbitMap_mk, map_one,
    one_apply_eq_self]

/-- *The derivative of the orbit map along generators*: in the direction $`\xi_O`, the component
$`\langle\mu, \eta\rangle` of the orbit map changes at the rate $`\mu([\eta, \xi])`. -/
theorem mvfderiv_orbitMap_coadjointRepresentation_apply_fundamentalVectorField
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) (ξ η : GroupLieAlgebra I G) :
    mvfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y η) x
        (fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ x) =
      (coadjointRepresentation ℝ I G).orbitMap ν x ⁅η, ξ⁆ := by
  rw [← ν.isEquivariantMomentMap_coadjointOrbitForm.eval₂_apply,
    InfinitesimalAction.fundamental_apply, eval₂_coadjointOrbitForm_fundamentalVectorField]

/-- *The orbit map is an immersion.* At every point of the coadjoint orbit, the differential
$`v \mapsto (\xi \mapsto d\langle\mu, \xi\rangle(v))` of the orbit map is injective. -/
theorem injective_differential_orbitMap_coadjointRepresentation
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    Function.Injective (ν.isEquivariantMomentMap_coadjointOrbitForm.differential x) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hπ := ν.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  intro v hv
  obtain ⟨u, rfl⟩ := hπ.surjective_mfderiv (by simp) g v
  -- Pulled back to `G`, `d⟨μ, ξ⟩(dπ u) = σ_ν(ξ_G, u)` vanishes for every `ξ`, and the generators
  -- `ξ_G(g)` exhaust `T_g G`, so `u` lies in the kernel of `σ_ν`, which is the kernel of `dπ`.
  have hu : u ∈ LinearMap.ker (ν.leftInvariantKirillovForm.bilinFormAt g) := by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)
    -- Write `w` as the generator `ξ_G(g)`, the right-invariant field of `ξ`.
    obtain ⟨ξ, rfl⟩ := (bijective_mulRightInvariantVectorField (I := I) g).2 w
    have hξ := congr($hv ξ)
    rw [SmoothTwoForm.IsMomentMap.differential_apply_eq_eval₂,
      InfinitesimalAction.fundamental_apply,
      ← Subgroup.mfderiv_quotientMk_fundamentalVectorField
        (isClosed_stabilizer_coadjointRepresentation I ν) g ξ,
      eval₂_coadjointOrbitForm_mfderiv, fundamentalVectorField_eq_mulRightInvariantVectorField,
      SmoothBundleForm.eval₂_swap, LinearMap.zero_apply, neg_eq_zero] at hξ
    rw [SmoothForm.bilinFormAt_apply, hξ, LinearMap.zero_apply]
  rw [ker_bilinFormAt_leftInvariantKirillovForm_eq_ker_mfderiv] at hu
  exact hu

variable {κ : Type*} [Fintype κ]

/-- *The orbit map is an immersion, in coordinates.* Read in a basis {lean}`b` of $`\mathfrak{g}`,
the differential of the orbit map $`[g] \mapsto \operatorname{Ad}^*_g \nu` is injective at every
point. -/
theorem injective_mfderiv_orbitMap_coadjointRepresentation_components
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    Function.Injective (mfderiv
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        𝓘(ℝ, κ → ℝ) (fun y i ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (b i)) x) := by
  have h := ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
  intro v w hvw
  refine ν.injective_differential_orbitMap_coadjointRepresentation x (b.ext fun i ↦ ?_)
  rw [← h.mfderiv_components_apply, ← h.mfderiv_components_apply, hvw]

end Module.Dual
