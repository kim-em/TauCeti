/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Orthogonal
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie projection of compact $`\operatorname{Spin}^c` onto $`O(n) \times U(1)`

The compact group $`\operatorname{Spin}^c(n)` maps onto $`\operatorname{SO}(n) \times U(1)` by
$`[s, z] \mapsto (\pi(s), z^2)`, a local diffeomorphism onto the product of the Lie-group carrier of
$`\operatorname{SO}(n)` in the matrix units and the circle
({name}`CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange`).
The smooth orthonormal frame bundle of a Riemannian vector bundle, however, has structure group the
orthogonal group
$`O(n) = \operatorname{unitary}(\mathbb{R}^n \to_{L[\mathbb{R}]} \mathbb{R}^n)` of Euclidean space.

This file composes the rotation part with the inclusion $`\operatorname{SO}(n) \to O(n)`, an open
embedding of Lie groups ({name}`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonal`),
to obtain the smooth homomorphism

  $`\operatorname{Spin}^c(n) \to O(n) \times U(1)`,  $`[s, z] \mapsto (\pi(s), z^2)`

({forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth`), whose first component acts on
$`\mathbb{R}^n` by the rotation $`v \mapsto s v s^{-1}`. It has kernel $`\{1, [1, -1]\}` and image
$`\operatorname{SO}(n) \times U(1)`, and as a composite of local diffeomorphisms it is a local
diffeomorphism. So its differential at the identity is a continuous linear isomorphism
$`\operatorname{spin}^c(n) \simeq o(n) \times u(1)` (a continuous $`\mathbb{R}`-linear equivalence)
between the tangent Lie algebras
({forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`).

This is the isomorphism along which a connection form on a principal $`O(n) \times U(1)`-bundle,
such as the fibre product of the orthonormal frame bundle with a Levi-Civita connection and the
determinant circle bundle with a unitary connection, lifts to a connection form on a principal
$`\operatorname{Spin}^c(n)`-bundle mapping equivariantly to it, the $`\operatorname{Spin}^c`
connection
({name (scope := "TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback")}`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

## Main definitions

* {forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth`: the smooth homomorphism
  $`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`.
* {forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv`: its
  differential at the identity, a continuous linear isomorphism
  $`\operatorname{spin}^c(n) \simeq o(n) \times u(1)` (a continuous $`\mathbb{R}`-linear
  equivalence) between the tangent Lie algebras.

## Main results

* {forward (full := CliffordAlgebra.spinCGroup.coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply)}`coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply`:
  the first component acts on $`\mathbb{R}^n` through
  {name}`CliffordAlgebra.spinCGroup.toSpecialOrthogonal`.
* {forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_ofCircle`: it sends the central
  circle $`[1, z]` to $`(1, z^2)`.
* {forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetSmooth_eq_one_iff` and
  {forward}`CliffordAlgebra.spinCGroup.range_realToOrthogonalProdDetSmooth`: its kernel is
  $`\{1, [1, -1]\}` and its image is $`\operatorname{SO}(n) \times U(1)`.
* {forward}`CliffordAlgebra.spinCGroup.isLocalDiffeomorph_realToOrthogonalProdDetSmooth`: it is a
  smooth local diffeomorphism.
* {forward}`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp`:
  the differential of the rotation part $`\operatorname{Spin}^c(n) \to O(n)` is the first component
  of the isomorphism of tangent Lie algebras.
* {forward}`CliffordAlgebra.spinCGroup.groupLieAlgebraMap_det`: the differential of the
  determinant $`\operatorname{Spin}^c(n) \to U(1)` is its second component.
* {forward}`CliffordAlgebra.spinCGroup.realToOrthogonalProdDetGroupLieAlgebraEquiv_def`: the
  isomorphism of tangent Lie algebras is the one induced by the local diffeomorphism
  ({name}`MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt`), on which the generic
  $`\operatorname{Spin}^c` connection form is built.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds* (1996), §3.1.
-/

public section

noncomputable section

open CliffordAlgebra Manifold TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace CliffordAlgebra.spinCGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "IO" => ModelWithCorners.prod
  (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) (𝓡 1)
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

/-- The smooth homomorphism $`\operatorname{Spin}^c(n) \to O(n) \times U(1)`,
$`[s, z] \mapsto (\pi(s), z^2)`, from compact $`\operatorname{Spin}^c(n)` to the orthogonal group of
Euclidean space times the circle: its components are the rotation part, followed by the inclusion
$`\operatorname{SO}(n) \to O(n)`, and the determinant character. -/
def realToOrthogonalProdDetSmooth : ContMDiffMonoidMorphism IC IO ∞ G
    (EuclideanOrthogonal(n) × Circle) :=
  (((realCliffordSpecialOrthogonalToOrthogonal n).comp (realToSpecialOrthogonalRange n hQ)).prod
    (detContinuousMonoidHom (realCliffordForm n 0) hQ)).toContMDiffMonoidMorphism _ _

/-- The components of
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)` are the rotation
part, included in $`O(n)`, and the determinant. -/
@[simp]
theorem realToOrthogonalProdDetSmooth_apply (x : G) :
    realToOrthogonalProdDetSmooth n hQ x =
      (realCliffordSpecialOrthogonalToOrthogonal n (realToSpecialOrthogonalRange n hQ x),
        det (realCliffordForm n 0) hQ x) := by
  simp [realToOrthogonalProdDetSmooth]

/-- The central circle $`[1, z]` goes to $`(1, z^2)` under
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`. -/
theorem realToOrthogonalProdDetSmooth_ofCircle (z : Circle) :
    realToOrthogonalProdDetSmooth n hQ (ofCircle (realCliffordForm n 0) hQ z) = (1, z ^ 2) := by
  simp [det_ofCircle]

/-- The map $`\operatorname{Spin}^c(n) \to O(n) \times U(1)` is the map
$`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)` followed by the inclusion
$`\operatorname{SO}(n) \to O(n)` on the first factor. -/
theorem realToOrthogonalProdDetSmooth_eq_prodMap_comp :
    ⇑(realToOrthogonalProdDetSmooth n hQ) =
      Prod.map (realCliffordSpecialOrthogonalToOrthogonalSmooth n) id ∘
        realToSpecialOrthogonalProdDetSmoothRange n hQ := by
  funext x
  simp

/-- *The rotation part of $`\operatorname{Spin}^c(n)` in $`O(n)` on vectors*: the image of {lean}`x`
in $`O(n)`, the first component of {lean}`realToOrthogonalProdDetSmooth n hQ x`, acts on
$`\mathbb{R}^n` by the special orthogonal transformation $`\operatorname{toSpecialOrthogonal}(x)`,
which on the class of $`(s, z)` is $`v \mapsto s v s^{-1}`. -/
@[simp]
theorem coe_realCliffordSpecialOrthogonalToOrthogonal_realToSpecialOrthogonalRange_apply (x : G)
    (v : EuclideanSpace ℝ (Fin n)) :
    (realCliffordSpecialOrthogonalToOrthogonal n (realToSpecialOrthogonalRange n hQ x) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v =
      WithLp.toLp 2 ((toSpecialOrthogonal (realCliffordForm n 0) hQ x :
        (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v.ofLp) := by
  have hx : realToSpecialOrthogonalRange n hQ x =
      ⟨QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ))
        (toSpecialOrthogonal (realCliffordForm n 0) hQ x), _, rfl⟩ :=
    Subtype.ext (coe_realToSpecialOrthogonalRange_apply n hQ x)
  rw [hx, realCliffordSpecialOrthogonalToOrthogonal_mk,
    realCliffordSpecialOrthogonalContinuousMulEquivEuclidean_apply_apply]

/-- *The kernel of $`\operatorname{Spin}^c(n) \to O(n) \times U(1)`* is $`\{1, [1, -1]\}`, as for
$`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)`, since
$`\operatorname{SO}(n) \to O(n)` is injective. -/
theorem realToOrthogonalProdDetSmooth_eq_one_iff (x : G) :
    realToOrthogonalProdDetSmooth n hQ x = 1 ↔
      x = 1 ∨ x = ofCircle (realCliffordForm n 0) hQ (-1) := by
  rw [← realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff, realToOrthogonalProdDetSmooth_apply,
    realToSpecialOrthogonalProdDetSmoothRange_apply, Prod.mk_eq_one, Prod.mk_eq_one,
    (realCliffordSpecialOrthogonalToOrthogonal_injective n).eq_iff' (map_one _)]

/-- *The image of $`\operatorname{Spin}^c(n) \to O(n) \times U(1)` is
$`\operatorname{SO}(n) \times U(1)`*: every special orthogonal transformation and every point of the
circle come from $`\operatorname{Spin}^c(n)`, and nothing else does.
-/
theorem range_realToOrthogonalProdDetSmooth :
    Set.range (realToOrthogonalProdDetSmooth n hQ) =
      (specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) : Set EuclideanOrthogonal(n)) ×ˢ
        Set.univ := by
  simp [realToOrthogonalProdDetSmooth_eq_prodMap_comp, Set.range_comp,
    (realToSpecialOrthogonalProdDetSmoothRange_surjective n hQ).range_eq, ← Set.univ_prod_univ,
    Set.prodMap_image_prod, ← range_realCliffordSpecialOrthogonalToOrthogonal]

/-- *$`\operatorname{Spin}^c(n) \to O(n) \times U(1)` is a local diffeomorphism*: it is the local
diffeomorphism $`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times U(1)` followed by the
product of the open inclusion $`\operatorname{SO}(n) \to O(n)` with the identity of the circle. -/
theorem isLocalDiffeomorph_realToOrthogonalProdDetSmooth :
    IsLocalDiffeomorph IC IO ∞ (realToOrthogonalProdDetSmooth n hQ) := by
  rw [realToOrthogonalProdDetSmooth_eq_prodMap_comp]
  have hid : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hprod := (isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth n).prodMap hid
  exact fun x ↦ (isLocalDiffeomorph_realToSpecialOrthogonalProdDetSmoothRange n hQ x).comp
    (hg := hprod _)

/-- The differential at the identity of
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`, a continuous linear
isomorphism $`\operatorname{spin}^c(n) \simeq o(n) \times u(1)` (a continuous $`\mathbb{R}`-linear
equivalence) between the tangent Lie algebras. -/
def realToOrthogonalProdDetGroupLieAlgebraEquiv :
    GroupLieAlgebra IC G ≃L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle) :=
  (realToOrthogonalProdDetSmooth n hQ : G →* _)
    |>.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
      (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1) (by simp)

/-- The isomorphism $`\operatorname{spin}^c(n) \simeq o(n) \times u(1)` is the isomorphism of
tangent Lie algebras induced by the local diffeomorphism
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`, in the form taken
by the generic $`\operatorname{Spin}^c` connection form API. -/
theorem realToOrthogonalProdDetGroupLieAlgebraEquiv_def :
    realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ =
      MonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
        (realToOrthogonalProdDetSmooth n hQ).toMonoidHom
        (isLocalDiffeomorph_realToOrthogonalProdDetSmooth n hQ 1) (by simp) :=
  (rfl)

/-- The linear isomorphism $`\operatorname{spin}^c(n) \simeq o(n) \times u(1)` (a continuous
$`\mathbb{R}`-linear equivalence) is the differential at the identity of
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`. -/
theorem coe_realToOrthogonalProdDetGroupLieAlgebraEquiv :
    (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
        GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) =
      (realToOrthogonalProdDetSmooth n hQ : G →* _).groupLieAlgebraMap IC IO :=
  MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _

/-- *The rotation part is the first component.* The homomorphism
$`\operatorname{Spin}^c(n) \to O(n)`, the rotation part followed by the inclusion
$`\operatorname{SO}(n) \to O(n)`, is the first component of
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`. -/
theorem fst_comp_realToOrthogonalProdDetSmooth :
    (MonoidHom.fst EuclideanOrthogonal(n) Circle).comp
        (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) =
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom :=
  MonoidHom.ext fun g ↦ congrArg Prod.fst (realToOrthogonalProdDetSmooth_apply n hQ g)

/-- The rotation part $`\operatorname{Spin}^c(n) \to O(n)` is smooth. -/
theorem contMDiff_realCliffordSpecialOrthogonalToOrthogonal_comp_realToSpecialOrthogonalRange :
    ContMDiff IC (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∞
      ((realCliffordSpecialOrthogonalToOrthogonal n).comp (realToSpecialOrthogonalRange n hQ)) := by
  refine (contMDiff_fst.comp (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun).congr fun g ↦ ?_
  exact (congrArg Prod.fst (realToOrthogonalProdDetSmooth_apply n hQ g)).symm

/-- *The differential of the rotation part.* The differential at the identity of the rotation part
$`\operatorname{Spin}^c(n) \to O(n)` is the first component of the isomorphism
$`\operatorname{spin}^c(n) \simeq o(n) \times u(1)`. -/
theorem groupLieAlgebraMap_realCliffordSpecialOrthogonalToOrthogonal_comp :
    ((realCliffordSpecialOrthogonalToOrthogonal n).comp
        (realToSpecialOrthogonalRange n hQ)).toMonoidHom.groupLieAlgebraMap IC
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
      (ContinuousLinearMap.fst ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
          GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) := by
  have hfst : MDifferentiableAt IO
      (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (MonoidHom.fst EuclideanOrthogonal(n) Circle) 1 := by
    rw [MonoidHom.coe_fst]
    exact mdifferentiableAt_fst
  have hφ : MDifferentiableAt IC IO
      (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) 1 :=
    (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun.mdifferentiableAt (by simp)
  rw [← fst_comp_realToOrthogonalProdDetSmooth, MonoidHom.groupLieAlgebraMap_comp _ _ hfst hφ,
    MonoidHom.groupLieAlgebraMap_fst, coe_realToOrthogonalProdDetGroupLieAlgebraEquiv]
  -- The two sides differ only in how the factors of the Lie algebra of `O(n) × U(1)` are written:
  -- as Lie algebras of the factors, or as their model spaces, which they are by definition.
  rfl

/-- *The determinant is the second component.* The determinant character $`[s, z] \mapsto z^2` of
$`\operatorname{Spin}^c(n)` is the second component of
$`[s, z] \mapsto (\pi(s), z^2) : \operatorname{Spin}^c(n) \to O(n) \times U(1)`. -/
theorem snd_comp_realToOrthogonalProdDetSmooth :
    (MonoidHom.snd EuclideanOrthogonal(n) Circle).comp
        (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) =
      det (realCliffordForm n 0) hQ :=
  MonoidHom.ext fun g ↦ congrArg Prod.snd (realToOrthogonalProdDetSmooth_apply n hQ g)

/-- *The differential of the determinant.* The differential at the identity of the determinant
character $`\operatorname{Spin}^c(n) \to U(1)` is the second component of the isomorphism
$`\operatorname{spin}^c(n) \simeq o(n) \times u(1)`. -/
theorem groupLieAlgebraMap_det :
    (det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) =
      (ContinuousLinearMap.snd ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ :
          GroupLieAlgebra IC G →L[ℝ] GroupLieAlgebra IO (EuclideanOrthogonal(n) × Circle)) := by
  have hsnd : MDifferentiableAt IO (𝓡 1) (MonoidHom.snd EuclideanOrthogonal(n) Circle) 1 := by
    rw [MonoidHom.coe_snd]
    exact mdifferentiableAt_snd
  have hφ : MDifferentiableAt IC IO
      (realToOrthogonalProdDetSmooth n hQ : G →* EuclideanOrthogonal(n) × Circle) 1 :=
    (realToOrthogonalProdDetSmooth n hQ).contMDiff_toFun.mdifferentiableAt (by simp)
  rw [← snd_comp_realToOrthogonalProdDetSmooth, MonoidHom.groupLieAlgebraMap_comp _ _ hsnd hφ,
    MonoidHom.groupLieAlgebraMap_snd, coe_realToOrthogonalProdDetGroupLieAlgebraEquiv]
  -- As for the rotation part, the two sides differ only in how the factors of the Lie algebra of
  -- `O(n) × U(1)` are written: as Lie algebras of the factors, or as their model spaces.
  rfl

end CliffordAlgebra.spinCGroup
