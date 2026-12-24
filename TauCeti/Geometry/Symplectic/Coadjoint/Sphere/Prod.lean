/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Prod
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbits of $`\operatorname{SU}(2) \times \operatorname{SU}(2)` as products of spheres

Let $`\varphi` = {name}`TauCeti.SU2.toSO3` : $`\operatorname{SU}(2) \to \operatorname{SO}(3)` be the
double cover and $`d\varphi` its differential at the identity, a linear isomorphism
$`\mathfrak{su}(2) \simeq \mathfrak{so}(3)`. For $`r \ne 0` and a point $`x_0` of the unit sphere
$`S^2 \subset \mathbb{R}^3`, write $`\nu_{r x_0}` for the functional on $`\mathfrak{so}(3)` attached
to $`r x_0` ({name}`TauCeti.specialOrthogonalThreeDualEquiv`). The coadjoint orbit of
$`\nu_{r x_0} \circ d\varphi` in $`\operatorname{SU}(2)` is the sphere $`S^2` with the multiple
$`r \sigma` of its area form $`\sigma` ({name}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), and
the coadjoint orbit of a product of Lie groups is the product of the coadjoint orbits of the factors
({name}`Module.Dual.coadjointOrbitProdDiffeomorph`).

This file combines the two for the group $`\operatorname{SU}(2) \times \operatorname{SU}(2)`. The
dual of its Lie algebra is $`\mathfrak{su}(2)^* \times \mathfrak{su}(2)^*`
({name}`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`), and for $`r, r' \ne 0` and
$`x_0, x_0' \in S^2` the coadjoint orbit of the covector
$`(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)` is the product of two spheres:

* the map $`[(g, h)] \mapsto (\varphi(g) x_0, \varphi(h) x_0')` is a diffeomorphism from the
  coadjoint orbit onto $`S^2 \times S^2`
  ({forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph`), equivariant along
  $`\varphi \times \varphi` ({forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_smul`);
* it carries the orbit map
  $`[(g, h)] \mapsto \operatorname{Ad}^*_{(g, h)}(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)`
  to $`(x, y) \mapsto (\nu_{r x} \circ d\varphi, \nu_{r' y} \circ d\varphi)`
  ({forward}`TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph`),
  so the coadjoint orbit consists of the pairs of functionals on the spheres of radii $`|r|` and
  $`|r'|` ({forward}`TauCeti.SU2.range_orbitMap_coadjointRepresentation_prod`);
* it pulls the sum $`\operatorname{pr}_1^*(r \sigma) + \operatorname{pr}_2^*(r' \sigma)` of the KKS
  forms of the two coadjoint spheres back to the Kirillov–Kostant–Souriau form of the covector
  ({forward}`TauCeti.SU2.mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm`).

So $`(S^2 \times S^2, r \sigma \oplus r' \sigma)` is symplectomorphic to the coadjoint orbit,
equivariantly for $`\operatorname{SU}(2) \times \operatorname{SU}(2)`. The symplectic part follows
from the general statement for products of models of coadjoint orbits,
{name}`Module.Dual.mpullback_coadjointOrbitProdDiffeomorph_trans_prodCongrOfModels_prod`.

## Main definitions

* {forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph`: the diffeomorphism
  $`[(g, h)] \mapsto (\varphi(g) x_0, \varphi(h) x_0')` from the coadjoint orbit of
  $`(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)` in
  $`\operatorname{SU}(2) \times \operatorname{SU}(2)` onto $`S^2 \times S^2`.

## Main results

* {forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_mk`,
  {forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_symm_smul`,
  {forward}`TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_smul`: its values, its inverse and its
  equivariance along $`\varphi \times \varphi`.
* {forward}`TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph`:
  it carries the orbit map to
  $`(x, y) \mapsto (\nu_{r x} \circ d\varphi, \nu_{r' y} \circ d\varphi)`.
* {forward}`TauCeti.SU2.range_orbitMap_coadjointRepresentation_prod`: the coadjoint orbit is the set
  of these pairs.
* {forward}`TauCeti.SU2.mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm`: it
  pulls the product $`r \sigma \oplus r' \sigma` of the KKS forms of the spheres back to the KKS
  form.

## Implementation notes

{forward (full := TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_mk)}`coadjointOrbitSphereProdDiffeomorph_mk`,
{forward (full := TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_symm_smul)}`coadjointOrbitSphereProdDiffeomorph_symm_smul`
and
{forward (full := TauCeti.SU2.coadjointOrbitSphereProdDiffeomorph_smul)}`coadjointOrbitSphereProdDiffeomorph_smul`
are deliberately not {attr}`@[simp]`. The type arguments of the coercion in their statements contain
the coadjoint covector several times, so they have over a hundred thousand discrimination-tree keys.
As simp lemmas they turned the per-module simp summary in the olean into a chain of 98,953 cells,
which made the olean about sixteen times larger and every importing module's simp set larger with
it. The leantar bundled with Lean v4.37.0-rc1 recurses along such a chain and overflows its stack
when the build cache is packed or unpacked; the one bundled with v4.37.0-rc2 runs on a thread with a
1 GiB stack, but the size cost remains. Pass them to {tactic}`simp` by name.

The same problem was fixed for F₄ in
[Tau Ceti PR #46031](https://github.com/TauCetiProject/TauCeti/pull/46031) and
[Tau Ceti PR #46080](https://github.com/TauCetiProject/TauCeti/pull/46080); this module's case is
[Tau Ceti issue #53982](https://github.com/TauCetiProject/TauCeti/issues/53982).

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Springer,
  1999, Sections 9.2 and 14.2 ($`\operatorname{SU}(2)` and its coadjoint orbits).
-/

public section

noncomputable section

open Function Metric Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The model space of `SU(2) × SU(2)`. -/
local notation "I₂₂" => ModelWithCorners.prod I₂ I₂

/-- The coadjoint stabilizers in `SU(2) × SU(2)`. -/
local notation "Stab₂" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2))

/-- The functional `ν_(r x) ∘ dφ` on the Lie algebra of `SU(2)`. -/
local notation "ν[" r ", " x "]" =>
  LinearMap.comp (specialOrthogonalThreeDualEquiv (r • ofLp (x : ℝ³))) dφ

/-- The covector `(ν, ν')` of `SU(2) × SU(2)`. -/
local notation "ν₂[" ν ", " ν' "]" => groupLieAlgebraDualProdDualEquivDual ℝ I₂ SU2 I₂ SU2 (ν, ν')

variable {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (x₀ x₀' : S²)

/-- *The coadjoint orbit of $`(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)` in
$`\operatorname{SU}(2) \times \operatorname{SU}(2)` as $`S^2 \times S^2`*: the diffeomorphism
$`[(g, h)] \mapsto (\varphi(g) x_0, \varphi(h) x_0')`, for $`r, r' \ne 0`. It is the diffeomorphism
of the coadjoint orbit of a product onto the product of the coadjoint orbits
({name}`Module.Dual.coadjointOrbitProdDiffeomorph`) followed by the product of the two
identifications of the coadjoint orbits of $`\operatorname{SU}(2)` with $`S^2`
({name}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`). -/
def coadjointOrbitSphereProdDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₂₂ (Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]))
      ((𝓡 2).prod (𝓡 2)) ((SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) (S² × S²) ∞ :=
  (Module.Dual.coadjointOrbitProdDiffeomorph ν[r, x₀] ν[r', x₀']).trans
    ((coadjointOrbitSphereDiffeomorph hr x₀).prodCongrOfModels
      (coadjointOrbitSphereDiffeomorph hr' x₀'))

/-- The diffeomorphism is the diffeomorphism of the coadjoint orbit of a product onto the product of
the coadjoint orbits, followed by the two identifications of coadjoint orbits of
$`\operatorname{SU}(2)` with $`S^2`. -/
theorem coe_coadjointOrbitSphereProdDiffeomorph :
    ⇑(coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀') =
      Prod.map (coadjointOrbitSphereDiffeomorph hr x₀) (coadjointOrbitSphereDiffeomorph hr' x₀') ∘
        Module.Dual.coadjointOrbitProdDiffeomorph ν[r, x₀] ν[r', x₀'] :=
  (Diffeomorph.coe_trans _ _).trans (by rw [Diffeomorph.coe_prodCongrOfModels])

/-- The diffeomorphism sends the coset of $`(g, h)` to the pair of rotated points
$`(\varphi(g) \cdot x_0, \varphi(h) \cdot x_0')`. -/
theorem coadjointOrbitSphereProdDiffeomorph_mk (g : SU2 × SU2) :
    coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' g = (toSO3 g.1 • x₀, toSO3 g.2 • x₀') := by
  rw [coe_coadjointOrbitSphereProdDiffeomorph, Function.comp_apply,
    Module.Dual.coadjointOrbitProdDiffeomorph_mk, Prod.map_apply,
    coadjointOrbitSphereDiffeomorph_mk, coadjointOrbitSphereDiffeomorph_mk]

/-- The inverse of the diffeomorphism sends the pair
$`(\varphi(g) \cdot x_0, \varphi(h) \cdot x_0')` to the coset of $`(g, h)`. -/
theorem coadjointOrbitSphereProdDiffeomorph_symm_smul (g h : SU2) :
    (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀').symm (toSO3 g • x₀, toSO3 h • x₀') =
      ((g, h) : SU2 × SU2) := by
  rw [← coadjointOrbitSphereProdDiffeomorph_mk hr hr' x₀ x₀' (g, h), Diffeomorph.symm_apply_apply]

/-- *The diffeomorphism is equivariant* along the product $`\varphi \times \varphi` of double
covers: it sends $`(g, h) \cdot y` to $`(\varphi(g) \cdot x, \varphi(h) \cdot x')`, where $`(x, x')`
is the image of {lean}`y`. -/
theorem coadjointOrbitSphereProdDiffeomorph_smul (g : SU2 × SU2)
    (y : (SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) :
    coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' (g • y) =
      (toSO3 g.1 • (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).1,
        toSO3 g.2 • (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).2) := by
  induction y using QuotientGroup.induction_on with | H k =>
  simp only [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitSphereProdDiffeomorph_mk,
    Prod.fst_mul, Prod.snd_mul, map_mul, mul_smul]

/-- *The diffeomorphism intertwines the orbit maps.* The point {lean}`y` of the coadjoint orbit is
the covector $`(\nu_{r x} \circ d\varphi, \nu_{r' x'} \circ d\varphi)` of its image $`(x, x')` in
$`S^2 \times S^2`: the orbit map
$`[(g, h)] \mapsto \operatorname{Ad}^*_{(g, h)}(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)`
becomes the parametrization
$`(x, x') \mapsto (\nu_{r x} \circ d\varphi, \nu_{r' x'} \circ d\varphi)` of a product of coadjoint
spheres. -/
theorem comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereProdDiffeomorph
    (y : (SU2 × SU2) ⧸ Stab₂ ν₂[ν[r, x₀], ν[r', x₀']]) :
    ν₂[ν[r, (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).1],
        ν[r', (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀' y).2]] =
      (Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2)).orbitMap
        ν₂[ν[r, x₀], ν[r', x₀']] y := by
  rw [Module.Dual.orbitMap_groupLieAlgebraDualProdDualEquivDual,
    coe_coadjointOrbitSphereProdDiffeomorph, Function.comp_apply, Prod.map_fst, Prod.map_snd,
    comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph,
    comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph]

/-- *The coadjoint orbits of $`\operatorname{SU}(2) \times \operatorname{SU}(2)` are products of
spheres.* The coadjoint orbit of $`(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)`
consists of the covectors $`(\nu_{r x} \circ d\varphi, \nu_{r' x'} \circ d\varphi)` for
$`x, x' \in S^2`. For $`r = 0` the first sphere collapses to the point $`0`, and likewise for
$`r' = 0`. -/
theorem range_orbitMap_coadjointRepresentation_prod :
    Set.range ((Lie.coadjointRepresentation ℝ I₂₂ (SU2 × SU2)).orbitMap
        ν₂[ν[r, x₀], ν[r', x₀']]) =
      Set.range fun p : S² × S² ↦ ν₂[ν[r, p.1], ν[r', p.2]] := by
  rw [Module.Dual.range_orbitMap_groupLieAlgebraDualProdDualEquivDual,
    range_orbitMap_coadjointRepresentation, range_orbitMap_coadjointRepresentation,
    ← Set.range_prodMap, ← Set.range_comp]
  rfl

/-- *The coadjoint orbit of $`\operatorname{SU}(2) \times \operatorname{SU}(2)` is $`S^2 \times S^2`
with the sum of the KKS forms.* The diffeomorphism
$`[(g, h)] \mapsto (\varphi(g) x_0, \varphi(h) x_0')` pulls the product form
$`\operatorname{pr}_1^*(r \sigma) + \operatorname{pr}_2^*(r' \sigma)` of the KKS forms of the two
coadjoint spheres back to the Kirillov–Kostant–Souriau form of
$`(\nu_{r x_0} \circ d\varphi, \nu_{r' x_0'} \circ d\varphi)`: it is a symplectomorphism from the
coadjoint orbit onto $`(S^2 \times S^2, r \sigma \oplus r' \sigma)`. -/
theorem mpullback_coadjointOrbitSphereProdDiffeomorph_prod_smul_sphereAreaForm :
    SmoothForm.mpullback (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀')
        (coadjointOrbitSphereProdDiffeomorph hr hr' x₀ x₀').contMDiff
        (SmoothTwoForm.prod (r • sphereAreaForm) (r' • sphereAreaForm)) =
      Module.Dual.coadjointOrbitForm ν₂[ν[r, x₀], ν[r', x₀']] :=
  Module.Dual.mpullback_coadjointOrbitProdDiffeomorph_trans_prodCongrOfModels_prod _ _ _ _
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀)
    (mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr' x₀')

end TauCeti.SU2
