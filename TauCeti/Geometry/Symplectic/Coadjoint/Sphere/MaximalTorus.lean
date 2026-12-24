/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover
public import TauCeti.RepresentationTheory.SU2.Weyl.Basic
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag manifold $`\operatorname{SU}(2) / T` is the two-sphere

Let $`T = \{\operatorname{diag}(z, z^{-1})\}` be the diagonal maximal torus of
$`\operatorname{SU}(2)` ({name}`TauCeti.SU2.torus`) and $`\varphi` = {name}`TauCeti.SU2.toSO3`, a
map $`\operatorname{SU}(2) \to \operatorname{SO}(3)`, the double cover. This file checks, for
$`\operatorname{SU}(2)`, the three inputs of the topological route to conjugacy into a maximal
torus: the torus is its own centralizer, the flag manifold $`\operatorname{SU}(2) / T` has nonzero
Euler characteristic, and left translations of $`\operatorname{SU}(2) / T` have fixed points.

* *$`\operatorname{SU}(2) / T` is the unit sphere $`S^2 \subset \mathbb{R}^3`.* The map
  $`[g] \mapsto \varphi(g) e_3` is a homeomorphism $`\operatorname{SU}(2) / T \simeq_{t} S^2`
  ({forward}`TauCeti.SU2.quotientTorusHomeomorphSphere`), equivariant along $`\varphi`
  ({forward}`TauCeti.SU2.quotientTorusHomeomorphSphere_smul`). It is the coadjoint orbit of
  $`\nu_{e_3} \circ d\varphi` read as a sphere
  ({name}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), whose coadjoint stabilizer is $`T`
  ({name}`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), so
  $`\operatorname{SU}(2) / T` is a coadjoint orbit of $`\operatorname{SU}(2)`.
* *$`\chi(\operatorname{SU}(2) / T) = 2 = |W|`.* The flag manifold has finite CW type, and its Euler
  characteristic is that of $`S^2` ({forward}`TauCeti.SU2.eulerChar_quotient_torus`), which is the
  order of the Weyl group $`W = N(T) / T` of $`\operatorname{SU}(2)`
  ({forward}`TauCeti.SU2.eulerChar_quotient_torus_eq_natCard_weylGroup`, from
  {name}`TauCeti.SU2.card_weylGroup`).
* *Every left translation of $`\operatorname{SU}(2) / T` has a fixed point.* The coset $`[g]` is
  fixed by left translation by $`k` exactly when $`g^{-1} k g \in T`, so a fixed point is a
  conjugation of $`k` into $`T`, and every $`k` has one
  ({name (scope := "TauCeti.RepresentationTheory.SU2.TorusConjugacy")}`TauCeti.SU2.exists_smul_eq_self_quotient_torus`,
  from the torus conjugacy
  {name (scope := "TauCeti.RepresentationTheory.SU2.TorusConjugacy")}`TauCeti.SU2.exists_conj_mem_torus`;
  both are in {module -checked}`TauCeti.RepresentationTheory.SU2.TorusConjugacy`).

The torus is its own centralizer, $`Z_{\operatorname{SU}(2)}(T) = T`
({name}`TauCeti.SU2.centralizer_torus`), so the covering
$`\operatorname{SU}(2) / T \to \operatorname{SU}(2) / Z_{\operatorname{SU}(2)}(T)` has one sheet.
Since $`\operatorname{SU}(2)` is path connected, left translation by $`k` is homotopic to the
identity, so its Lefschetz number is $`\chi(\operatorname{SU}(2) / T) = 2 \ne 0` and the Lefschetz
fixed point theorem predicts a fixed point. Here the fixed point is found directly, by unitary
diagonalisation.

## Main definitions

* {forward}`TauCeti.SU2.quotientTorusHomeomorphSphere`: the homeomorphism
  $`[g] \mapsto \varphi(g) e_3` from $`\operatorname{SU}(2) / T` onto $`S^2`.

## Main results

* {forward}`TauCeti.SU2.quotientTorusHomeomorphSphere_mk`,
  {forward}`TauCeti.SU2.quotientTorusHomeomorphSphere_smul`: its values and its equivariance along
  the double cover.
* {forward}`TauCeti.SU2.eulerChar_quotient_torus`: $`\chi(\operatorname{SU}(2) / T) = 2`.
* {forward}`TauCeti.SU2.eulerChar_quotient_torus_eq_natCard_weylGroup`:
  $`\chi(\operatorname{SU}(2) / T) = |W|`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter IV, Section 1 (conjugacy into a maximal torus by the
  Lefschetz fixed point theorem).
-/

public section

noncomputable section

open Matrix Metric WithLp

namespace TauCeti.SU2

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The unit vector $`e_3` of $`\mathbb{R}^3`, the axis of the rotations in the image of the torus.
-/
private def axis : S² :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

private theorem ofLp_axis : ofLp (axis : ℝ³) = Pi.single 2 1 :=
  PiLp.ofLp_single 2 2 1

/-- The coadjoint stabilizer of $`\nu_{e_3} \circ d\varphi` is the maximal torus. -/
private theorem stabilizer_axis_eq_torus :
    Representation.stabilizer
        (Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 2) ℂ) SU2)
        ((specialOrthogonalThreeDualEquiv ((1 : ℝ) • ofLp (axis : ℝ³))).comp
          (MonoidHom.groupLieAlgebraMap toSO3 (Matrix.specialUnitaryGroup.model (Fin 2) ℂ)
            (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)).toLinearMap) = torus := by
  rw [ofLp_axis]
  exact stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two one_ne_zero

/-- *The flag manifold of $`\operatorname{SU}(2)` is the two-sphere*: the homeomorphism
$`[g] \mapsto \varphi(g) e_3` from $`\operatorname{SU}(2) / T` onto the unit sphere $`S^2` of
$`\mathbb{R}^3`, where {forward_lean}`φ = TauCeti.SU2.toSO3` is the double cover
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` and $`T` the diagonal maximal torus. It is the
coadjoint orbit of $`\nu_{e_3} \circ d\varphi` read as a sphere
({name}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), whose coadjoint stabilizer is $`T`. -/
def quotientTorusHomeomorphSphere : SU2 ⧸ torus ≃ₜ S² :=
  (Subgroup.quotientHomeomorphOfEq stabilizer_axis_eq_torus.symm).trans
    (coadjointOrbitSphereDiffeomorph one_ne_zero axis).toHomeomorph

/-- The homeomorphism $`\operatorname{SU}(2) / T \simeq_{t} S^2` sends the coset of {lean}`g` to the
rotated point $`\varphi(g) \cdot e_3`. -/
private theorem quotientTorusHomeomorphSphere_mk_eq_smul (g : SU2) :
    quotientTorusHomeomorphSphere (g : SU2 ⧸ torus) = toSO3 g • axis := by
  -- Rewriting with the equation lemma of `quotientTorusHomeomorphSphere` times out on the large
  -- stabilizer type in its middle, so the composite is unfolded by `change` instead.
  change (coadjointOrbitSphereDiffeomorph one_ne_zero axis).toHomeomorph
    (Subgroup.quotientHomeomorphOfEq stabilizer_axis_eq_torus.symm g) = _
  rw [Subgroup.quotientHomeomorphOfEq_mk, Diffeomorph.coe_toHomeomorph,
    coadjointOrbitSphereDiffeomorph_mk]

/-- The homeomorphism $`\operatorname{SU}(2) / T \simeq_{t} S^2` sends the coset of {lean}`g` to the
point $`\varphi(g) e_3` of the sphere. -/
@[simp]
theorem quotientTorusHomeomorphSphere_mk (g : SU2) :
    (quotientTorusHomeomorphSphere (g : SU2 ⧸ torus) : ℝ³) =
      toLp 2 ((toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1) := by
  rw [quotientTorusHomeomorphSphere_mk_eq_smul, coe_specialUnitaryGroup_smul_unitSphere,
    ofLp_axis]

/-- *The homeomorphism $`\operatorname{SU}(2) / T \simeq_{t} S^2` is equivariant along the double
cover*: it sends the left translate $`k \cdot y` to the rotated point $`\varphi(k) \cdot \Phi y`. -/
theorem quotientTorusHomeomorphSphere_smul (k : SU2) (y : SU2 ⧸ torus) :
    quotientTorusHomeomorphSphere (k • y) = toSO3 k • quotientTorusHomeomorphSphere y := by
  induction y using QuotientGroup.induction_on with | H g =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientTorusHomeomorphSphere_mk_eq_smul,
    quotientTorusHomeomorphSphere_mk_eq_smul, map_mul, mul_smul]

/-- The flag manifold $`\operatorname{SU}(2) / T` has finite CW type, being homeomorphic to $`S^2`.
-/
instance : FiniteCWType (SU2 ⧸ torus) :=
  quotientTorusHomeomorphSphere.finiteCWType

/-- *The Euler characteristic of the flag manifold of $`\operatorname{SU}(2)` is $`2`*, that of the
two-sphere $`\operatorname{SU}(2) / T \simeq_{t} S^2`. -/
theorem eulerChar_quotient_torus : eulerChar (SU2 ⧸ torus) = 2 := by
  rw [quotientTorusHomeomorphSphere.eulerChar_eq,
    eulerChar_sphere (n := 2) (by rw [finrank_euclideanSpace_fin])]
  norm_num

/-- *$`\chi(\operatorname{SU}(2) / T) = |W|`*: the Euler characteristic $`2` of the flag manifold of
$`\operatorname{SU}(2)` is the order of its Weyl group $`W = N(T) / T`. In particular it is not
zero. -/
theorem eulerChar_quotient_torus_eq_natCard_weylGroup :
    eulerChar (SU2 ⧸ torus) = Nat.card weylGroup := by
  rw [eulerChar_quotient_torus, card_weylGroup, Nat.cast_ofNat]

end TauCeti.SU2
