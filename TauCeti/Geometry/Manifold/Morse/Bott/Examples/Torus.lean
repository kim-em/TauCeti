/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic
public import TauCeti.AlgebraicTopology.Singular.Torus.ZLattice
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bott model of $`\cos \theta` on the torus and the homology of the torus

On the torus with angular coordinates $`(\theta, \varphi)`, the height function $`f = \cos \theta`
is Morse–Bott with two critical circles: the minimum circle $`C_0 = \{\theta = \pi\}`, whose
negative normal bundle has rank $`0`, and the maximum circle $`C_1 = \{\theta = 0\}`, whose negative
normal bundle is the trivial line spanned by $`\partial_\theta`. For a symmetric metric
$`h(\theta)\, d\theta^2 + d\varphi^2` the two trajectory families from $`C_1` to $`C_0`, one through
each open semicircle of $`\theta`, end at the same angle $`\varphi` with opposite signs, so the
trajectory correspondence vanishes already on chains. The finite Bott model is therefore
{name}`TauCeti.BottChainData.circleMappingTorus` for the trivial monodromy $`u = 1`: on each circle
one vertex and one edge, with zero cellular boundary, and the Bott differential vanishes. Its
homology is computed in
{module}`TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic`: $`H_0 = R`,
$`H_1 = R^2` and $`H_2 = R`.

This file identifies these groups with the homology of the torus, generator by generator.

*The exterior algebra.* Let $`M` be a module with an ordered basis $`(b_0, b_1)`, where $`b_0`
stands for the $`\theta` direction and $`b_1` for the $`\varphi` direction. Then the homology of the
model in degree $`k` is $`\bigwedge^k M`
({forward}`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne`):

* in degree $`0`, the vertex of $`C_0` goes to $`1 \in \bigwedge^0 M = R`;
* in degree $`1`, the edge of $`C_0`, which is the circle $`C_0` itself, goes to $`b_1`, and the
  vertex of $`C_1`, whose unstable interval closes up to the $`\theta` circle through it, goes to
  $`b_0`
  ({forward}`TauCeti.BottChainData.oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one`);
* in degree $`2`, the edge of $`C_1` goes to $`b_0 \land b_1`
  ({forward}`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne_two`). The
  negative line is placed to the left of the chain on $`C_1`, so the orientation is the product
  orientation $`d\theta \wedge d\varphi`;
* in degrees $`k \ge 3` both sides vanish.

*The torus.* A torus is a quotient $`E / L` of a two-dimensional real vector space by a full
lattice, for instance $`\mathbb{R}^2 / (2\pi\mathbb{Z})^2` with angular coordinates
$`(\theta, \varphi)`. Its integral homology is $`\bigwedge^k L`
({name}`Submodule.orbitRelQuotientHomologyEquiv`): $`H_1(E / L; \mathbb{Z}) = L`, with a lattice
vector corresponding to the class of the straight loop it spans, and
$`H_2(E / L; \mathbb{Z}) = \bigwedge^2 L`, with $`l_0 \land l_1` the Pontryagin product of the two
loop classes. For an ordered basis $`(b_0, b_1)` of $`L` the two identifications give an isomorphism
({forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne`)

$`H_k(\text{Bott model}; \mathbb{Z}) \simeq H_k(E / L; \mathbb{Z})` for every $`k`.

It sends the vertex of $`C_1` to the loop class of $`b_0` and the edge of $`C_0` to that of $`b_1`
({forward (full := TauCeti.BottChainData.coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one)}`coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one`),
and the edge of $`C_1` to the Pontryagin product of the loop classes of $`b_0` and $`b_1`, the
fundamental class of the torus in the orientation of the basis
({forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two`). Changing the
basis multiplies the comparison in degree $`2` by the determinant of the change of basis, $`\pm1`
({forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul`):
reversing the orientation, for instance exchanging $`\theta` and $`\varphi`, reverses the sign of
the fundamental class.

These isomorphisms are defined through the computations of both sides; they are not induced by a
chain map from the Bott model to singular chains. The geometric description of the generators by
the unstable manifolds of the critical circles is the motivation for the choice of the bases.

## Main definitions

* {forward}`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne`: the homology of
  the torus model is the exterior algebra on a module with an ordered basis of two elements.
* {forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne`: its comparison with
  the integral singular homology of a two-dimensional torus $`E / L`.

## Main results

* {forward}`TauCeti.BottChainData.zeroEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_zero`,
  {forward}`TauCeti.BottChainData.oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one`,
  {forward}`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne_two`: the images
  of the classes of cycles in degrees $`0`, $`1` and $`2`.
* {forward (full := TauCeti.BottChainData.coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one)}`coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one`,
  {forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two`: the images in the
  homology of the torus in degrees $`1` and $`2`.
* {forward}`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul`: the
  dependence of the degree-$`2` comparison on the orientation of the basis.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex with coefficients in the
  orientation lines of the negative normal bundles) and §6.2.5 (its homology).
* A. Hatcher, _Algebraic Topology_, Section 3.C (the Pontryagin ring of a torus).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace TauCeti

namespace BottChainData

/-! ### The exterior algebra -/

section ExteriorPower

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  (b : Module.Basis (Fin 2) R M)

/-- *The homology of the torus model is the exterior algebra.* For a module {lean}`M` with an
ordered basis $`(b_0, b_1)`, the homology in degree {lean}`k` of the Bott model of $`\cos \theta` on
the torus, the model {name}`TauCeti.BottChainData.circleMappingTorus` with trivial monodromy, is
$`\bigwedge^k M`. In degree $`0` the vertex of $`C_0` goes to $`1`; in degree $`1` the vertex of
$`C_1` goes to $`b_0` and the edge of $`C_0` to $`b_1`; in degree $`2` the edge of $`C_1` goes to
$`b_0 \land b_1`; above degree $`2` both sides vanish. -/
noncomputable def circleMappingTorusHomologyEquivExteriorPowerOne :
    (k : ℕ) → (circleMappingTorusComplex R 1).homology k ≃ₗ[R] ⋀[R]^k M
  | 0 => circleMappingTorusHomologyZeroEquiv R 1 ≪≫ₗ (exteriorPower.zeroEquiv R M).symm
  | 1 => circleMappingTorusHomologyOneEquivOne R ≪≫ₗ LinearEquiv.prodComm R R R ≪≫ₗ
      (LinearEquiv.finTwoArrow R R).symm ≪≫ₗ b.equivFun.symm ≪≫ₗ
        (exteriorPower.oneEquiv R M).symm
  | 2 => circleMappingTorusHomologyTwoEquivOne R ≪≫ₗ b.exteriorPowerTopEquiv.symm
  | n + 3 =>
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_circleMappingTorusComplex
      (R := R) (u := 1) (k := ((n + 3 : ℕ) : ℤ)) (by omega) (by omega) (by omega))
    have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt ⇑b b.span_eq (n + 3)
      (by simp)
    LinearEquiv.ofSubsingleton _ _

/-- In degree $`0`, the class of a cycle goes to its coefficient on the vertex of $`C_0`, read in
$`\bigwedge^0 M = R`. -/
theorem zeroEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_zero
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 0 (-1)).hom) :
    exteriorPower.zeroEquiv R M (circleMappingTorusHomologyEquivExteriorPowerOne b 0
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z)) =
      circleMappingTorusDegreeZeroEquiv 1 z := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact circleMappingTorusHomologyZeroEquiv_moduleCatKerHomologyClass 1 z

/-- In degree $`1`, the class of a cycle goes to its coefficient on the vertex of $`C_1` times
$`b_0` plus its coefficient on the edge of $`C_0` times $`b_1`, read in $`\bigwedge^1 M = M`. -/
theorem oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 1 0).hom) :
    exteriorPower.oneEquiv R M (circleMappingTorusHomologyEquivExteriorPowerOne b 1
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z)) =
      (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex R 1).X 1)).2 • b 0 +
        (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex R 1).X 1)).1 • b 1 := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, LinearEquiv.finTwoArrow]

/-- In degree $`2`, the class of a cycle goes to its coefficient on the edge of $`C_1` times
$`b_0 \land b_1`. -/
theorem circleMappingTorusHomologyEquivExteriorPowerOne_two
    (z : LinearMap.ker ((circleMappingTorusComplex R 1).d 2 1).hom) :
    circleMappingTorusHomologyEquivExteriorPowerOne b 2
        ((circleMappingTorusComplex R 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeTwoEquiv 1 (z : (circleMappingTorusComplex R 1).X 2) •
        exteriorPower.ιMulti R 2 ⇑b := by
  rw [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyTwoEquivOne_moduleCatKerHomologyClass,
    Module.Basis.exteriorPowerTopEquiv_symm_apply]

/-- *The orientation of the basis.* The identifications in degree $`2` for two ordered bases
{lean}`b` and {lean}`b'` differ by the determinant of {lean}`b'` against {lean}`b`. -/
theorem circleMappingTorusHomologyEquivExteriorPowerOne_two_eq_det_smul
    (b' : Module.Basis (Fin 2) R M) (x : (circleMappingTorusComplex R 1).homology 2) :
    circleMappingTorusHomologyEquivExteriorPowerOne b' 2 x =
      b.det b' • circleMappingTorusHomologyEquivExteriorPowerOne b 2 x := by
  simp only [circleMappingTorusHomologyEquivExteriorPowerOne, LinearEquiv.trans_apply,
    Module.Basis.exteriorPowerTopEquiv_symm_apply, b.exteriorPower_ιMulti_eq_det_smul ⇑b',
    smul_comm (b.det b')]

end ExteriorPower

/-! ### The singular homology of the torus -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

/-- *The torus model has the integral homology of the torus.* For a full lattice {lean}`L` with an
ordered basis $`(b_0, b_1)` in a real vector space {lean}`E`, necessarily of dimension two, the
homology in degree {lean}`k` of the Bott model of $`\cos \theta` on the torus is isomorphic to the
singular homology $`H_k(E / L; \mathbb{Z})`, through the exterior powers $`\bigwedge^k L`
({name}`TauCeti.BottChainData.circleMappingTorusHomologyEquivExteriorPowerOne` and
{name}`Submodule.orbitRelQuotientHomologyEquiv`). The vertex of $`C_1` goes to the loop class of
$`b_0`, the edge of $`C_0` to that of $`b_1`, and the edge of $`C_1` to their Pontryagin product,
the fundamental class of the torus in the orientation of the basis. The isomorphisms are not induced
by chain maps between the model and singular chains. -/
noncomputable def circleMappingTorusSingularHomologyEquivOne (k : ℕ) :
    (circleMappingTorusComplex ℤ 1).homology k ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology k :=
  circleMappingTorusHomologyEquivExteriorPowerOne b k ≪≫ₗ (L.orbitRelQuotientHomologyEquiv k).symm

/-- The comparison with the homology of the torus is the identification with the exterior algebra
on the lattice, followed by {name}`Submodule.orbitRelQuotientHomologyEquiv`. -/
@[simp]
theorem orbitRelQuotientHomologyEquiv_circleMappingTorusSingularHomologyEquivOne (k : ℕ)
    (x : (circleMappingTorusComplex ℤ 1).homology k) :
    L.orbitRelQuotientHomologyEquiv k (circleMappingTorusSingularHomologyEquivOne b k x) =
      circleMappingTorusHomologyEquivExteriorPowerOne b k x := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- *The first homology.* Under the identification of $`H_1(E / L; \mathbb{Z})` with the lattice,
the class of a cycle of the model goes to its coefficient on the vertex of $`C_1` times $`b_0` plus
its coefficient on the edge of $`C_0` times $`b_1`. -/
theorem coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one
    (z : LinearMap.ker ((circleMappingTorusComplex ℤ 1).d 1 0).hom) :
    (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (circleMappingTorusSingularHomologyEquivOne b 1
          ((circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass (by simp) z)) : E) =
      (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 1)).2 •
          (b 0 : E) +
        (circleMappingTorusDegreeOneEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 1)).1 •
          (b 1 : E) := by
  rw [← Submodule.coe_oneEquiv_orbitRelQuotientHomologyEquiv,
    orbitRelQuotientHomologyEquiv_circleMappingTorusSingularHomologyEquivOne,
    oneEquiv_circleMappingTorusHomologyEquivExteriorPowerOne_one]
  simp

/-- *The fundamental class.* The class of a cycle of total degree $`2` of the model goes to its
coefficient on the edge of $`C_1` times the class corresponding to $`b_0 \land b_1`, which is the
Pontryagin product of the loop classes of $`b_0` and $`b_1`
({name}`Submodule.orbitRelQuotientHomologyEquiv_symm_ιMulti`). -/
theorem circleMappingTorusSingularHomologyEquivOne_two
    (z : LinearMap.ker ((circleMappingTorusComplex ℤ 1).d 2 1).hom) :
    circleMappingTorusSingularHomologyEquivOne b 2
        ((circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass (by simp) z) =
      circleMappingTorusDegreeTwoEquiv 1 (z : (circleMappingTorusComplex ℤ 1).X 2) •
        (L.orbitRelQuotientHomologyEquiv 2).symm (exteriorPower.ιMulti ℤ 2 ⇑b) := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyEquivExteriorPowerOne_two, LinearEquiv.map_smul]
  -- the action of `ℤ` from the module structure of homology is the integer multiple
  exact Int.cast_smul_eq_zsmul ℤ _ _

/-- *The orientation of the fundamental class.* The comparisons in degree $`2` for two ordered bases
{lean}`b` and {lean}`b'` of the lattice differ by the determinant of {lean}`b'` against {lean}`b`,
which is $`\pm1`: reversing the orientation of the basis reverses the sign of the image of the edge
of $`C_1`. -/
theorem circleMappingTorusSingularHomologyEquivOne_two_eq_det_smul
    (b' : Module.Basis (Fin 2) ℤ L) (x : (circleMappingTorusComplex ℤ 1).homology 2) :
    circleMappingTorusSingularHomologyEquivOne b' 2 x =
      b.det b' • circleMappingTorusSingularHomologyEquivOne b 2 x := by
  rw [circleMappingTorusSingularHomologyEquivOne, LinearEquiv.trans_apply,
    circleMappingTorusHomologyEquivExteriorPowerOne_two_eq_det_smul b, LinearEquiv.map_smul]
  -- the action of `ℤ` from the module structure of homology is the integer multiple
  exact Int.cast_smul_eq_zsmul ℤ _ _

end Torus

end BottChainData

end TauCeti
