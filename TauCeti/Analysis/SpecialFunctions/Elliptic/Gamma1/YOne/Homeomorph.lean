/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Holomorphic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniformisation of $`Y_1(N)` is a homeomorphism

For $`N \ge 4`, sending $`z \in \mathbb{H}` to the point $`u_1(z) = (E_z, 1 / N)` of the fine moduli
scheme $`Y_1(N)`, where $`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})`, induces a bijection
$`\Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})`
({name}`TauCeti.gamma1QuotientEquivYOnePoints`), which is continuous for the topology of complex
points ({name}`TauCeti.continuous_gamma1QuotientEquivYOnePoints`). This file shows that it is a
homeomorphism ({forward}`TauCeti.gamma1QuotientHomeomorphYOnePoints`).

It suffices that $`u_1` is proper. The $`j`-invariant of the universal Tate normal form pulls back
to a regular function $`j_Y` on $`Y_1(N)`, whose values are continuous on $`Y_1(N)(\mathbb{C})`, and
$`j_Y(u_1(z)) = j(z)` ({forward}`TauCeti.sectionValue_gamma1QuotientEquivYOnePoints_mk_j`). Indeed
$`u_1(z)` lies over the Tate normal form of $`(E_z, 1 / N)`
({name}`TauCeti.gamma1QuotientEquivYOnePoints_mk_comp_yOneι`), which has the $`j`-invariant of the
Weierstrass model of $`E_z` ({name}`TauCeti.PointedWeierstrassCurve.j_tateNormalForm`), and that is
$`j(z)` ({name}`UpperHalfPlane.weierstrassCurve_j_periodPair`). The modular invariant is proper on
$`\Gamma_1(N) \backslash \mathbb{H}` ({name}`Subgroup.isProperMap_jQuotient`): the identification of
$`\Gamma_1(N) \backslash \mathbb{H}` with the coarse quotient by the image of $`\Gamma_1(N)` in
$`\operatorname{PSL}(2, \mathbb{R})` ({name}`Subgroup.orbitRelQuotientHomeomorphMap`) transfers to
it the properness of $`j` on that quotient, whose compactification is compact. Since
$`Y_1(N)(\mathbb{C})` is Hausdorff, as $`Y_1(N)` is separated, $`u_1` is proper, hence closed.

The holomorphic charts of $`Y_1(N)(\mathbb{C})`, for which $`u_1` is a biholomorphism, are not
constructed here.

## Main definitions

* {forward}`TauCeti.gamma1QuotientHomeomorphYOnePoints`: for $`N \ge 4`, the uniformisation
  $`\Gamma_1(N) \backslash \mathbb{H} \simeq_{t} Y_1(N)(\mathbb{C})` as a homeomorphism.

## Main results

* {forward}`TauCeti.sectionValue_gamma1QuotientEquivYOnePoints_mk_j`: the pullback to $`Y_1(N)` of
  the $`j`-invariant of the universal Tate normal form takes the value $`j(z)` at $`u_1(z)`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.1 and 7.7.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti

open SchemePointTopology AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable (N : ℕ)

/-- *The $`j`-invariant of $`u_1(z)` is $`j(z)`.* For $`N \ge 4`, the pullback to $`Y_1(N)` of the
$`j`-invariant of the universal Tate normal form, a regular function on $`Y_1(N)`, takes the value
$`j(z)` at $`u_1(z) = (E_z, 1 / N)`, the underlying point of
{lean}`TauCeti.gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧`. So the uniformisation identifies the
fibres of the two $`j`-maps. -/
theorem sectionValue_gamma1QuotientEquivYOnePoints_mk_j (hN : 4 ≤ N) (z : ℍ) :
    (gamma1QuotientEquivYOnePoints N hN ⟦z⟧).sectionValue
      ((yOneι N).app ⊤ ((Scheme.ΓSpecIso (.of (ULift.{0} Ring))).inv curveULift.j)) =
      TauCeti.ModularForm.j z := by
  have : NeZero N := ⟨by omega⟩
  have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).1
    (pointedWeierstrassCurve_mem_exactOrder (N := N) z)).1
  have := (⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)⟩ :
      WeierstrassCurve.IsElliptic _)
  -- the value is the `j`-invariant of the Tate normal form of `(E_z, 1 / N)`
  rw [← Scheme.Hom.sectionValue_comp, gamma1QuotientEquivYOnePoints_mk_comp_yOneι,
    Scheme.Hom.sectionValue_specMap, Iso.inv_hom_id_apply, CommRingCat.ofHom_apply,
    ← WeierstrassCurve.map_j]
  simp_rw [map_liftULift]
  -- which is that of the Weierstrass model of `E_z`
  rw [PointedWeierstrassCurve.j_tateNormalForm]
  simp_rw [pointedWeierstrassCurve_curve]
  exact weierstrassCurve_j_periodPair z

/-- The uniformisation of $`Y_1(N)` is a proper map. -/
private theorem isProperMap_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) :
    IsProperMap fun q : orbitRel.Quotient (Gamma1 N) ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  have : NeZero N := ⟨by omega⟩
  refine isProperMap_of_comp_of_t2 (continuous_gamma1QuotientEquivYOnePoints N hN)
    (continuous_iff_continuousAt.2 fun _ ↦ continuousAt_sectionValue
      ((yOneι N).app ⊤ ((Scheme.ΓSpecIso (.of (ULift.{0} Ring))).inv curveULift.j)) (by simp)) ?_
  convert (Gamma1 N).isProperMap_jQuotient using 1
  funext q
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Function.comp_apply, Subgroup.jQuotient_mk]
    exact sectionValue_gamma1QuotientEquivYOnePoints_mk_j N hN z

/-- The uniformisation of $`Y_1(N)` followed by the identification of the morphisms
$`\operatorname{Spec} \mathbb{C} \longrightarrow Y_1(N)` with the complex points of $`Y_1(N)` over
$`\mathbb{Z}`. -/
private theorem coe_gamma1QuotientEquivYOnePoints_trans (hN : 4 ≤ N) :
    ⇑((gamma1QuotientEquivYOnePoints N hN).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ specZIsTerminal.hom_ext _ _).symm) =
      fun q : orbitRel.Quotient (Gamma1 N) ℍ ↦
        (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
          Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  funext q
  rw [Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply]

/-- *The uniformisation of $`Y_1(N)` is a homeomorphism.* For $`N \ge 4`, the bijection
$`u_1 : \Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})`, sending the orbit of $`z` to
the point $`(E_z, 1 / N)`, is a homeomorphism for the topology of complex points
({name}`TauCeti.SchemePointTopology.topology`). Here $`Y_1(N)` is a scheme over $`\mathbb{Z}`
through $`\operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]`. -/
noncomputable def gamma1QuotientHomeomorphYOnePoints (hN : 4 ≤ N) :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ
      Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) :=
  Equiv.toHomeomorphOfContinuousClosed
    ((gamma1QuotientEquivYOnePoints N hN).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ specZIsTerminal.hom_ext _ _).symm)
    (by
      rw [coe_gamma1QuotientEquivYOnePoints_trans]
      exact continuous_gamma1QuotientEquivYOnePoints N hN)
    (by
      rw [coe_gamma1QuotientEquivYOnePoints_trans]
      exact (isProperMap_gamma1QuotientEquivYOnePoints N hN).isClosedMap)

/-- The homeomorphism {name}`TauCeti.gamma1QuotientHomeomorphYOnePoints` is the uniformisation
{name}`TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_apply_val (hN : 4 ≤ N)
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    (gamma1QuotientHomeomorphYOnePoints N hN q).val = gamma1QuotientEquivYOnePoints N hN q := by
  rw [gamma1QuotientHomeomorphYOnePoints, Equiv.toHomeomorphOfContinuousClosed_apply,
    Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply]

/-- The inverse of the homeomorphism {name}`TauCeti.gamma1QuotientHomeomorphYOnePoints` is the
inverse of the uniformisation {name}`TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_symm_apply (hN : 4 ≤ N)
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :
    (gamma1QuotientHomeomorphYOnePoints N hN).symm x =
      (gamma1QuotientEquivYOnePoints N hN).symm x.val := by
  rw [gamma1QuotientHomeomorphYOnePoints, Equiv.toHomeomorphOfContinuousClosed_symm_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subtypeUnivEquiv_apply]

end TauCeti
