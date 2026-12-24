/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm.Analytic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Subscheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The uniformisation of $`Y_1(N)` is holomorphic

For $`N \ge 4`, sending $`z \in \mathbb{H}` to the point $`u_1(z) = (E_z, 1 / N)` of the fine moduli
scheme $`Y_1(N)`, where $`E_z = \mathbb{C} / (\mathbb{Z} z + \mathbb{Z})`, induces a bijection
$`\Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})`
({name}`TauCeti.gamma1QuotientEquivYOnePoints`). This file proves that $`u_1` is holomorphic: read
on $`\mathbb{C}` through {name}`UpperHalfPlane.ofComplex`, it is an analytic family of complex
points of $`Y_1(N)` at every point of $`\mathbb{H}`, so every regular function on an open
neighbourhood of $`u_1(z)` has holomorphic values along it near $`z`
({name}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`).

The scheme $`Y_1(N)` is a locally closed subscheme of the plane
$`\operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]` of elliptic Tate normal forms, so it suffices
that its coordinates are holomorphic along $`u_1`
({name}`TauCeti.SchemePointTopology.isAnalyticFamilyAt_map_iff`). The coordinates $`A` and $`B` of
$`u_1(z)` are the Tate normal form coefficients $`(a(z), b(z))` of $`(E_z, 1 / N)`. They are
rational functions of $`g_2`, $`g_3` and the division values $`\mathcal{P}(1 / N)` and
$`\mathcal{P}'(1 / N)` of the lattice $`\mathbb{Z} z + \mathbb{Z}`, hence holomorphic
({name}`UpperHalfPlane.mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve`). Every
element of $`\mathbb{Z}[A, B][\Delta^{-1}]` is a polynomial in $`A` and $`B` divided by a power of
the discriminant, which does not vanish, so its values are holomorphic too
({name}`WeierstrassCurve.UniversalTate.analyticAt_lift`).

Consequently a regular function on $`Y_1(N)` pulls back along $`u_1` to a holomorphic function on
$`\mathbb{H}`, which is $`\Gamma_1(N)`-invariant since $`u_1` factors through
$`\Gamma_1(N) \backslash \mathbb{H}`, and $`u_1` is continuous for the topology of
$`Y_1(N)(\mathbb{C})` defined by the values of regular functions. The charts of
$`Y_1(N)(\mathbb{C})` and the inverse of $`u_1` are not constructed here.

## Main results

* {forward}`TauCeti.isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints`: $`u_1` is holomorphic at
  every point of $`\mathbb{H}`.
* {forward}`TauCeti.mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints` and
  {forward}`TauCeti.mdifferentiable_sectionValue_gamma1QuotientEquivYOnePoints`: regular functions
  on $`Y_1(N)` pull back along $`u_1` to holomorphic functions on $`\mathbb{H}`.
* {forward}`TauCeti.continuous_gamma1QuotientEquivYOnePoints`: $`u_1` is continuous for the topology
  of complex points defined by the values of regular functions.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 7.7.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Manifold

namespace TauCeti

open SchemePointTopology AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable (N : ℕ)

/-- *The uniformisation of $`Y_1(N)` is holomorphic.* For $`N \ge 4`, the family of complex points
$`u_1(z) = (E_z, 1 / N)` of $`Y_1(N)`, read on $`\mathbb{C}` through
{name}`UpperHalfPlane.ofComplex`, is analytic at every point of $`\mathbb{H}`: every regular
function on an open neighbourhood of $`u_1(z)` has holomorphic values along it near {lean}`z`. Here
$`Y_1(N)` is a scheme over $`\mathbb{Z}` through
$`\operatorname{Spec} \mathbb{Z}[A, B][\Delta^{-1}]`. -/
theorem isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) (z : ℍ) :
    IsAnalyticFamilyAt (f := yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))
      (fun w : ℂ ↦ ⟨gamma1QuotientEquivYOnePoints N hN ⟦ofComplex w⟧,
        specZIsTerminal.hom_ext _ _⟩) (z : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have hc (y : ℍ) := PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN y)
  rw [← isAnalyticFamilyAt_map_iff (yOneι N) rfl]
  -- the image in `Spec ℤ[A, B][Δ⁻¹]` is the family of classifying homomorphisms
  have key (w : ℂ) : SchemePointTopology.map (yOneι N) rfl
      (⟨gamma1QuotientEquivYOnePoints N hN ⟦ofComplex w⟧, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) =
      Spec.homEquivAlgHom.symm
        { liftULift (hc (ofComplex w)) with commutes' := fun r ↦ by simp } :=
    Subtype.ext (by
      rw [map_val, Spec.homEquivAlgHom_symm_apply_val, gamma1QuotientEquivYOnePoints_mk_comp_yOneι])
  simp only [key]
  refine isAnalyticFamilyAt_homEquivAlgHom_symm_iff.2 fun x ↦ ?_
  simpa only [AlgHom.coe_mk, liftULift_apply] using analyticAt_lift
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve z.im_pos)
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      mdifferentiable_snd_tateNormalFormCoeffs_pointedWeierstrassCurve z.im_pos)
    (fun w ↦ hc (ofComplex w)) x.down

/-- *Regular functions pull back to holomorphic functions.* If {lean}`s` is a regular function on an
open {lean}`U` of $`Y_1(N)` containing $`u_1(z)`, then $`z' \mapsto s(u_1(z'))` is holomorphic at
{lean}`z`. -/
theorem mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) {z : ℍ}
    {U : (yOne.{0} N).Opens} (hz : gamma1QuotientEquivYOnePoints N hN ⟦z⟧ (closedPoint ℂ) ∈ U)
    (s : Γ(yOne.{0} N, U)) :
    MDiffAt (fun z' ↦ (gamma1QuotientEquivYOnePoints N hN ⟦z'⟧).sectionValue s) z := by
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine (isAnalyticFamilyAt_iff.1
    (isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z) U ?_ s).differentiableAt
  simpa only [ofComplex_apply] using hz

/-- *Regular functions on $`Y_1(N)` are holomorphic functions on $`\mathbb{H}`.* For $`N \ge 4`, a
regular function {lean}`s` on $`Y_1(N)` pulls back along the uniformisation to the holomorphic
function $`z \mapsto s(u_1(z))` on $`\mathbb{H}`, which is $`\Gamma_1(N)`-invariant. -/
theorem mdifferentiable_sectionValue_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N)
    (s : Γ(yOne.{0} N, ⊤)) :
    MDiff fun z ↦ (gamma1QuotientEquivYOnePoints N hN ⟦z⟧).sectionValue s :=
  fun _ ↦ mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints N hN trivial s

open scoped SchemePointTopology in
/-- *The uniformisation of $`Y_1(N)` is continuous.* For $`N \ge 4`, the bijection
$`\Gamma_1(N) \backslash \mathbb{H} \simeq Y_1(N)(\mathbb{C})` is continuous for the topology of
complex points defined by the values of regular functions
({name}`TauCeti.SchemePointTopology.topology`). -/
theorem continuous_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) :
    Continuous fun q : MulAction.orbitRel.Quotient (Gamma1 N) ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  have h : Continuous fun z : ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN ⟦z⟧, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :=
    continuous_iff_continuousAt.2 fun z ↦ by
      simpa only [Function.comp_def, ofComplex_apply] using
        (isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z).continuousAt.comp
          (x := z) UpperHalfPlane.continuous_coe.continuousAt
  exact isQuotientMap_quotient_mk'.continuous_iff.2 h

end TauCeti
