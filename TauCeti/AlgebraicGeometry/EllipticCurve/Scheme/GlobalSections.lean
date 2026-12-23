/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Global functions on the projective Weierstrass model

Let $`W` be a Weierstrass curve over a commutative ring $`R`. This file shows that the only global
functions on the projective Weierstrass model $`E = \operatorname{projModel}(W)` are the constants:
the structure morphism $`E \longrightarrow \operatorname{Spec} R` induces an isomorphism
$`R \cong \Gamma(E, \mathcal{O}_E)` ({forward}`WeierstrassCurve.isIso_appTop_projModelOver`). No
hypothesis on $`W` or on $`R` is needed; in particular $`W` need not be elliptic and $`R` need not
be reduced.

The proof restricts a global function $`h` to the *tautological point* $`[x : y : 1]` of $`E`, with
values in the affine coordinate ring $`R[W] = R[x, y] / (W(x, y))`
({name}`WeierstrassCurve.tautologicalPoint`). This gives a function $`g \in R[W]` on the affine
curve. Through the Laurent expansion $`R[W] \to R(\!(z)\!)` at the point at infinity
({name}`WeierstrassCurve.laurentExpansion`), the tautological point becomes the formal point
$`[z : -1 : w(z)]` along the zero section, which has values in the power series ring $`R[\![z]\!]`
({name}`WeierstrassCurve.SpecMap_laurentExpansion_tautologicalPoint`). So the Laurent expansion of
$`g` is the power series obtained by restricting $`h` to the formal point: $`g` has no pole at
infinity, and is therefore a constant. Finally the tautological point restricts to the chart
$`D_+(Z)`, which is scheme-theoretically dense in $`E`, so $`h` is determined by $`g`.

## Main results

* {forward}`WeierstrassCurve.isIso_appTop_projModelOver`: the global functions on the projective
  Weierstrass model are the constants.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], II.5.8 and IV.1.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.1–2.2.
-/

public section

open CategoryTheory AlgebraicGeometry PowerSeries LaurentSeries

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- *The global functions on the projective Weierstrass model are the constants.* The structure
morphism $`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} R` induces an isomorphism
$`\Gamma(\operatorname{Spec} R, \top) \cong \Gamma(\operatorname{projModel}(W), \top)`, for every
Weierstrass curve {lean}`W` over every commutative ring {lean}`R`. -/
instance isIso_appTop_projModelOver : IsIso W.projModelOver.appTop := by
  -- `res h ∈ R[W]` is the restriction of a global function `h` to the tautological point
  let res (h : Γ(W.projModel, ⊤)) : W.toAffine.CoordinateRing :=
    (Scheme.ΓSpecIso _).hom (W.tautologicalPoint.appTop h)
  -- it restricts constants to constants
  have hπ (a : Γ(Spec (.of R), ⊤)) :
      res (W.projModelOver.appTop a) = algebraMap R _ ((Scheme.ΓSpecIso _).hom a) := by
    have := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
      (algebraMap R W.toAffine.CoordinateRing))) a)
    rw [← tautologicalPoint_projModelOver, Scheme.Hom.comp_appTop] at this
    simpa using this
  -- the Laurent expansion of `res h` is the restriction of `h` to the formal point
  have hL (h : Γ(W.projModel, ⊤)) : W.laurentExpansion (res h) =
      HahnSeries.ofPowerSeries ℤ R ((Scheme.ΓSpecIso _).hom (W.projModelFormalPoint.appTop h)) := by
    have hcat : W.tautologicalPoint.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (W.laurentExpansion : W.toAffine.CoordinateRing →+* R⸨X⸩) =
        W.projModelFormalPoint.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
          CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ R) := by
      rw [← Scheme.ΓSpecIso_naturality, ← Scheme.ΓSpecIso_naturality, ← Category.assoc,
        ← Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.Hom.comp_appTop,
        SpecMap_laurentExpansion_tautologicalPoint]
    simpa using congr($hcat h)
  -- a global function is determined by its restriction to the dense chart `D₊(Z)`
  have hres : Function.Injective res := by
    have h2 : Function.Injective (W.chartι 2).appTop := (W.chartι 2).app_injective ⊤
    rw [← W.SpecMap_chartRingTwoEquivCoordinateRing_symm_tautologicalPoint,
      Scheme.Hom.comp_appTop, ConcreteCategory.coe_comp] at h2
    exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective.comp h2.of_comp
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab ↦ ?_, fun h ↦ ?_⟩
  · have := (hπ a).symm.trans ((congrArg res hab).trans (hπ b))
    exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
      (FaithfulSMul.algebraMap_injective R _ this)
  · -- `res h` has no pole at infinity, so it is a constant `β`
    obtain ⟨β, hβ⟩ := W.exists_eq_algebraMap_of_coeff_laurentExpansion_eq_zero_of_neg
      (g := res h) fun m hm ↦ by simp [hL, PowerSeries.coeff_coe, hm]
    exact ⟨(Scheme.ΓSpecIso _).inv β, hres <| by simpa [hπ] using hβ.symm⟩

end WeierstrassCurve
