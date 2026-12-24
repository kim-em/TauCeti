/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# The jointly analytic Möbius action of $`\operatorname{PSL}(2, \mathbb{k})` on the projective line

Give
$`\operatorname{PSL}(2, \mathbb{k}) = \operatorname{SL}(2, \mathbb{k}) / Z(\operatorname{SL}(2, \mathbb{k}))`,
for $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, its analytic Lie group structure as the quotient of
$`\operatorname{SL}(2, \mathbb{k})` by its finite center
({name}`Subgroup.instLieGroupDiscreteQuotient`). This file proves that the Möbius action of
$`\operatorname{PSL}(2, \mathbb{k})` on the projective line {forward_lean}`OnePoint 𝕜` is jointly
analytic ({forward}`OnePoint.instContMDiffSMulPSL`): the map $`(g, x) \mapsto g \cdot x` is analytic
on $`\operatorname{PSL}(2, \mathbb{k}) \times \operatorname{OnePoint}(\mathbb{k})`, including at
$`\infty`. For $`\mathbb{k} = \mathbb{C}` this is the holomorphic action of the automorphism group
of the Riemann sphere. The proof lifts the action along the projection
$`\operatorname{SL}(2, \mathbb{k}) \to \operatorname{PSL}(2, \mathbb{k})`, a local diffeomorphism,
where it is the action of the general linear group ({name}`OnePoint.instContMDiffSMul`) restricted
along the analytic inclusion
$`\operatorname{SL}(2, \mathbb{k}) \to \operatorname{GL}(2, \mathbb{k})`.

## Main declarations

* {forward}`OnePoint.instContMDiffSMulPSL`: the Möbius action of
  $`\operatorname{PSL}(2, \mathbb{k})` on {forward_lean}`OnePoint 𝕜` is jointly analytic.
* {forward}`OnePoint.instContMDiffSMulPSLReal`: the Möbius action of
  $`\operatorname{PSL}(2, \mathbb{C})` on the Riemann sphere is jointly smooth for the underlying
  real manifolds.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations of the Riemann sphere).
-/

public section

open Matrix
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace OnePoint

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜]

/-- *The Möbius action of $`\operatorname{PSL}(2, \mathbb{k})` on the projective line is jointly
analytic*, for the analytic Lie group structure of $`\operatorname{PSL}(2, \mathbb{k})` as the
quotient of $`\operatorname{SL}(2, \mathbb{k})` by its finite center. For $`\mathbb{k} = \mathbb{C}`
this is the holomorphic action of the automorphism group of the Riemann sphere. -/
instance instContMDiffSMulPSL :
    ContMDiffSMul 𝓘(𝕜, SpecialLinearGroup.Model (Fin 2) 𝕜) 𝓘(𝕜) ω PSL(2, 𝕜) (OnePoint 𝕜) where
  contMDiff_smul := by
    -- Lift the action along the projection `SL(2, 𝕜) → PSL(2, 𝕜)` in the group factor, which
    -- is put second so that `IsLocalDiffeomorph.contMDiff_comp_prodMap_iff` applies.
    have hSL : ContMDiff (𝓘(𝕜).prod 𝓘(𝕜, SpecialLinearGroup.Model (Fin 2) 𝕜)) 𝓘(𝕜) ω
        fun p : OnePoint 𝕜 × SL(2, 𝕜) ↦ SpecialLinearGroup.toGL p.2 • p.1 :=
      ((SpecialLinearGroup.contMDiff_toGL (n := Fin 2) (𝕜 := 𝕜)).comp contMDiff_snd).smul
        contMDiff_fst
    have hPSL : ContMDiff (𝓘(𝕜).prod 𝓘(𝕜, SpecialLinearGroup.Model (Fin 2) 𝕜)) 𝓘(𝕜) ω
        fun p : OnePoint 𝕜 × PSL(2, 𝕜) ↦ p.2 • p.1 :=
      ((Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(𝕜, SpecialLinearGroup.Model (Fin 2) 𝕜))
        (n := ω) (Subgroup.center SL(2, 𝕜))).contMDiff_comp_prodMap_iff
          (g := fun p : OnePoint 𝕜 × PSL(2, 𝕜) ↦ p.2 • p.1) QuotientGroup.mk_surjective le_rfl).1
        (hSL.congr fun p ↦ pslMk_smul p.2 p.1)
    exact hPSL.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- *The Möbius action of $`\operatorname{PSL}(2, \mathbb{C})` on the Riemann sphere is jointly
smooth for the underlying real structures.* The holomorphic action is in particular real-analytic,
for $`\operatorname{PSL}(2, \mathbb{C})` and the Riemann sphere regarded as real manifolds. -/
instance instContMDiffSMulPSLReal {n : WithTop ℕ∞} :
    ContMDiffSMul 𝓘(ℝ, SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) n PSL(2, ℂ) (OnePoint ℂ) where
  contMDiff_smul := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      ((contMDiff_smul (I := 𝓘(ℂ, SpecialLinearGroup.Model (Fin 2) ℂ)) (I' := 𝓘(ℂ)) (n := ω)
        (G := PSL(2, ℂ)) (M := OnePoint ℂ)).restrictScalars ℝ).of_le le_top

end OnePoint
