/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# The homotopy from the Atiyah–Hitchin–Singer operator to $`\delta_{\omega}` is elliptic

On an oriented Riemannian four-manifold $`(M, g, o)` with a compatible almost complex structure
$`J`, the operators $`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`
({name}`TauCeti.SeibergWitten.deformationHomotopy`) of the linear homotopy from the
Atiyah–Hitchin–Singer operator $`\delta_0` to its complex-linear part $`\delta_{\omega}` all have
the commutator of $`\delta_0` with functions
({forward}`TauCeti.SeibergWitten.hasAsdDeformationCommutator_deformationHomotopy`, from
{name}`TauCeti.SeibergWitten.deformationHomotopy_commutator_eq`). Read on sections as maps
$`\Gamma(\Lambda^1(T)\cdot M) \to \Gamma(\Lambda^0(T)\cdot M \oplus \Lambda^+)`
({forward}`TauCeti.SeibergWitten.deformationHomotopySection`), they are therefore first-order
elliptic operators, and $`\delta_t - \delta_0` has order zero. So the straight path from
$`\delta_{\omega}` to $`\delta_0` is a path of elliptic operators differing by bundle maps, which is
what the Fredholm theory of that path on a closed manifold starts from.

Taubes's almost complex structure $`J'` of $`\Lambda^0(T)\cdot M \oplus \Lambda^+`, read on sections
({forward}`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`), commutes with
multiplication by smooth functions, so it is a bundle map, and the endpoint $`\delta_{\omega}`
intertwines it with the structure $`J_1` of one-forms
({forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopySection_one`).

## Main definitions

* {forward}`TauCeti.SeibergWitten.deformationHomotopySection`: $`\delta_t` on sections.
* {forward}`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure`: $`J'` on sections.

## Main results

* {forward}`TauCeti.SeibergWitten.isSectionElliptic_deformationHomotopySection`: every $`\delta_t`
  is elliptic.
* {forward}`TauCeti.SeibergWitten.deformationHomotopySection_sub_mem_differentialOperators_zero`:
  $`\delta_t - \delta_0` has order zero.
* {forward}`TauCeti.SeibergWitten.deformationTargetSectionComplexStructure_mem_differentialOperators_zero`:
  $`J'` on sections is a bundle map.
* {forward}`TauCeti.SeibergWitten.isComplexLinearMap_deformationHomotopySection_one`:
  $`\delta_{\omega}` on sections is complex linear for $`J_1` and $`J'`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Module exteriorPower
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure I M) (hJo : J.IsCompatibleOrientation o)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

namespace SeibergWitten

/-- Every operator $`\delta_t` of the homotopy from $`\delta_0` to $`\delta_{\omega}` has the
commutator of $`\delta_0`. -/
theorem hasAsdDeformationCommutator_deformationHomotopy (t : ℝ) :
    HasAsdDeformationCommutator (deformationHomotopy o J hJo t) :=
  deformationHomotopy_commutator_eq o J hJo t

/-- *The linear deformation homotopy on sections*,
$`\delta_t = (1 - t) \delta_0 + t \delta_{\omega}`, from the Atiyah–Hitchin–Singer operator
$`\delta_0` ($`t = 0`) to Taubes's complex-linear operator $`\delta_{\omega}` ($`t = 1`) of a
compatible almost complex structure {lean}`J`. -/
def deformationHomotopySection (t : ℝ) :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      DeformationTargetSection o :=
  deformationOperatorSection o (deformationHomotopy o J hJo t)

/-- $`\delta_t` on sections is $`\delta_t` of the corresponding smooth forms. -/
@[simp]
theorem deformationHomotopySection_apply (t : ℝ)
    (s : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯) :
    deformationHomotopySection o J hJo t s =
      deformationTargetSectionEquiv o
        (deformationHomotopy o J hJo t (SmoothBundleForm.ofContMDiffSection s)) :=
  deformationOperatorSection_apply o _ s

/-- The homotopy starts at $`\delta_0`. -/
@[simp]
theorem deformationHomotopySection_zero :
    deformationHomotopySection o J hJo 0 = asdDeformationSection o :=
  LinearMap.ext fun s ↦ by simp

/-- The homotopy ends at Taubes's complex-linear operator $`\delta_{\omega}`. -/
@[simp]
theorem deformationHomotopySection_one :
    deformationHomotopySection o J hJo 1 =
      deformationOperatorSection o (complexDeformationOperator o J hJo) := by
  rw [deformationHomotopySection, deformationHomotopy_one]

/-- Every $`\delta_t` is a differential operator of order at most one. -/
theorem deformationHomotopySection_mem_differentialOperators_one (t : ℝ) :
    deformationHomotopySection o J hJo t ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      (DeformationTargetSection o) 1 :=
  deformationOperatorSection_mem_differentialOperators_one
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-- *$`\delta_t - \delta_0` has order zero*: it commutes with multiplication by smooth functions, so
$`\delta_t` is $`\delta_0` perturbed by a bundle map. -/
theorem deformationHomotopySection_sub_mem_differentialOperators_zero (t : ℝ) :
    deformationHomotopySection o J hJo t - asdDeformationSection o ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
        (DeformationTargetSection o) 0 :=
  deformationOperatorSection_sub_asdDeformationSection_mem_differentialOperators_zero
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-- *Every operator $`\delta_t` of the homotopy from $`\delta_0` to $`\delta_{\omega}` is elliptic.*
-/
theorem isSectionElliptic_deformationHomotopySection [T2Space M] (t : ℝ) :
    IsSectionElliptic
      ⟨deformationHomotopySection o J hJo t,
        deformationHomotopySection_mem_differentialOperators_one o J hJo t⟩ :=
  isSectionElliptic_deformationOperatorSection
    (hasAsdDeformationCommutator_deformationHomotopy o J hJo t)

/-! ### Taubes's complex structure on sections -/

/-- *Taubes's almost complex structure $`J'` on smooth sections* of
$`\Lambda^0(T)\cdot M \oplus \Lambda^+`
({name}`TauCeti.SeibergWitten.deformationTargetComplexStructure`). -/
def deformationTargetSectionComplexStructure :
    AlmostComplexStructure (DeformationTargetSection o) :=
  (deformationTargetComplexStructure o J hJo).transport (deformationTargetSectionEquiv o)

/-- $`J'` on sections acts at every point {lean}`x` by {name}`deformationComplexStructure` of $`J_x`
on $`\mathbb{R} \times \Lambda^2`. -/
theorem deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply
    (q : DeformationTargetSection o) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     deformationTargetFiberEval o x (deformationTargetSectionComplexStructure o J hJo q x) =
      deformationComplexStructure (J.almostComplexStructureAt x)
        (deformationTargetFiberEval o x (q x))) := by
  obtain ⟨p, rfl⟩ := (deformationTargetSectionEquiv o).surjective q
  simpa [deformationTargetSectionComplexStructure] using
    deformationTargetComplexStructure_apply_eq o J hJo p x

/-- $`J'` on sections commutes with multiplication by smooth functions: it is a bundle map. -/
theorem deformationTargetSectionComplexStructure_smul (f : C^∞⟮I, M; ℝ⟯)
    (q : DeformationTargetSection o) :
    deformationTargetSectionComplexStructure o J hJo (f • q) =
      f • deformationTargetSectionComplexStructure o J hJo q := by
  ext1 x
  apply deformationTargetFiberEval_injective o x
  rw [deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, map_smul, map_smul, map_smul,
    deformationTargetFiberEval_deformationTargetSectionComplexStructure_apply]

/-- $`J'` on sections is a differential operator of order $`0`, a bundle map. -/
theorem deformationTargetSectionComplexStructure_mem_differentialOperators_zero :
    (deformationTargetSectionComplexStructure o J hJo).toLinearMap ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ (DeformationTargetSection o)
        (DeformationTargetSection o) 0 :=
  mem_differentialOperators_zero_iff.2 (deformationTargetSectionComplexStructure_smul o J hJo)

/-- *$`\delta_{\omega}` on sections is complex linear* for the almost complex structures $`J_1` of
one-forms and $`J'` of $`\Lambda^0(T)\cdot M \oplus \Lambda^+`. -/
theorem isComplexLinearMap_deformationHomotopySection_one :
    IsComplexLinearMap J.covectorSectionComplexStructure
      (deformationTargetSectionComplexStructure o J hJo)
      (deformationHomotopySection o J hJo 1) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun u ↦ ?_
  have h := (isComplexLinearMap_iff_apply _ _ _).1
    (isComplexLinearMap_complexDeformationOperator o J hJo)
    ((SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 1).symm u)
  simpa [deformationOperatorSection_apply, J.covectorSectionComplexStructure_apply,
    deformationTargetSectionComplexStructure] using congrArg (deformationTargetSectionEquiv o) h

end SeibergWitten

end TauCeti
