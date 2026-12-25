/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Conj
public import TauCeti.Analysis.Complex.UpperHalfPlane.RatPSLAction
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotients $`\Gamma_{g,U}\backslash\mathbb{H}` of the $`\operatorname{GL}_2` components

For a subgroup $`U` of $`\operatorname{GL}_2(\mathbb{A}_f)` and
$`g \in \operatorname{GL}_2(\mathbb{A}_f)`, the group
$`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}`
({name}`TauCeti.AdelicExamples.GL2.componentGroup`) acts on the upper half-plane $`\mathbb{H}`
through $`\operatorname{GL}_2(\mathbb{Q})^+ \to \operatorname{PSL}_2(\mathbb{R})`
({name}`TauCeti.ratPosToPSL2R`). Its image in $`\operatorname{PSL}_2(\mathbb{R})` is
{forward_lean}`TauCeti.AdelicExamples.GL2.componentGroupPSL U g`, and the component of the adelic
quotient through $`g` is the coarse quotient $`\Gamma_{g,U}\backslash\mathbb{H}` of $`\mathbb{H}` by
that image.

For $`q \in \operatorname{GL}_2(\mathbb{Q})` with $`\det q > 0` and $`u \in U`,
$`\Gamma_{qgu,U} = q\Gamma_{g,U}q^{-1}` ({name}`TauCeti.AdelicExamples.GL2.componentGroup_mul_mul`),
so the images in $`\operatorname{PSL}_2(\mathbb{R})` are conjugate by the image of $`q`
({forward}`TauCeti.AdelicExamples.GL2.conjAct_smul_componentGroupPSL`). Hence $`z \mapsto q \cdot z`
descends to a homeomorphism
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}`
({forward}`TauCeti.AdelicExamples.GL2.componentQuotientConjHomeomorph`), which is holomorphic in
both directions when $`\Gamma_{g,U}` acts properly discontinuously on $`\mathbb{H}`.

## Main definitions

* {forward_lean}`TauCeti.AdelicExamples.GL2.componentGroupPSL U g`: the image of $`\Gamma_{g,U}` in
  $`\operatorname{PSL}_2(\mathbb{R})`.
* {forward}`TauCeti.AdelicExamples.GL2.componentQuotientConjHomeomorph`: the homeomorphism
  $`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` induced by
  $`z \mapsto q \cdot z`.

## Main results

* {forward}`TauCeti.AdelicExamples.GL2.componentGroupPSL_mono`: $`U' \le U` gives an inclusion of
  images.
* {forward}`TauCeti.AdelicExamples.GL2.conjAct_smul_componentGroupPSL`: the image of
  $`\Gamma_{qgu,U}` in $`\operatorname{PSL}_2(\mathbb{R})` is the conjugate of that of
  $`\Gamma_{g,U}` by the image of $`q`.
* {forward}`TauCeti.AdelicExamples.GL2.componentQuotientConjHomeomorph_mk` and
  {forward}`TauCeti.AdelicExamples.GL2.componentQuotientConjHomeomorph_symm_mk`: the homeomorphism
  and its inverse act on orbits through $`q` and $`q^{-1}`.
* {forward}`TauCeti.AdelicExamples.GL2.mdifferentiable_componentQuotientConjHomeomorph` and
  {forward}`TauCeti.AdelicExamples.GL2.mdifferentiable_componentQuotientConjHomeomorph_symm`: the
  homeomorphism and its inverse are holomorphic when $`\Gamma_{g,U}` acts properly discontinuously.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, Lemma 5.13
  with the remarks after it, pp. 57-58.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction UpperHalfPlane
open scoped MatrixGroups Pointwise Manifold

namespace TauCeti

namespace AdelicExamples.GL2

/-- The image of $`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}` in
$`\operatorname{PSL}_2(\mathbb{R})`, through which it acts on the upper half-plane. -/
def componentGroupPSL (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : Subgroup PSL(2, ℝ) :=
  ((componentGroup U g).subgroupOf (GLPos (Fin 2) ℚ)).map ratPosToPSL2R

/-- The image of $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})` is the image of
$`\Gamma_{g,U}`, viewed in $`\operatorname{GL}_2(\mathbb{Q})^+`, along
$`\operatorname{GL}_2(\mathbb{Q})^+ \to \operatorname{PSL}_2(\mathbb{R})`. -/
theorem componentGroupPSL_def (U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    componentGroupPSL U g = ((componentGroup U g).subgroupOf (GLPos (Fin 2) ℚ)).map ratPosToPSL2R :=
  (rfl)

/-- Membership in the image of $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})`. -/
@[simp]
theorem mem_componentGroupPSL_iff {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} {x : PSL(2, ℝ)} :
    x ∈ componentGroupPSL U g ↔
      ∃ γ : GL(2, ℚ)⁺, (γ : GL (Fin 2) ℚ) ∈ componentGroup U g ∧ ratPosToPSL2R γ = x := by
  simp [componentGroupPSL, Subgroup.mem_map, Subgroup.mem_subgroupOf]

/-- Shrinking {lean}`U` shrinks the image of $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})`.
-/
theorem componentGroupPSL_mono {U U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (h : U' ≤ U)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) : componentGroupPSL U' g ≤ componentGroupPSL U g :=
  Subgroup.map_mono (Subgroup.subgroupOf_mono _ (componentGroup_mono h g))

/-- *The images of $`\Gamma_{qgu,U}` and $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})` are
conjugate by the image of {lean}`q`*, for $`q \in \operatorname{GL}_2(\mathbb{Q})^+` and $`u \in U`.
-/
theorem conjAct_smul_componentGroupPSL {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    ConjAct.toConjAct (ratPosToPSL2R q) • componentGroupPSL U g =
      componentGroupPSL U (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (q : GL (Fin 2) ℚ) * g * u) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ← map_inv,
    ConjAct.ofConjAct_toConjAct, mem_componentGroupPSL_iff, mem_componentGroupPSL_iff,
    componentGroup_mul_mul g (q : GL (Fin 2) ℚ) hu]
  constructor
  · rintro ⟨γ, hγ, hγx⟩
    refine ⟨q * γ * q⁻¹, ⟨γ, hγ, ?_⟩, ?_⟩
    · simp [MulAut.conj_apply]
    · rw [map_mul, map_mul, hγx, map_inv]
      group
  · rintro ⟨γ, ⟨δ, hδ, hδγ⟩, hγx⟩
    refine ⟨q⁻¹ * γ * q, ?_, ?_⟩
    · have hγ : (γ : GL (Fin 2) ℚ) = (q : GL (Fin 2) ℚ) * δ * (q : GL (Fin 2) ℚ)⁻¹ := by
        simpa [MulAut.conj_apply] using hδγ.symm
      simpa [hγ, mul_assoc] using hδ
    · rw [map_mul, map_mul, hγx, map_inv, inv_inv]

/-- *The quotients of conjugate components are homeomorphic.* For
$`q \in \operatorname{GL}_2(\mathbb{Q})^+` and $`u \in U`, $`z \mapsto q \cdot z` descends to a
homeomorphism $`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}`. -/
def componentQuotientConjHomeomorph {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    orbitRel.Quotient (componentGroupPSL U g) ℍ ≃ₜ
      orbitRel.Quotient (componentGroupPSL U (GeneralLinearGroup.map
        (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (q : GL (Fin 2) ℚ) * g * u)) ℍ :=
  Subgroup.quotientConjHomeomorph (conjAct_smul_componentGroupPSL g q hu)

/-- The homeomorphism
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` sends the orbit of
{lean}`z` to the orbit of $`q \cdot z`, for the action of the real matrix {lean}`q`. -/
@[simp]
theorem componentQuotientConjHomeomorph_mk {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))}
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) (z : ℍ) :
    componentQuotientConjHomeomorph g q hu (Quotient.mk _ z) =
      Quotient.mk _ (GeneralLinearGroup.map (algebraMap ℚ ℝ) (q : GL (Fin 2) ℚ) • z) := by
  rw [componentQuotientConjHomeomorph, Subgroup.quotientConjHomeomorph_mk, ratPosToPSL2R_smul]

/-- The inverse of the homeomorphism
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` sends the orbit of
{lean}`z` to the orbit of $`q^{-1} \cdot z`, for the action of the real matrix $`q^{-1}`. -/
@[simp]
theorem componentQuotientConjHomeomorph_symm_mk
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    (q : GL(2, ℚ)⁺) {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) (z : ℍ) :
    (componentQuotientConjHomeomorph g q hu).symm (Quotient.mk _ z) =
      Quotient.mk _ (GeneralLinearGroup.map (algebraMap ℚ ℝ) (q : GL (Fin 2) ℚ)⁻¹ • z) := by
  rw [componentQuotientConjHomeomorph, Subgroup.quotientConjHomeomorph_symm,
    Subgroup.quotientConjHomeomorph_mk, ← map_inv, ratPosToPSL2R_smul, Subgroup.coe_inv]

/-- *The homeomorphism
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` is holomorphic*
when $`\Gamma_{g,U}` acts properly discontinuously on $`\mathbb{H}`. Its inverse is induced by
$`q^{-1}` ({name}`TauCeti.AdelicExamples.GL2.componentQuotientConjHomeomorph_symm_mk`). -/
theorem mdifferentiable_componentQuotientConjHomeomorph
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    [ProperlyDiscontinuousSMul (componentGroupPSL U g) ℍ] (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ)
      (conjAct_smul_componentGroupPSL g q hu)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (componentQuotientConjHomeomorph g q hu) :=
  Subgroup.mdifferentiable_quotientConjHomeomorph _

/-- *The inverse of
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` is holomorphic*
when $`\Gamma_{g,U}` acts properly discontinuously on $`\mathbb{H}`; it is induced by
$`z \mapsto q^{-1} \cdot z`. -/
theorem mdifferentiable_componentQuotientConjHomeomorph_symm
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ))
    [ProperlyDiscontinuousSMul (componentGroupPSL U g) ℍ] (q : GL(2, ℚ)⁺)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ U) :
    letI := TauCeti.properlyDiscontinuousSMul_of_conjAct_smul_eq (X := ℍ)
      (conjAct_smul_componentGroupPSL g q hu)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (componentQuotientConjHomeomorph g q hu).symm :=
  Subgroup.mdifferentiable_quotientConjHomeomorph_symm _

end AdelicExamples.GL2

end TauCeti
