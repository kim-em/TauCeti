/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Fiber
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Arithmetic
public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic maps between the quotients $`\Gamma_{g,U}\backslash\mathbb{H}`

For a compact open subgroup $`U` of $`\operatorname{GL}_2(\mathbb{A}_f)` and
$`g \in \operatorname{GL}_2(\mathbb{A}_f)`, the image
{forward_lean}`TauCeti.AdelicExamples.GL2.componentGroupPSL U g` of
$`\Gamma_{g,U} = \operatorname{GL}_2(\mathbb{Q})^+ \cap gUg^{-1}` in
$`\operatorname{PSL}_2(\mathbb{R})` acts properly discontinuously on $`\mathbb{H}`: it is the image
of the arithmetic group {forward_lean}`TauCeti.AdelicExamples.GL2.componentGroupReal U g`, acting
through the same Möbius transformations ({name}`Function.Surjective.properlyDiscontinuousSMul`). So
$`\Gamma_{g,U}\backslash\mathbb{H}` is a Riemann surface, and the homeomorphism
$`\Gamma_{g,U}\backslash\mathbb{H} \simeq_{t} \Gamma_{qgu,U}\backslash\mathbb{H}` induced by
$`z \mapsto q \cdot z` is a biholomorphism
({name}`TauCeti.AdelicExamples.GL2.mdifferentiable_componentQuotientConjHomeomorph` and
its inverse form
{name}`TauCeti.AdelicExamples.GL2.mdifferentiable_componentQuotientConjHomeomorph_symm`
apply). For compact open $`U' \le U` the map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` induced by $`z \mapsto z`
is holomorphic, surjective and has finite fibres, since $`\Gamma_{g,U'}` has finite index in
$`\Gamma_{g,U}`.

## Main definitions

* {forward}`TauCeti.AdelicExamples.GL2.componentQuotientMap`: for $`U' \le U`, the map
  $`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` sending the orbit of
  $`z` to the orbit of $`z`.

## Main results

* {forward}`TauCeti.AdelicExamples.GL2.properlyDiscontinuousSMul_componentGroupPSL`: for compact
  open $`U`, the image of $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})` acts properly
  discontinuously on $`\mathbb{H}`.
* {forward}`TauCeti.AdelicExamples.GL2.relIndex_componentGroupPSL_ne_zero`: for $`U'` open and $`U`
  compact, the image of $`\Gamma_{g,U'}` has finite index in that of $`\Gamma_{g,U}`.
* {forward}`TauCeti.AdelicExamples.GL2.mdifferentiable_componentQuotientMap`,
  {forward}`TauCeti.AdelicExamples.GL2.componentQuotientMap_surjective` and
  {forward}`TauCeti.AdelicExamples.GL2.finite_fiber_componentQuotientMap`: for $`U'` open, $`U`
  compact and $`U' \le U`, the map
  $`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` is holomorphic,
  surjective and has finite fibres.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, Lemma 5.13
  with the remarks after it, pp. 57-58.
-/

public noncomputable section

open IsDedekindDomain Matrix MulAction UpperHalfPlane
open scoped ContDiff MatrixGroups Manifold

namespace TauCeti

namespace AdelicExamples.GL2

variable {U U' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}

/-- *The image of $`\Gamma_{g,U}` in $`\operatorname{PSL}_2(\mathbb{R})` acts properly
discontinuously on $`\mathbb{H}`* for compact open {lean}`U`: each of its elements acts as an
element of the arithmetic group {lean}`componentGroupReal U g` does. -/
theorem properlyDiscontinuousSMul_componentGroupPSL
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) :
    ProperlyDiscontinuousSMul (componentGroupPSL U g) ℍ := by
  have := properlyDiscontinuousSMul_componentGroupReal (g := g) hU hU'
  have hmem (m : componentGroupReal U g) :
      ∃ γ : GL(2, ℚ)⁺, (γ : GL (Fin 2) ℚ) ∈ componentGroup U g ∧
        GeneralLinearGroup.map (algebraMap ℚ ℝ) (γ : GL (Fin 2) ℚ) = m := by
    obtain ⟨γ, hγ, h⟩ := mem_componentGroupReal_iff.mp m.property
    exact ⟨⟨γ, componentGroup_le_glpos U g hγ⟩, hγ, h⟩
  choose γ hγ hφγ using hmem
  let f : componentGroupReal U g → componentGroupPSL U g := fun m ↦
    ⟨ratPosToPSL2R (γ m), mem_componentGroupPSL_iff.mpr ⟨γ m, hγ m, rfl⟩⟩
  refine Function.Surjective.properlyDiscontinuousSMul (f := f) (fun n ↦ ?_) fun m x ↦ ?_
  · obtain ⟨δ, hδ, hn⟩ := mem_componentGroupPSL_iff.mp n.property
    let m : componentGroupReal U g := ⟨_, map_mem_componentGroupReal_iff.mpr hδ⟩
    have hm : γ m = δ := Subtype.ext
      (GeneralLinearGroup.map_injective (algebraMap ℚ ℝ).injective (hφγ m))
    exact ⟨m, Subtype.ext (by simp only [f, hm, hn])⟩
  · simp only [Subgroup.smul_def, f]
    rw [ratPosToPSL2R_smul, hφγ]

/-- *The image of $`\Gamma_{g,U'}` has finite index in that of $`\Gamma_{g,U}` in
$`\operatorname{PSL}_2(\mathbb{R})`* whenever {lean}`U'` is open and {lean}`U` is compact. -/
theorem relIndex_componentGroupPSL_ne_zero
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (componentGroupPSL U' g).relIndex (componentGroupPSL U g) ≠ 0 := by
  have hfin : ((componentGroup U' g).subgroupOf (GLPos _ _)).IsFiniteRelIndex
      ((componentGroup U g).subgroupOf (GLPos _ _)) :=
    ⟨by rw [Subgroup.relIndex_subgroupOf (componentGroup_le_glpos U g)]
        exact relIndex_componentGroup_ne_zero hU hU' g⟩
  rw [componentGroupPSL_def, componentGroupPSL_def]
  exact (hfin.map ratPosToPSL2R).relIndex_ne_zero

/-- *Change of level on the components.* For $`U' \le U`, the map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` sending the orbit of $`z`
to the orbit of $`z`. -/
def componentQuotientMap (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    orbitRel.Quotient (componentGroupPSL U' g) ℍ → orbitRel.Quotient (componentGroupPSL U g) ℍ :=
  Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (componentGroupPSL_mono h g))

@[simp]
theorem componentQuotientMap_mk (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (z : ℍ) :
    componentQuotientMap h g (Quotient.mk _ z) = Quotient.mk _ z :=
  (rfl)

/-- The change-of-level map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` is surjective. -/
theorem componentQuotientMap_surjective (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Function.Surjective (componentQuotientMap h g) :=
  Setoid.map_of_le_surjective _

/-- The change-of-level map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` is continuous. -/
theorem continuous_componentQuotientMap (h : U' ≤ U) (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Continuous (componentQuotientMap h g) :=
  continuous_map_of_le _

/-- *The change-of-level map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` has finite fibres* for
{lean}`U'` open and {lean}`U` compact, since $`\Gamma_{g,U'}` then has finite index in
$`\Gamma_{g,U}`. -/
theorem finite_fiber_componentQuotientMap
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (h : U' ≤ U)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) (p : orbitRel.Quotient (componentGroupPSL U g) ℍ) :
    Finite {p' // componentQuotientMap h g p' = p} :=
  have : (componentGroupPSL U' g).IsFiniteRelIndex (componentGroupPSL U g) :=
    ⟨relIndex_componentGroupPSL_ne_zero hU hU' g⟩
  finite_fiber_orbitRel_map_of_isFiniteRelIndex (componentGroupPSL_mono h g) p

/-- *The change-of-level map
$`\Gamma_{g,U'}\backslash\mathbb{H} \to \Gamma_{g,U}\backslash\mathbb{H}` is holomorphic* for
{lean}`U'` open, {lean}`U` compact and $`U' \le U`; then both are compact open, so both groups act
properly discontinuously. -/
theorem mdifferentiable_componentQuotientMap
    (hU : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hU' : IsOpen (U' : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (h : U' ≤ U)
    (g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    letI := properlyDiscontinuousSMul_componentGroupPSL (g := g)
      (hU.of_isClosed_subset (U'.isClosed_of_isOpen hU') h) hU'
    letI := properlyDiscontinuousSMul_componentGroupPSL (g := g) hU (U'.isOpen_mono h hU')
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (componentQuotientMap h g) :=
  letI := properlyDiscontinuousSMul_componentGroupPSL (g := g)
    (hU.of_isClosed_subset (U'.isClosed_of_isOpen hU') h) hU'
  letI := properlyDiscontinuousSMul_componentGroupPSL (g := g) hU (U'.isOpen_mono h hU')
  Subgroup.mdifferentiable_orbitRel_map_of_le (componentGroupPSL_mono h g)

end AdelicExamples.GL2

end TauCeti
