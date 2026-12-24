/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex-valued forms as sections of the complexified form bundles

There are two carriers for complex-valued differential $`k`-forms on a real manifold $`M`:

* the smooth sections of the complexified bundle $`\mathbb{C} \otimes \Lambda^k(T)\cdot M`, with
  fibres $`\mathbb{C} \otimes_{\mathbb{R}} \Lambda^k(T_x M)^*`, the complexification of the space of
  continuous alternating $`\mathbb{R}`-linear maps $`(T_x M)^k \to \mathbb{R}`, on which the
  complexification $`d_{\mathbb{C}}(\alpha + i \beta) = d \alpha + i\, d \beta`
  ({name}`ContMDiffSection.complexifyLinearMap`) of the exterior derivative of sections
  ({name}`TauCeti.mextDerivSection`) acts. This is the carrier of the calculus of differential and
  pseudodifferential operators between complex vector bundles;
* the smooth forms {name}`TauCeti.SmoothForm` I M ℂ k with values in $`\mathbb{C}`, with the
  complex-linear exterior derivative {name}`TauCeti.complexMextDerivₗ`. This is the carrier of the
  de Rham complex with complex coefficients ({name}`TauCeti.complexDeRhamComplex`).

This file identifies them: {forward}`TauCeti.complexifiedFormSectionEquiv` is a complex-linear
equivalence sending a section $`\sigma` to the form
$`\operatorname{Re} \sigma + i \operatorname{Im} \sigma`, where $`\operatorname{Re} \sigma` and
$`\operatorname{Im} \sigma` are the real and imaginary parts of $`\sigma`, read as real-valued forms
({forward}`TauCeti.complexifiedFormSectionEquiv_apply`). It is the composite of the identifications
of both carriers with the scalar extension $`\mathbb{C} \otimes_{\mathbb{R}} \Omega^k(M)` of the
real-valued forms ({name}`ContMDiffSection.complexificationEquiv` and
{name}`TauCeti.SmoothForm.complexificationEquiv`). It intertwines the two exterior derivatives
({forward}`TauCeti.complexifiedFormSectionEquiv_complexifyLinearMap_mextDerivSection`), so it
carries the kernel of $`d_{\mathbb{C}}` onto the closed complex-valued forms
({forward}`TauCeti.map_ker_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv`) and
the range of $`d_{\mathbb{C}}` onto the exact ones
({forward}`TauCeti.map_range_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv`).

Hence the cohomology of the complexified de Rham complex of sections is the de Rham cohomology with
complex coefficients $`H^j_{dR}(M; \mathbb{C})` ({name}`TauCeti.complexDeRhamCohomology`), in every
degree:

* {forward}`TauCeti.complexifiedFormSectionCohomologyZeroEquiv`: on functions,
  $`\ker d_{\mathbb{C}} \simeq H^0_{dR}(M; \mathbb{C})`;
* {forward}`TauCeti.complexifiedFormSectionCohomologyEquiv`: the cohomology
  $`\ker d_{\mathbb{C}} / \operatorname{range} d_{\mathbb{C}}` at
  $`\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M` is $`H^{k+1}_{dR}(M; \mathbb{C})`.

Both send (the class of) a section to the class of its form
({forward}`TauCeti.complexifiedFormSectionClass`). Since
$`H^j_{dR}(M; \mathbb{C}) \simeq \mathbb{C} \otimes_{\mathbb{R}} H^j_{dR}(M; \mathbb{R})`
({name}`TauCeti.complexDeRhamCohomology.complexificationEquiv`), the complex dimensions of these
cohomology spaces are the Betti numbers $`\dim H^j_{dR}(M)`, with no compactness, orientation or
metric:

* {forward}`TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_deRhamCohomology`
  in degree $`0`;
* {forward (full := TauCeti.finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology)}`finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology`
  in positive degrees;
* {forward}`TauCeti.finrank_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology`
  in degrees at least the dimension, where every section is killed by $`d_{\mathbb{C}}`
  ({name}`TauCeti.mextDerivSection_eq_zero_of_finrank_le`), so that the cohomology is the quotient
  of all sections by the range of $`d_{\mathbb{C}}`.

On a compact oriented Riemannian manifold modelled on $`\mathbb{R}^n`, this identifies the
cohomology which the Hodge theory of the elliptic complex $`d_{\mathbb{C}}` represents by harmonic
sections
({module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Cohomology`)
with the de Rham cohomology of $`M`.

## References

* R. Bott, L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics 82,
  Springer, 1982, Chapter I.
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (the de Rham complex as an elliptic complex).
-/

public section

noncomputable section

open Bundle ContMDiffSection Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

section Carrier

variable [IsManifold I 1 M]

variable (I M k) in
/-- *Complex-valued forms are the sections of the complexified form bundle.* The complex-linear
equivalence between the smooth sections of $`\mathbb{C} \otimes \Lambda^k(T)\cdot M` and the smooth
complex-valued {lean}`k`-forms sending $`\sigma` to
$`\operatorname{Re} \sigma + i \operatorname{Im} \sigma`
({forward}`TauCeti.complexifiedFormSectionEquiv_apply`). -/
def complexifiedFormSectionEquiv :
    Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯ ≃ₗ[ℂ]
      SmoothForm I M ℂ k :=
  (complexificationEquiv I _ ∞ _).symm ≪≫ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) k).symm.baseChange ℝ ℂ _ _ ≪≫ₗ
    SmoothForm.complexificationEquiv

/-- The form of a section {lean}`σ` of $`\mathbb{C} \otimes \Lambda^k(T)\cdot M` is
$`\operatorname{Re} \sigma + i \operatorname{Im} \sigma`. -/
theorem complexifiedFormSectionEquiv_apply
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M k σ =
      SmoothForm.mapCoeff Complex.ofRealCLM
          (SmoothBundleForm.ofContMDiffSection (realPartLinearMap I _ ∞ _ σ)) +
        Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
          (SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I _ ∞ _ σ)) := by
  simp [complexifiedFormSectionEquiv]

/-- The section of a complex-valued form {lean}`φ` is
$`1 \otimes \operatorname{Re} \varphi + i \otimes \operatorname{Im} \varphi`. -/
theorem complexifiedFormSectionEquiv_symm_apply (φ : SmoothForm I M ℂ k) :
    (complexifiedFormSectionEquiv I M k).symm φ =
      oneTmulLinearMap I _ ∞ _
          (SmoothBundleForm.toContMDiffSection (SmoothForm.mapCoeff Complex.reCLM φ)) +
        ITmulLinearMap I _ ∞ _
          (SmoothBundleForm.toContMDiffSection (SmoothForm.mapCoeff Complex.imCLM φ)) := by
  simp [complexifiedFormSectionEquiv, complexificationEquiv_tmul_eq_smul, I_smul_oneTmulLinearMap]

end Carrier

variable [IsManifold I ∞ M]

/-- *A complex subspace of complex sections read through real and imaginary parts.* If a smooth
section of $`\mathbb{C} \otimes \Lambda^j(T)\cdot M` lies in {lean}`K` exactly when its real and
imaginary parts, read as smooth {lean}`j`-forms, lie in {lean}`H`, then the complex dimension of
{lean}`K` is the real dimension of {lean}`H`. -/
theorem finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection {j : ℕ}
    {K : Submodule ℂ Cₛ^∞⟮I; Complexification (E [⋀^Fin j]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯}
    {H : Submodule ℝ (SmoothForm I M ℝ j)}
    (h : ∀ u, u ∈ K ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I _ ∞ _ u) ∈ H ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I _ ∞ _ u) ∈ H) :
    finrank ℂ K = finrank ℝ H := by
  set e := SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) j
  rw [← e.finrank_map_eq]
  refine finrank_eq_finrank_of_forall_mem_iff fun u ↦ ?_
  rw [h, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

/-- *The identification intertwines the exterior derivatives*: the form of $`d_{\mathbb{C}} \sigma`
is the exterior derivative of the form of {lean}`σ`. -/
@[simp]
theorem complexifiedFormSectionEquiv_complexifyLinearMap_mextDerivSection
    (σ : Cₛ^∞⟮I; Complexification (E [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifiedFormSectionEquiv I M (k + 1) (complexifyLinearMap (mextDerivSection I M k) σ) =
      complexMextDerivₗ I (M := M) k (complexifiedFormSectionEquiv I M k σ) := by
  rw [complexifiedFormSectionEquiv_apply, complexifiedFormSectionEquiv_apply,
    complexifyLinearMap_apply]
  simp [SmoothForm.mextDerivₗ_mapCoeff]

/-- The identification carries the kernel of $`d_{\mathbb{C}}` onto the closed complex-valued forms.
-/
theorem map_ker_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv :
    (LinearMap.ker (complexifyLinearMap (mextDerivSection I M k))).map
        (complexifiedFormSectionEquiv I M k : _ →ₗ[ℂ] SmoothForm I M ℂ k) =
      complexClosedForms I M k := by
  ext φ
  obtain ⟨σ, rfl⟩ := (complexifiedFormSectionEquiv I M k).surjective φ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    mem_complexClosedForms, ← complexMextDerivₗ_apply,
    ← complexifiedFormSectionEquiv_complexifyLinearMap_mextDerivSection,
    LinearEquiv.map_eq_zero_iff]

/-- The identification carries the range of $`d_{\mathbb{C}}` onto the exact complex-valued forms.
-/
theorem map_range_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv :
    (LinearMap.range (complexifyLinearMap (mextDerivSection I M k))).map
        (complexifiedFormSectionEquiv I M (k + 1) : _ →ₗ[ℂ] SmoothForm I M ℂ (k + 1)) =
      complexExactForms I M (k + 1) := by
  rw [complexExactForms_succ, ← LinearMap.range_comp, ← LinearEquiv.range_comp
    (complexifiedFormSectionEquiv I M k) (complexMextDerivₗ I (M := M) k)]
  congr 1
  ext σ : 1
  exact complexifiedFormSectionEquiv_complexifyLinearMap_mextDerivSection σ

/-! ### Cohomology -/

variable (I M k) in
/-- The class in $`H^k_{dR}(M; \mathbb{C})` of the form of a smooth section of
$`\mathbb{C} \otimes \Lambda^k(T)\cdot M` killed by $`d_{\mathbb{C}}`. -/
def complexifiedFormSectionClass :
    LinearMap.ker (complexifyLinearMap (mextDerivSection I M k)) →ₗ[ℂ]
      complexDeRhamCohomology I M k :=
  complexDeRhamCohomology.mk I k ∘ₗ
    ((complexifiedFormSectionEquiv I M k).ofSubmodules _ _
      map_ker_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv).toLinearMap

/-- {name}`TauCeti.complexifiedFormSectionClass` sends a section to the class of its form. -/
theorem complexifiedFormSectionClass_apply
    (h : LinearMap.ker (complexifyLinearMap (mextDerivSection I M k))) :
    complexifiedFormSectionClass I M k h =
      complexDeRhamCohomology.mk I k ⟨complexifiedFormSectionEquiv I M k h,
        map_ker_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv (I := I)
          (M := M) ▸ Submodule.mem_map_of_mem h.property⟩ := by
  rw [complexifiedFormSectionClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact congrArg _ (Subtype.ext (LinearEquiv.ofSubmodules_apply _ _ _))

/-- Every complex de Rham class is the class of the form of a section killed by $`d_{\mathbb{C}}`.
-/
theorem complexifiedFormSectionClass_surjective :
    Function.Surjective (complexifiedFormSectionClass I M k) :=
  (complexDeRhamCohomology.mk_surjective I k).comp (LinearEquiv.surjective _)

/-- A section killed by $`d_{\mathbb{C}}` has zero class exactly when its form is exact. -/
@[simp]
theorem complexifiedFormSectionClass_eq_zero_iff
    (h : LinearMap.ker (complexifyLinearMap (mextDerivSection I M k))) :
    complexifiedFormSectionClass I M k h = 0 ↔
      complexifiedFormSectionEquiv I M k h ∈ complexExactForms I M k := by
  rw [complexifiedFormSectionClass_apply, complexDeRhamCohomology.mk_eq_zero_iff]

/-- On functions, only the zero section killed by $`d_{\mathbb{C}}` has zero class. -/
theorem ker_complexifiedFormSectionClass_zero :
    LinearMap.ker (complexifiedFormSectionClass I M 0) = ⊥ := by
  ext h
  rw [LinearMap.mem_ker, complexifiedFormSectionClass_eq_zero_iff, complexExactForms_zero,
    Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, Submodule.coe_eq_zero, Submodule.mem_bot]

variable (I M) in
/-- *The kernel of $`d_{\mathbb{C}}` on functions is the complex de Rham cohomology in degree $`0`.*
The smooth sections $`h` of $`\mathbb{C} \otimes \Lambda^0(T)\cdot M` with $`d_{\mathbb{C}} h = 0`
correspond complex-linearly to $`H^0_{dR}(M; \mathbb{C})`, a section going to the class of its form
({forward}`TauCeti.complexifiedFormSectionCohomologyZeroEquiv_apply`). -/
def complexifiedFormSectionCohomologyZeroEquiv :
    LinearMap.ker (complexifyLinearMap (mextDerivSection I M 0)) ≃ₗ[ℂ]
      complexDeRhamCohomology I M 0 :=
  LinearEquiv.ofBijective (complexifiedFormSectionClass I M 0)
    ⟨LinearMap.ker_eq_bot.mp ker_complexifiedFormSectionClass_zero,
      complexifiedFormSectionClass_surjective⟩

/-- {name}`TauCeti.complexifiedFormSectionCohomologyZeroEquiv` sends a section to the class of its
form. -/
@[simp]
theorem complexifiedFormSectionCohomologyZeroEquiv_apply
    (h : LinearMap.ker (complexifyLinearMap (mextDerivSection I M 0))) :
    complexifiedFormSectionCohomologyZeroEquiv I M h = complexifiedFormSectionClass I M 0 h :=
  LinearEquiv.ofBijective_apply _ _

/-- The sections killed by $`d_{\mathbb{C}}` with zero class are those in the range of
$`d_{\mathbb{C}}`. -/
theorem ker_complexifiedFormSectionClass :
    LinearMap.ker (complexifiedFormSectionClass I M (k + 1)) =
      (LinearMap.range (complexifyLinearMap (mextDerivSection I M k))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1)))).subtype := by
  ext h
  rw [LinearMap.mem_ker, complexifiedFormSectionClass_eq_zero_iff, Submodule.mem_comap,
    Submodule.subtype_apply,
    ← map_range_complexifyLinearMap_mextDerivSection_complexifiedFormSectionEquiv,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

variable (I M k) in
/-- *The cohomology of the complexified de Rham complex of sections is the complex de Rham
cohomology.* The cohomology $`\ker d_{\mathbb{C}} / \operatorname{range} d_{\mathbb{C}}` at
$`\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M` of the complex of smooth sections is complex-linearly
isomorphic to $`H^{k+1}_{dR}(M; \mathbb{C})`, the class of a section going to the class of its form
({forward}`TauCeti.complexifiedFormSectionCohomologyEquiv_mk`). -/
def complexifiedFormSectionCohomologyEquiv :
    (LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1))) ⧸
        (LinearMap.range (complexifyLinearMap (mextDerivSection I M k))).comap
          (LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1)))).subtype) ≃ₗ[ℂ]
      complexDeRhamCohomology I M (k + 1) :=
  Submodule.quotEquivOfEq _ _ ker_complexifiedFormSectionClass.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ complexifiedFormSectionClass_surjective

/-- {name}`TauCeti.complexifiedFormSectionCohomologyEquiv` sends the class of a section to the class
of its form. -/
@[simp]
theorem complexifiedFormSectionCohomologyEquiv_mk
    (h : LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1)))) :
    complexifiedFormSectionCohomologyEquiv I M k (Submodule.Quotient.mk h) =
      complexifiedFormSectionClass I M (k + 1) h := by
  rw [complexifiedFormSectionCohomologyEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-! ### Betti numbers -/

variable (I M) in
/-- *On functions, the complex dimension of $`\ker d_{\mathbb{C}}` is the Betti number
$`\dim H^0_{dR}(M)`.* -/
theorem finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_deRhamCohomology :
    finrank ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I M 0))) =
      finrank ℝ (deRhamCohomology I M 0) := by
  rw [(complexifiedFormSectionCohomologyZeroEquiv I M).finrank_eq,
    ← (complexDeRhamCohomology.complexificationEquiv I 0).finrank_eq, finrank_baseChange]

variable (I M k) in
/-- *The cohomology of the complexified de Rham complex of sections has the dimension of the de Rham
cohomology.* In every degree $`k + 1`, the cohomology
$`\ker d_{\mathbb{C}} / \operatorname{range} d_{\mathbb{C}}` at
$`\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M` of the complex of smooth sections has complex
dimension the Betti number $`\dim H^{k+1}_{dR}(M)`. -/
theorem
    finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology :
    finrank ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1))) ⧸
        (LinearMap.range (complexifyLinearMap (mextDerivSection I M k))).comap
          (LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1)))).subtype) =
      finrank ℝ (deRhamCohomology I M (k + 1)) := by
  rw [(complexifiedFormSectionCohomologyEquiv I M k).finrank_eq,
    ← (complexDeRhamCohomology.complexificationEquiv I (k + 1)).finrank_eq, finrank_baseChange]

variable (M) in
/-- *In the top degree, the cohomology is the quotient by the exact sections.* On a manifold of
finite dimension at most $`k + 1`, every smooth section of
$`\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M` is killed by $`d_{\mathbb{C}}`, so the cohomology
$`\Gamma(\mathbb{C} \otimes \Lambda^{k+1} T^*M) / \operatorname{range} d_{\mathbb{C}}` has complex
dimension the Betti number $`\dim H^{k+1}_{dR}(M)`. -/
theorem finrank_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology
    [FiniteDimensional ℝ E] (h : finrank ℝ E ≤ k + 1) :
    finrank ℂ
        (Cₛ^∞⟮I; Complexification (E [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ ⧸
          LinearMap.range (complexifyLinearMap (mextDerivSection I M k))) =
      finrank ℝ (deRhamCohomology I M (k + 1)) := by
  have hker : LinearMap.ker (complexifyLinearMap (mextDerivSection I M (k + 1))) = ⊤ := by
    rw [mextDerivSection_eq_zero_of_finrank_le h, map_zero, LinearMap.ker_zero]
  rw [← finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology
    I M k]
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ hker).symm ?_).finrank_eq
  ext σ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_comap,
    Submodule.subtype_apply, LinearEquiv.ofTop_apply]

end TauCeti
