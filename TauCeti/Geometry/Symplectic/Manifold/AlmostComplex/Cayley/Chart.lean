/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Analysis.Normed.Algebra.CayleyChart
public import TauCeti.Geometry.Symplectic.Cayley.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# Cayley charts of almost complex structures of finite regularity

Let $`J_0` be a $`C^n` almost complex structure on a manifold $`M`. The almost complex structures
$`J` with $`J_0 + J` invertible are parametrized by the sections of $`\operatorname{End}(TM)` that
anticommute with $`J_0`, as in the Cayley chart of linear complex structures: a $`C^n` section
$`\eta` with $`1 + \eta` invertible at every point gives the $`C^n` almost complex structure

$`\operatorname{cayleyParam}_{J_0}(\eta) = (1 + \eta)^{-1} J_0 (1 + \eta)`,

conjugate to $`J_0` at every point ({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam`),
and a $`C^n` almost complex structure $`J` with $`J_0 + J` invertible at every point has the $`C^n`
Cayley coordinate

$`\operatorname{cayleyCoord}_{J_0}(J) = (J_0 - J)(J_0 + J)^{-1}`

({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord`), a section of
$`\operatorname{End}(TM)` anticommuting with $`J_0`. These are the pointwise maps
{name}`TauCeti.cayleyParam` and {name}`TauCeti.cayleyCoord` of the Cayley chart on square roots of
$`-1`, applied fibrewise; the content here is that they preserve the regularity $`C^n` of sections,
for every finite or infinite $`n`, and that they are mutually inverse
({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`). So the $`C^n` almost complex
structures $`J` with $`J_0 + J` everywhere invertible are parametrized by the $`J_0`-antilinear
$`C^n` sections of $`\operatorname{End}(TM)`, the sections $`Y` with $`Y J_0 + J_0 Y = 0` that vary
almost complex structures in transversality arguments. The regularity is read in the trivializations
of the tangent bundle, in which a fibre endomorphism becomes its conjugate by a linear isomorphism;
conjugation commutes with both maps ({name}`TauCeti.map_cayleyParam`,
{name}`TauCeti.map_cayleyCoord`), which are analytic jointly in the base point
({name}`TauCeti.analyticAt_uncurry_cayleyParam`, {name}`TauCeti.analyticAt_uncurry_cayleyCoord`), so
the general criterion {name}`ContMDiffAt.comp₂_hom_bundle` for such fibrewise operations applies.

The chart restricts to tame and to compatible structures. Let $`\sigma` be a nondegenerate smooth
two-form and let $`J_0` be compatible with $`\sigma` at every point. At each point the linear Cayley
transform identifies the $`\sigma`-tame complex structures with the Cayley ball and the
$`\sigma`-compatible ones with the compatible Cayley ball
({name}`TauCeti.SymplecticForm.Compatible.cayleyEquiv`,
{name}`TauCeti.SymplecticForm.Compatible.compatibleCayleyEquiv`), and the Cayley coordinate of a
section is this linear transform at every point
({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayley_almostComplexStructureAt`). Hence:

* $`\operatorname{cayleyParam}_{J_0}(\eta)` is tamed by $`\sigma` exactly where $`\eta` lies in the
  Cayley ball ({forward}`TauCeti.ContMDiffAlmostComplexStructure.tames_cayleyParam_iff`), and is
  compatible with $`\sigma` exactly where $`\eta` lies in the compatible Cayley ball
  ({forward}`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff`);
* every structure tamed by $`\sigma` lies in the domain of the chart
  ({forward}`TauCeti.ContMDiffAlmostComplexStructure.isUnit_add_of_tames`);
* the $`C^n` structures tamed by $`\sigma` correspond to the $`C^n` sections with values in the
  Cayley balls ({forward}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv`), and the $`C^n`
  structures compatible with $`\sigma` to those with values in the compatible Cayley balls
  ({forward}`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyEquiv`).

In the compatible case the coordinate $`\eta` is moreover self-adjoint for the metric
$`g_0 = \sigma(\cdot, J_0 \cdot)`, so the chart of compatible structures is modelled on the sections
that anticommute with $`J_0` and are $`g_0`-self-adjoint.

The charts are bijections preserving the regularity $`C^n`. No topology is put on the spaces of
sections and structures here; for a finite-dimensional model, the charts are homeomorphisms for the
$`C^n` frame topologies
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology")}`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_cayleyEquiv_frameTopology`,
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology")}`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameCayleyEquiv_frameTopology`,
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology")}`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_compatibleCayleyEquiv_frameTopology`,
in {module -checked}`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Topology`).

## Main definitions

* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam`: the structure
  $`(1 + \eta)^{-1} J_0 (1 + \eta)`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord`: the section
  $`(J_0 - J)(J_0 + J)^{-1}`.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`: the Cayley chart, between
  antilinear sections with $`1 + \eta` invertible and structures with $`J_0 + J` invertible.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.tameCayleyEquiv`,
  {forward}`TauCeti.ContMDiffAlmostComplexStructure.compatibleCayleyEquiv`: its restrictions to tame
  and to compatible structures.

## Main results

* {forward}`ContMDiffAt.cayleyParam_hom_bundle`, {forward}`ContMDiffAt.cayleyCoord_hom_bundle`: the
  fibrewise Cayley maps of two $`C^n` families of tangent endomorphisms are $`C^n` where they are
  defined.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_cayleyParam`,
  {forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_cayleyCoord`: the two maps are
  mutually inverse.
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.tames_cayleyParam_iff`,
  {forward}`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff`: tameness and
  compatibility read in the chart.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 3.2 and Appendix B (spaces of almost complex
  structures of finite regularity and their Banach manifold charts).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Section 2.5 (the Cayley transform of linear complex structures).
* J. W. Robbin and D. A. Salamon, _A construction of the Deligne–Mumford orbifold_, J. Eur. Math.
  Soc. *8* (2006), 611–699, §7 (the conjugation chart $`(1 + \eta)^{-1} J_0 (1 + \eta)`).
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

/-! ### Regularity of the fibrewise Cayley maps -/

section Regularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {n : WithTop ℕ∞} {f : P → M}
  {A B : (q : P) → TangentSpace I (f q) →L[ℝ] TangentSpace I (f q)} {q₀ : P}

open TauCeti in
/-- *Regularity of the fibrewise Cayley parametrization.* For two families {lean}`A` and {lean}`B`
of tangent endomorphisms along a map {lean}`f`, both $`C^n` at {lean}`q₀` as sections of
$`\operatorname{End}(TM)`, the family
$`\operatorname{cayleyParam}(A(q), B(q)) = (1 + B(q))^{-1} A(q) (1 + B(q))` is $`C^n` at {lean}`q₀`
when {lean}`1 + B q₀` is invertible. -/
theorem ContMDiffAt.cayleyParam_hom_bundle (hf : ContMDiffAt IP I n f q₀)
    (hA : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (A q)) q₀)
    (hB : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (B q)) q₀)
    (hu : IsUnit (1 + B q₀)) :
    ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q)
        (cayleyParam (A q) (B q))) q₀ :=
  ContMDiffAt.comp₂_hom_bundle (g := Function.uncurry cayleyParam)
    (fun L ↦ (analyticAt_uncurry_cayleyParam (𝕜 := ℝ)
      (by simpa only [map_add, map_one] using hu.map L.conjContinuousAlgEquiv)).contDiffAt)
    (fun _ L a b ↦ map_cayleyParam L.conjContinuousAlgEquiv a b) hf hA hB

open TauCeti in
/-- *Regularity of the fibrewise Cayley coordinate.* For two families {lean}`A` and {lean}`B` of
tangent endomorphisms along a map {lean}`f`, both $`C^n` at {lean}`q₀` as sections of
$`\operatorname{End}(TM)`, the family
$`\operatorname{cayleyCoord}(A(q), B(q)) = (A(q) - B(q))(A(q) + B(q))^{-1}` is $`C^n` at {lean}`q₀`
when {lean}`A q₀ + B q₀` is invertible. -/
theorem ContMDiffAt.cayleyCoord_hom_bundle (hf : ContMDiffAt IP I n f q₀)
    (hA : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (A q)) q₀)
    (hB : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (B q)) q₀)
    (hu : IsUnit (A q₀ + B q₀)) :
    ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q)
        (cayleyCoord (A q) (B q))) q₀ :=
  ContMDiffAt.comp₂_hom_bundle (g := Function.uncurry cayleyCoord)
    (fun L ↦ (analyticAt_uncurry_cayleyCoord (𝕜 := ℝ)
      (by simpa only [map_add] using hu.map L.conjContinuousAlgEquiv)).contDiffAt)
    (fun _ L a b ↦ map_cayleyCoord L.conjContinuousAlgEquiv a b) hf hA hB

end Regularity

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {J₀ J : ContMDiffAlmostComplexStructure I n M}
  {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}

/-! ### The Cayley chart -/

variable (J₀) in
/-- *The Cayley parametrization of almost complex structures.* For a $`C^n` almost complex structure
{lean}`J₀` and a $`C^n` section {lean}`η` of $`\operatorname{End}(TM)` with $`1 + \eta` invertible
at every point, the $`C^n` almost complex structure $`(1 + \eta)^{-1} J_0 (1 + \eta)`. For
{lean}`J₀`-antilinear {lean}`η` it is the inverse of the Cayley coordinate
({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`). -/
def cayleyParam
    (η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
    (hη : ∀ x, IsUnit (1 + η x)) : ContMDiffAlmostComplexStructure I n M where
  toEndomorphism :=
    { toFun := fun x ↦ TauCeti.cayleyParam (J₀.toEndomorphism x) (η x)
      contMDiff_toFun := fun x ↦ ContMDiffAt.cayleyParam_hom_bundle (f := id) contMDiffAt_id
        (J₀.toEndomorphism.contMDiff x) (η.contMDiff x) (hη x) }
  square_neg x := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
    exact cayleyParam_mul_self (J₀.toEndomorphism_mul_self x) (hη x)

/-- The value of the Cayley parametrization at a point. -/
@[simp]
theorem cayleyParam_toEndomorphism_apply (hη : ∀ x, IsUnit (1 + η x)) (x : M) :
    (J₀.cayleyParam η hη).toEndomorphism x = TauCeti.cayleyParam (J₀.toEndomorphism x) (η x) :=
  (rfl)

variable (J₀ J) in
/-- *The Cayley coordinate of almost complex structures.* For $`C^n` almost complex structures
{lean}`J₀` and {lean}`J` with $`J_0 + J` invertible at every point, the $`C^n` section
$`(J_0 - J)(J_0 + J)^{-1}` of $`\operatorname{End}(TM)`. It anticommutes with {lean}`J₀`
({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyCoord_mul_eq_neg_mul`), and the Cayley
parametrization recovers {lean}`J` from it
({forward}`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_cayleyCoord`). -/
def cayleyCoord (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) :
    ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x where
  toFun x := TauCeti.cayleyCoord (J₀.toEndomorphism x) (J.toEndomorphism x)
  contMDiff_toFun x := ContMDiffAt.cayleyCoord_hom_bundle (f := id) contMDiffAt_id
    (J₀.toEndomorphism.contMDiff x) (J.toEndomorphism.contMDiff x) (hJ x)

/-- The value of the Cayley coordinate at a point. -/
@[simp]
theorem cayleyCoord_apply (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x))
    (x : M) :
    J₀.cayleyCoord J hJ x = TauCeti.cayleyCoord (J₀.toEndomorphism x) (J.toEndomorphism x) :=
  (rfl)

/-- The Cayley parametrization sends $`0` to {lean}`J₀`. -/
@[simp]
theorem cayleyParam_zero (hη : ∀ x, IsUnit (1 + (0 : ContMDiffSection I (E →L[ℝ] E) n
    fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)) :
    J₀.cayleyParam 0 hη = J₀ := by
  ext x v
  simp

/-- The Cayley coordinate of {lean}`J₀` relative to itself is $`0`. -/
@[simp]
theorem cayleyCoord_self (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J₀.toEndomorphism x)) :
    J₀.cayleyCoord J₀ hJ = 0 := by
  ext x
  simp

/-- *The Cayley coordinate is antilinear*: it anticommutes with {lean}`J₀` at every point. -/
theorem cayleyCoord_mul_eq_neg_mul
    (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) (x : M) :
    J₀.cayleyCoord J hJ x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * J₀.cayleyCoord J hJ x) :=
  TauCeti.cayleyCoord_mul_eq_neg_mul (J₀.toEndomorphism_mul_self x) (J.toEndomorphism_mul_self x)

/-- For a {lean}`J₀`-antilinear section {lean}`η`, the Cayley parametrization lies in the domain of
the Cayley coordinate: $`J_0 + \operatorname{cayleyParam}_{J_0}(\eta)` is invertible at every point.
-/
theorem isUnit_add_cayleyParam
    (hη' : ∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) (x : M) :
    IsUnit (J₀.toEndomorphism x + (J₀.cayleyParam η hη).toEndomorphism x) :=
  TauCeti.isUnit_add_cayleyParam (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.toEndomorphism_mul_self x) (hη' x) (hη x)

/-- The Cayley coordinate lies in the domain of the Cayley parametrization:
$`1 + \operatorname{cayleyCoord}_{J_0}(J)` is invertible at every point. -/
theorem isUnit_one_add_cayleyCoord
    (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) (x : M) :
    IsUnit (1 + J₀.cayleyCoord J hJ x) :=
  TauCeti.isUnit_one_add_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.toEndomorphism_mul_self x) (hJ x)

/-- *The Cayley coordinate inverts the Cayley parametrization* on the {lean}`J₀`-antilinear
sections. -/
@[simp]
theorem cayleyCoord_cayleyParam
    (hη' : ∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    J₀.cayleyCoord (J₀.cayleyParam η hη) (isUnit_add_cayleyParam hη' hη) = η := by
  refine ContMDiffSection.ext fun x ↦ ?_
  simp only [cayleyCoord_apply, cayleyParam_toEndomorphism_apply]
  exact TauCeti.cayleyCoord_cayleyParam (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.toEndomorphism_mul_self x) (hη' x) (hη x)

/-- *The Cayley parametrization inverts the Cayley coordinate.* -/
@[simp]
theorem cayleyParam_cayleyCoord
    (hJ : ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) :
    J₀.cayleyParam (J₀.cayleyCoord J hJ) (isUnit_one_add_cayleyCoord hJ) = J := by
  ext x v
  simp only [cayleyParam_toEndomorphism_apply, cayleyCoord_apply]
  rw [TauCeti.cayleyParam_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.toEndomorphism_mul_self x) (J.toEndomorphism_mul_self x) (hJ x)]

/-- *The Cayley parametrization preserves smoothness.* For a smooth structure {lean}`J₀` and a
$`C^n` section {lean}`η` of $`\operatorname{End}(TM)` that is smooth, the Cayley parametrization of
{lean}`η` relative to {lean}`J₀` is a smooth structure: computed at regularity $`\infty` from the
smooth section $`\langle\eta, hs\rangle` and viewed at regularity {lean}`n`, it is the Cayley
parametrization at regularity {lean}`n`. The hypothesis {lean}`hη` serves for both sections, since
$`\langle\eta, hs\rangle` has the values of {lean}`η` ({name}`ContMDiffSection.coeFn_mk`). -/
theorem toContMDiff_toSmooth_cayleyParam {J₀ : SmoothAlmostComplexStructure I M}
    (hη : ∀ x, IsUnit (1 + η x))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (η x)) :
    ((J₀.toContMDiff ⊤).cayleyParam ⟨η, hs⟩ hη).toSmooth.toContMDiff n =
      (J₀.toContMDiff n).cayleyParam η hη := by
  ext x v
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    toSmooth_toEndomorphism, cayleyParam_toEndomorphism_apply, ContMDiffSection.coeFn_mk]

/-- Near a point where a $`C^n` structure {lean}`J` is smooth, so is its Cayley coordinate relative
to a smooth structure {lean}`J₀`. -/
theorem contMDiffAt_cayleyCoord {J₀ : SmoothAlmostComplexStructure I M}
    (hJJ : ∀ x, IsUnit ((J₀.toContMDiff n).toEndomorphism x + J.toEndomorphism x)) {x : M}
    (hx : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        (J.toEndomorphism y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y
        ((J₀.toContMDiff n).cayleyCoord J hJJ y)) x := by
  have hJJ' : IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using hJJ x
  refine (ContMDiffAt.cayleyCoord_hom_bundle (f := id) contMDiffAt_id
    (J₀.toEndomorphism.contMDiff x) hx hJJ').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [cayleyCoord_apply, id, SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]

variable (J₀) in
/-- *The Cayley chart of almost complex structures of finite regularity.* For a $`C^n` almost
complex structure {lean}`J₀`, the Cayley parametrization
$`\eta \mapsto (1 + \eta)^{-1} J_0 (1 + \eta)` is a bijection from the {lean}`J₀`-antilinear $`C^n`
sections $`\eta` of $`\operatorname{End}(TM)` with $`1 + \eta` invertible at every point onto the
$`C^n` almost complex structures $`J` with $`J_0 + J` invertible at every point. Its inverse is the
Cayley coordinate $`J \mapsto (J_0 - J)(J_0 + J)^{-1}`. -/
def cayleyEquiv :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x)) ∧ ∀ x, IsUnit (1 + η x)} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)} where
  toFun η := ⟨J₀.cayleyParam η η.property.2, isUnit_add_cayleyParam η.property.1 η.property.2⟩
  invFun J :=
    ⟨J₀.cayleyCoord J J.property, cayleyCoord_mul_eq_neg_mul J.property,
        isUnit_one_add_cayleyCoord J.property⟩
  left_inv η := Subtype.ext (cayleyCoord_cayleyParam η.property.1 η.property.2)
  right_inv J := Subtype.ext (cayleyParam_cayleyCoord J.property)

/-- The Cayley chart is the Cayley parametrization. -/
@[simp]
theorem coe_cayleyEquiv_apply
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      (∀ x, η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x)) ∧ ∀ x, IsUnit (1 + η x)}) :
    (J₀.cayleyEquiv η : ContMDiffAlmostComplexStructure I n M) = J₀.cayleyParam η η.property.2 :=
  (rfl)

/-- The inverse of the Cayley chart is the Cayley coordinate. -/
@[simp]
theorem coe_cayleyEquiv_symm_apply
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)}) :
    (J₀.cayleyEquiv.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) = J₀.cayleyCoord J J.property :=
  (rfl)

end Chart

/-! ### Tame and compatible structures in the Cayley chart -/

section Form

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {J₀ J : ContMDiffAlmostComplexStructure I n M}
  {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

variable (J₀ J) in
/-- *The Cayley coordinate is the linear Cayley transform.* At every point, the Cayley coordinate
$`(J_0 - J)(J_0 + J)^{-1}` of two almost complex structures is the Cayley transform
$`-(1 + J_0 J)(1 - J_0 J)^{-1}` of the complex structures they induce on the tangent space. -/
theorem cayley_almostComplexStructureAt (x : M) :
    (J₀.almostComplexStructureAt x).cayley (J.almostComplexStructureAt x) =
      (TauCeti.cayleyCoord (J₀.toEndomorphism x) (J.toEndomorphism x)).toLinearMap := by
  rw [AlmostComplexStructure.cayley_eq_cayleyFormula, almostComplexStructureAt_toLinearMap,
    almostComplexStructureAt_toLinearMap, ← cayleyCoord_eq_cayleyFormula
      (coe_toEndomorphism_mul_self J₀ x) (coe_toEndomorphism_mul_self J x)]
  exact (ContinuousLinearMap.coe_cayleyCoord (V := E) _ _).symm

/-- At a point where {lean}`η` is {lean}`J₀`-antilinear, the linear Cayley transform of the Cayley
parametrization {lean}`J₀.cayleyParam η` relative to {lean}`J₀` is {lean}`η`. -/
theorem cayley_almostComplexStructureAt_cayleyParam {x : M}
    (hη' : η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    (J₀.almostComplexStructureAt x).cayley ((J₀.cayleyParam η hη).almostComplexStructureAt x) =
      (η x).toLinearMap := by
  rw [cayley_almostComplexStructureAt, cayleyParam_toEndomorphism_apply,
    TauCeti.cayleyCoord_cayleyParam (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
      (J₀.toEndomorphism_mul_self x) hη' (hη x)]

/-- At a point where {lean}`η` lies in the Cayley ball, the Cayley parametrization is the inverse
linear Cayley transform of {lean}`η x`. -/
private theorem almostComplexStructureAt_cayleyParam {x : M}
    (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (hC : (η x).toLinearMap ∈ (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    (J₀.cayleyParam η hη).almostComplexStructureAt x = (h₀.cayleyEquiv.symm ⟨_, hC⟩).val := by
  refine AlmostComplexStructure.toLinearMap_injective ?_
  rw [SymplecticForm.Compatible.cayleyEquiv_symm_apply_toLinearMap,
    almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap,
    cayleyParam_toEndomorphism_apply, ← cayleyParam_eq_mul_mul_inverse
      (coe_toEndomorphism_mul_self J₀ x) (by simpa using (SymplecticForm.mem_cayleyBall.1 hC).1)]
  exact ContinuousLinearMap.coe_cayleyParam (V := E) _ _

/-- *Tameness in the Cayley chart.* Let {lean}`J₀` be compatible with {lean}`σ` at {lean}`x`, and
{lean}`η` {lean}`J₀`-antilinear at {lean}`x`. Then {lean}`σ` tames the Cayley parametrization
{lean}`J₀.cayleyParam η` at {lean}`x` exactly when {lean}`η x` lies in the Cayley ball of {lean}`σ`
at {lean}`J₀`. -/
theorem tames_cayleyParam_iff {x : M}
    (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (hη' : η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    (hσ.symplecticFormAt x).Tames ((J₀.cayleyParam η hη).almostComplexStructureAt x) ↔
      (η x).toLinearMap ∈ (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · rw [← cayley_almostComplexStructureAt_cayleyParam hη' hη]
    exact h₀.cayley_mem_cayleyBall h
  · rw [almostComplexStructureAt_cayleyParam hσ h₀ hC hη]
    exact (h₀.cayleyEquiv.symm _).property

/-- *Compatibility in the Cayley chart.* Let {lean}`J₀` be compatible with {lean}`σ` at {lean}`x`,
and {lean}`η` {lean}`J₀`-antilinear at {lean}`x`. Then the Cayley parametrization
{lean}`J₀.cayleyParam η` is compatible with {lean}`σ` at {lean}`x` exactly when {lean}`η x` lies in
the compatible Cayley ball of {lean}`σ` at {lean}`J₀`: the Cayley ball, intersected with the
endomorphisms self-adjoint for the metric $`\sigma(\cdot, J_0 \cdot)`. -/
theorem compatible_cayleyParam_iff {x : M}
    (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (hη' : η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x))
    (hη : ∀ x, IsUnit (1 + η x)) :
    (hσ.symplecticFormAt x).Compatible ((J₀.cayleyParam η hη).almostComplexStructureAt x) ↔
      (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x) := by
  refine ⟨fun h ↦ ?_, fun hC ↦ ?_⟩
  · rw [← cayley_almostComplexStructureAt_cayleyParam hη' hη]
    exact (h₀.cayley_mem_compatibleCayleyBall_iff h.tames).2 h
  · have ht := (tames_cayleyParam_iff hσ h₀ hη' hη).2
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hC)
    rw [← cayley_almostComplexStructureAt_cayleyParam hη' hη] at hC
    exact (h₀.cayley_mem_compatibleCayleyBall_iff ht).1 hC

/-- *Tame structures lie in the Cayley chart.* If {lean}`σ` tames {lean}`J₀` and {lean}`J` at
{lean}`x`, then $`J_0 + J` is invertible at {lean}`x`. -/
theorem isUnit_add_of_tames {x : M}
    (h₀ : (hσ.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (h : (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) :
    IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) := by
  have hu := h₀.isUnit_one_sub_mul h
  rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap,
    ← isUnit_add_iff_isUnit_one_sub_mul (coe_toEndomorphism_mul_self J₀ x)] at hu
  exact (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap (E := E)).2 hu

omit [FiniteDimensional ℝ E] in
/-- A section with a value in the Cayley ball of {lean}`σ` at {lean}`J₀` anticommutes with
{lean}`J₀` there. -/
theorem mul_eq_neg_mul_of_mem_cayleyBall {x : M}
    (hC : (η x).toLinearMap ∈ (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x) := by
  have h := (SymplecticForm.mem_cayleyBall.1 hC).1
  rw [almostComplexStructureAt_toLinearMap] at h
  exact ContinuousLinearMap.coe_injective (by simpa using h)

/-- A section with a value {lean}`η x` in the Cayley ball of {lean}`σ` at {lean}`J₀` has
{lean}`1 + η x` invertible, as the Cayley parametrization requires. -/
theorem isUnit_one_add_of_mem_cayleyBall {x : M}
    (hC : (η x).toLinearMap ∈ (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    IsUnit (1 + η x) := by
  have h : IsUnit ((1 + η x : TangentSpace I x →L[ℝ] TangentSpace I x) :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) := by
    simpa using SymplecticForm.isUnit_one_add_of_mem_cayleyBall hC
  exact (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap (E := E)).2 h

omit [FiniteDimensional ℝ E] in
/-- A section with a value in the compatible Cayley ball of {lean}`σ` at {lean}`J₀` anticommutes
with {lean}`J₀` there. -/
theorem mul_eq_neg_mul_of_mem_compatibleCayleyBall {x : M}
    (hC : (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)) :
    η x * J₀.toEndomorphism x = -(J₀.toEndomorphism x * η x) :=
  mul_eq_neg_mul_of_mem_cayleyBall hσ (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hC)

/-- A section with a value {lean}`η x` in the compatible Cayley ball of {lean}`σ` at {lean}`J₀` has
{lean}`1 + η x` invertible, as the Cayley parametrization requires. -/
theorem isUnit_one_add_of_mem_compatibleCayleyBall {x : M}
    (hC : (η x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)) :
    IsUnit (1 + η x) :=
  isUnit_one_add_of_mem_cayleyBall hσ (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hC)

variable (J₀) in
/-- *The Cayley chart of tame structures.* Let {lean}`J₀` be a $`C^n` almost complex structure
compatible with a nondegenerate two-form {lean}`σ`. The Cayley parametrization is a bijection from
the $`C^n` sections $`\eta` of $`\operatorname{End}(TM)` with values in the Cayley balls of
{lean}`σ` at {lean}`J₀` onto the $`C^n` almost complex structures tamed by {lean}`σ`, with inverse
the Cayley coordinate. -/
def tameCayleyEquiv (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ∀ x, (η x).toLinearMap ∈ (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} where
  toFun η := ⟨J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property x), fun x ↦
    (tames_cayleyParam_iff hσ (h₀ x) (mul_eq_neg_mul_of_mem_cayleyBall hσ (η.property x))
      fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property x)).2 (η.property x)⟩
  invFun J := ⟨J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x),
    fun x ↦ by
      rw [cayleyCoord_apply, ← cayley_almostComplexStructureAt]
      exact (h₀ x).cayley_mem_cayleyBall (J.property x)⟩
  left_inv η := Subtype.ext (cayleyCoord_cayleyParam
    (fun x ↦ mul_eq_neg_mul_of_mem_cayleyBall hσ (η.property x))
    fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property x))
  right_inv J := Subtype.ext
    (cayleyParam_cayleyCoord fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x))

/-- The Cayley chart of tame structures is the Cayley parametrization. -/
@[simp]
theorem coe_tameCayleyEquiv_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)}) :
    (J₀.tameCayleyEquiv hσ h₀ η : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_cayleyBall hσ (η.property x) :=
  (rfl)

/-- The inverse of the Cayley chart of tame structures is the Cayley coordinate. -/
@[simp]
theorem coe_tameCayleyEquiv_symm_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    ((J₀.tameCayleyEquiv hσ h₀).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) =
      J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x) :=
  (rfl)

variable (J₀) in
/-- *The Cayley chart of compatible structures.* Let {lean}`J₀` be a $`C^n` almost complex structure
compatible with a nondegenerate two-form {lean}`σ`. The Cayley parametrization is a bijection from
the $`C^n` sections $`\eta` of $`\operatorname{End}(TM)` with values in the compatible Cayley balls
of {lean}`σ` at {lean}`J₀` onto the $`C^n` almost complex structures compatible with {lean}`σ`, with
inverse the Cayley coordinate. -/
def compatibleCayleyEquiv
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    {η : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)} ≃
    {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} where
  toFun η := ⟨J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property x),
    fun x ↦ (compatible_cayleyParam_iff hσ (h₀ x)
      (mul_eq_neg_mul_of_mem_compatibleCayleyBall hσ (η.property x))
      fun x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property x)).2 (η.property x)⟩
  invFun J := ⟨J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x).tames,
    fun x ↦ by
      rw [cayleyCoord_apply, ← cayley_almostComplexStructureAt]
      exact ((h₀ x).cayley_mem_compatibleCayleyBall_iff (J.property x).tames).2 (J.property x)⟩
  left_inv η := Subtype.ext (cayleyCoord_cayleyParam
    (fun x ↦ mul_eq_neg_mul_of_mem_compatibleCayleyBall hσ (η.property x))
    fun x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property x))
  right_inv J := Subtype.ext
    (cayleyParam_cayleyCoord fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x).tames)

/-- The Cayley chart of compatible structures is the Cayley parametrization. -/
@[simp]
theorem coe_compatibleCayleyEquiv_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (η : {η : ContMDiffSection I (E →L[ℝ] E) n
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x //
      ∀ x, (η x).toLinearMap ∈
        (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x)}) :
    (J₀.compatibleCayleyEquiv hσ h₀ η : ContMDiffAlmostComplexStructure I n M) =
      J₀.cayleyParam η fun x ↦ isUnit_one_add_of_mem_compatibleCayleyBall hσ (η.property x) :=
  (rfl)

/-- The inverse of the Cayley chart of compatible structures is the Cayley coordinate. -/
@[simp]
theorem coe_compatibleCayleyEquiv_symm_apply
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I n M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    ((J₀.compatibleCayleyEquiv hσ h₀).symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) =
      J₀.cayleyCoord J fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (J.property x).tames :=
  (rfl)

end Form

end ContMDiffAlmostComplexStructure

end TauCeti
