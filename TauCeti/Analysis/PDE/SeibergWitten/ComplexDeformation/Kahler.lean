/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Index
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Decomposition
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.LinearAlgebra.ExteriorPower.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Taubes's complex-linear deformation operator on a Kähler surface

On an oriented Riemannian four-manifold with a compatible almost complex structure $`J`, Taubes's
complex-linear operator $`\delta_{\omega} = (\delta_0 - J' \delta_0 J_1) / 2`
({name}`TauCeti.SeibergWitten.complexDeformationOperator`) is the complex-linear part of the
Atiyah–Hitchin–Singer operator $`\delta_0 a = (-d^* a, \sqrt{2} (da)^+)`
({name}`TauCeti.SeibergWitten.asdDeformationOperator`), for $`J_1` on one-forms and $`J'` on
$`\Omega^0 \times \Omega^+`. This file shows that on a Kähler surface nothing is lost: $`\delta_0`
is already complex linear, so $`\delta_{\omega} = \delta_0`, and the complex orientation of
$`\delta_{\omega}` is read on the harmonic forms.

*$`\delta_0` is complex linear.* Let the Kähler form $`\omega` be closed and the Nijenhuis tensor
$`N_J` vanish. At a point, put $`\beta = da` and $`\gamma = d(J_1 a)` for a one-form $`a`.

* The codifferential is $`d\cdot a = -\langle\omega, d(J_1(a))\rangle` when $`\omega` is closed
  ({name}`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`.
  {name (full := TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.codifferential_eq_neg_innerZeroForm)}`codifferential_eq_neg_innerZeroForm`),
  so $`\delta_0 a = (\langle\omega, \gamma\rangle, \sqrt{2} \beta^+)` and
  $`\delta_0 (J_1 a) = (-\langle\omega, \beta\rangle, \sqrt{2} \gamma^+)`.
* The $`J`-anti-invariant part of $`\gamma` is $`-\beta(J \cdot, \cdot)`, up to the Nijenhuis tensor
  ({name}`TauCeti.SmoothAlmostComplexStructure.mextDeriv_covectorComplexStructure_sub_add_eq_nijenhuis`):
  $`\gamma(u, w) - \gamma(J u, J w) + \beta(J u, w) + \beta(u, J w) = (J_1 a)(N_J(u, w))`. When
  $`N_J = 0` this says $`D_J (2 \beta + D_J \gamma) = 0` for the derivation $`D_J` of $`J` on
  two-vectors
  ({forward}`TauCeti.SeibergWitten.lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero`).
* Under that condition
  $`J' (\langle\omega, \gamma\rangle, \sqrt{2} \beta^+) = (-\langle\omega, \beta\rangle, \sqrt{2} \gamma^+)`
  ({name}`TauCeti.SeibergWitten.deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero`).

Hence $`\delta_0 (J_1 a) = J' (\delta_0 a)`
({forward}`TauCeti.SeibergWitten.asdDeformationOperator_covectorComplexStructure`),
$`\delta_{\omega} = \delta_0`
({forward}`TauCeti.SeibergWitten.complexDeformationOperator_eq_asdDeformationOperator`) and the
homotopy $`\delta_t` from $`\delta_0` to $`\delta_{\omega}` is constant
({forward}`TauCeti.SeibergWitten.deformationHomotopy_eq_asdDeformationOperator`).

*The harmonic model.* On a closed manifold the formal adjoint of $`\delta_0` for the Gram inner
products is unique ({name}`TauCeti.SeibergWitten.IsGramFormalAdjoint.unique`), so also
$`\delta_{\omega}^* = \delta_0^*`
({forward}`TauCeti.SeibergWitten.complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint`).
The kernel of $`\delta_{\omega}` is then the space $`H^1` of harmonic one-forms and the kernel of
$`\delta_{\omega}^*` the space $`H^0 \times H^+` of harmonic functions and harmonic self-dual
two-forms ({forward}`TauCeti.SeibergWitten.ker_complexDeformationOperator_eq_harmonicForms`,
{forward}`TauCeti.SeibergWitten.ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms`). These
are the spaces in which the Kähler calibration of the complex orientation of $`\delta_{\omega}`
({name (full := TauCeti.SeibergWitten.isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul)}`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`,
in the namespace TauCeti.SeibergWitten) reads its frames.

*Parity.* For every compatible $`J`, the kernels of $`\delta_{\omega}` and $`\delta_{\omega}^*` are
stable under the complex structures $`J_1` and $`J'`, so they have even dimension
({forward}`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationOperator`,
{forward}`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationFormalAdjoint`), as the
calibration's rank hypotheses require. On a closed Kähler surface this gives the classical parities
of its Betti numbers: $`b_1` is even
({forward}`TauCeti.SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero`) and, on a
connected one, $`b_2^+` is odd (in the namespace TauCeti.SeibergWitten:
{forward (full := TauCeti.SeibergWitten.odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero)}`odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero`).

## Main results

* {forward}`TauCeti.SeibergWitten.asdDeformationOperator_covectorComplexStructure`,
  {forward}`TauCeti.SeibergWitten.isComplexLinearMap_asdDeformationOperator`: $`\delta_0` is complex
  linear on a Kähler surface.
* {forward}`TauCeti.SeibergWitten.complexDeformationOperator_eq_asdDeformationOperator`:
  $`\delta_{\omega} = \delta_0`.
* {forward}`TauCeti.SeibergWitten.complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint`:
  $`\delta_{\omega}^* = \delta_0^*` on a closed Kähler surface.
* {forward}`TauCeti.SeibergWitten.ker_complexDeformationOperator_eq_harmonicForms`,
  {forward}`TauCeti.SeibergWitten.finrank_ker_complexDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms`: the
  kernels of $`\delta_{\omega}` and $`\delta_{\omega}^*` are $`H^1` and $`H^0 \times H^+`.
* {forward}`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationOperator`,
  {forward}`TauCeti.SeibergWitten.even_finrank_ker_complexDeformationFormalAdjoint`: the kernels of
  $`\delta_{\omega}` and $`\delta_{\omega}^*` have even dimension.
* {forward}`TauCeti.SeibergWitten.even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero`, in the
  namespace TauCeti.SeibergWitten:
  {forward (full := TauCeti.SeibergWitten.odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero)}`odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero`:
  on a closed Kähler surface $`b_1` is even and, if it is connected, $`b_2^+` is odd.

## References

* C. H. Taubes, _GR = SW: Counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, §7.1.6: on a Kähler surface the deformation complex is the Dolbeault complex, and the
  orientation of its determinant line.
* W. Barth, K. Hulek, C. Peters and A. Van de Ven, _Compact Complex Surfaces_, 2nd ed., Springer,
  2004, Theorem IV.2.7: $`b_1` is even and $`b_2^+ = 2 p_g + 1` on a compact Kähler surface.
-/

public section

open Bundle LinearMap Module exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti.SeibergWitten

/-! ### $`\delta_0` is complex linear on a Kähler surface -/

section Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M (Fin (2 + 2))} {J : SmoothAlmostComplexStructure I M}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- *The first jets of {lean}`a` and $`J_1 a` at an integrable point.* If the Nijenhuis tensor of a
fibrewise orthogonal {lean}`J` vanishes, then at every point the two-vectors $`\beta = da` and
$`\gamma = d(J_1 a)` of a smooth one-form {lean}`a` satisfy $`D_J (2 \beta + D_J \gamma) = 0`, where
$`D_J` is the derivation of {lean}`J` on two-vectors: this is
$`\gamma(u, w) - \gamma(J u, J w) + \beta(J u, w) + \beta(u, J w) = 0`. -/
theorem lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (hN : J.nijenhuis = 0)
    (a : SmoothForm I M ℝ 1) (x : M) :
    (letI : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
     lieMap 2 (J.almostComplexStructureAt x).toLinearMap
      ((2 : ℝ) • (alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x) +
        lieMap 2 (J.almostComplexStructureAt x).toLinearMap
          ((alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x)))) = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  set K := J.almostComplexStructureAt x
  have hJ' : ∀ u w : TangentSpace I x, ⟪K u, K w⟫ = ⟪u, w⟫ := by
    simpa only [K, SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJ x
  have hskew := AlmostComplexStructure.inner_apply_left hJ'
  have hK (u : TangentSpace I x) : K u = J x u :=
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply J x u
  have hnij := J.mextDeriv_covectorComplexStructure_sub_add_eq_nijenhuis a x
  rw [hN] at hnij
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  -- Move `D_J` across the inner product twice and read the two-vectors as forms.
  simp only [inner_lieMap_left hskew, lieMap_two_apply_ιMulti, inner_add_left, inner_add_right,
    real_inner_smul_left, J.apply_apply x, ιMulti_two_neg_left, ιMulti_two_neg_right,
    inner_neg_right, inner_alternatingFormEquiv_symm_ιMulti, mextDerivₗ_apply, hK, inner_zero_left]
  have h := hnij u w
  have h0 (φ : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) : φ ![0] = 0 :=
    φ.map_coord_zero (m := ![0]) (0 : Fin 1) rfl
  simp only [Pi.zero_apply, _root_.zero_apply, h0] at h
  linear_combination (-2 : ℝ) * h

variable (hJo : J.IsCompatibleOrientation o)
  (hω : mextDerivₗ I 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0)
include hω

/-- *The values of $`\delta_0 a` at a point*, when the Kähler form is closed: $`\delta_0 a` is
$`(\langle\omega, \gamma\rangle, \sqrt{2} \beta^+)` with $`\beta = da` and $`\gamma = d(J_1 a)` read
as two-vectors and $`\beta^+ = (\beta + \star\beta) / 2`. -/
private theorem asdDeformationOperator_apply_eq (a : SmoothForm I M ℝ 1) (x : M) :
    (letI := o.fact_finrank_tangentSpace x
     ((asdDeformationOperator o a).1.val x 0,
      (alternatingFormEquiv (TangentSpace I x) 2).symm
        (((asdDeformationOperator o a).2 : SmoothForm I M ℝ 2).val x))) =
      (letI := o.fact_finrank_tangentSpace x
       (⟪(J.almostComplexStructureAt x).kahlerForm,
          (alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 (J.covectorComplexStructure a)).val x)⟫,
        √2 • (2⁻¹ : ℝ) • ((alternatingFormEquiv (TangentSpace I x) 2).symm
            ((mextDerivₗ I 1 a).val x) +
          (o.orientationAt x).hodgeStar (o.fact_finrank_tangentSpace x).out.symm
            ((alternatingFormEquiv (TangentSpace I x) 2).symm ((mextDerivₗ I 1 a).val x))))) := by
  let _ := o.fact_finrank_tangentSpace x
  refine Prod.ext ?_ ?_
  · rw [asdDeformationOperator_apply_fst, hJo.codifferential_eq_neg_innerZeroForm hω, neg_neg,
      SmoothForm.innerZeroForm_apply, alternatingFormInner_apply,
      SmoothAlmostComplexStructure.alternatingFormEquiv_symm_kahlerTwoForm]
  · rw [coe_asdDeformationOperator_apply_snd, Submodule.coe_smul, Pi.smul_apply, map_smul,
      SmoothForm.alternatingFormEquiv_symm_selfDualPart]

/-- *$`\delta_0` is complex linear on a Kähler surface.* On an oriented Riemannian four-manifold
with a compatible almost complex structure {lean}`J` whose Kähler form is closed and whose Nijenhuis
tensor vanishes, $`\delta_0 (J_1 a) = J' (\delta_0 a)` for every smooth one-form {lean}`a`. -/
theorem asdDeformationOperator_covectorComplexStructure (hN : J.nijenhuis = 0)
    (a : SmoothForm I M ℝ 1) :
    asdDeformationOperator o (J.covectorComplexStructure a) =
      deformationTargetComplexStructure o J hJo (asdDeformationOperator o a) := by
  -- Compare the values at every point, where `J′` acts as `deformationComplexStructure`.
  refine ext_deformationTarget o fun x ↦ ?_
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame x
  have hJJa : J.covectorComplexStructure (J.covectorComplexStructure a) = -a :=
    AlmostComplexStructure.apply_apply _ a
  rw [deformationTargetEval_apply, deformationTargetEval_apply,
    deformationTargetComplexStructure_apply_eq, asdDeformationOperator_apply_eq hJo hω,
    asdDeformationOperator_apply_eq hJo hω, hJJa]
  simp only [map_neg, Submodule.coe_neg, Pi.neg_apply, inner_neg_right]
  exact (deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero
    (o.fact_finrank_tangentSpace x).out.symm he h₀ h₂
    (lieMap_two_smul_add_lieMap_mextDeriv_covectorComplexStructure_eq_zero
      hJo.inner_apply_apply hN a x)).symm

/-- *$`\delta_0` is complex linear on a Kähler surface*, for $`J_1` on one-forms and $`J'` on
$`\Omega^0 \times \Omega^+`. -/
theorem isComplexLinearMap_asdDeformationOperator (hN : J.nijenhuis = 0) :
    IsComplexLinearMap J.covectorComplexStructure (deformationTargetComplexStructure o J hJo)
      (asdDeformationOperator o) :=
  (isComplexLinearMap_iff_apply _ _ _).2 (asdDeformationOperator_covectorComplexStructure hJo hω hN)

/-- *Taubes's operator is the Atiyah–Hitchin–Singer operator on a Kähler surface*:
$`\delta_{\omega} = \delta_0` when the Kähler form is closed and the Nijenhuis tensor vanishes,
since $`\delta_0` is its own complex-linear part. -/
theorem complexDeformationOperator_eq_asdDeformationOperator (hN : J.nijenhuis = 0) :
    complexDeformationOperator o J hJo = asdDeformationOperator o := by
  refine LinearMap.ext fun a ↦ ?_
  rw [complexDeformationOperator_apply, asdDeformationOperator_covectorComplexStructure hJo hω hN,
    AlmostComplexStructure.apply_apply]
  module

/-- *The homotopy from $`\delta_0` to $`\delta_{\omega}` is constant on a Kähler surface*:
$`\delta_t = \delta_0` for every {lean}`t`. -/
theorem deformationHomotopy_eq_asdDeformationOperator (hN : J.nijenhuis = 0) (t : ℝ) :
    deformationHomotopy o J hJo t = asdDeformationOperator o := by
  refine LinearMap.ext fun a ↦ ?_
  simp [deformationHomotopy_eq_add_smul_sub,
    complexDeformationOperator_eq_asdDeformationOperator hJo hω hN]

end Operator

/-! ### The kernels of $`\delta_{\omega}` and $`\delta_{\omega}^*` have even dimension -/

section Parity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (2 + 2))) (J : SmoothAlmostComplexStructure I M)
  (hJo : J.IsCompatibleOrientation o)

/-- *The kernel of $`\delta_{\omega}` has even dimension*: it is stable under the complex structure
$`J_1` of one-forms, since $`\delta_{\omega}` is complex linear. -/
theorem even_finrank_ker_complexDeformationOperator :
    Even (finrank ℝ (ker (complexDeformationOperator o J hJo))) :=
  (J.covectorComplexStructure.restrict _ fun _ hx ↦
    (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_of_apply_eq_zero
      hx).even_finrank_real

/-- *The kernel of $`\delta_{\omega}^*` has even dimension*: it is stable under the complex
structure $`J'` of $`\Omega^0 \times \Omega^+`, since $`\delta_{\omega}^*` is complex linear. -/
theorem even_finrank_ker_complexDeformationFormalAdjoint :
    Even (finrank ℝ (ker (complexDeformationFormalAdjoint o J hJo))) :=
  ((deformationTargetComplexStructure o J hJo).restrict _ fun _ hp ↦
    (isComplexLinearMap_complexDeformationFormalAdjoint o J
      hJo).apply_apply_eq_zero_of_apply_eq_zero hp).even_finrank_real

end Parity

/-! ### The harmonic model on a closed Kähler surface -/

section ClosedManifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M}
  (hJo : J.IsCompatibleOrientation o)
  (hω : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 2 (J.kahlerTwoForm hJo.inner_apply_apply) = 0)
  (hN : J.nijenhuis = 0)
include hω hN

/-- *$`\delta_{\omega}^* = \delta_0^*` on a closed Kähler surface.* Both are formal adjoints of
$`\delta_{\omega} = \delta_0` for the Gram inner products of forms, and such an adjoint is unique.
-/
theorem complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint :
    complexDeformationFormalAdjoint o J hJo = asdDeformationFormalAdjoint o := by
  have h := isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo 1
  rw [deformationHomotopy_one, deformationHomotopyFormalAdjoint_one,
    complexDeformationOperator_eq_asdDeformationOperator hJo hω hN] at h
  exact h.unique (isGramFormalAdjoint_iff.2
    (integralTopForm_inner_asdDeformationOperator_eq_inner_asdDeformationFormalAdjoint o))

/-- *The kernel of $`\delta_{\omega}` is $`H^1` on a closed Kähler surface*: the closed and coclosed
one-forms. -/
theorem ker_complexDeformationOperator_eq_harmonicForms :
    ker (complexDeformationOperator o J hJo) =
      harmonicForms o (show 0 + 1 + 3 = 2 + 2 from rfl) := by
  rw [complexDeformationOperator_eq_asdDeformationOperator hJo hω hN,
    ker_asdDeformationOperator_eq_harmonicForms]

/-- *The kernel of $`\delta_{\omega}` has dimension $`b_1` on a closed Kähler surface.* -/
theorem finrank_ker_complexDeformationOperator :
    finrank ℝ (ker (complexDeformationOperator o J hJo)) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1) := by
  rw [complexDeformationOperator_eq_asdDeformationOperator hJo hω hN,
    finrank_ker_asdDeformationOperator]

/-- *The kernel of $`\delta_{\omega}^*` is $`H^0 \times H^+` on a closed Kähler surface*: the pairs
of a harmonic function and a harmonic self-dual two-form. -/
theorem ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms :
    ker (complexDeformationFormalAdjoint o J hJo) =
      (harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)).prod
        ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
          (SmoothForm.selfDualForms o).subtype) := by
  rw [complexDeformationFormalAdjoint_eq_asdDeformationFormalAdjoint hJo hω hN,
    ker_asdDeformationFormalAdjoint_eq_prod_harmonicForms]

/-- *The first Betti number of a closed Kähler surface is even.* -/
theorem even_finrank_deRhamCohomology_one_of_nijenhuis_eq_zero :
    Even (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) := by
  rw [← finrank_ker_complexDeformationOperator hJo hω hN]
  exact even_finrank_ker_complexDeformationOperator o J hJo

/-- *$`b_2^+` is odd on a connected closed Kähler surface*: the harmonic self-dual two-forms have
odd dimension. Indeed $`H^0 \times H^+` is the kernel of $`\delta_{\omega}^*`, which is complex, so
$`b_0 + b_2^+` is even, and $`b_0 = 1`. -/
theorem odd_finrank_comap_subtype_selfDualForms_harmonicForms_of_nijenhuis_eq_zero
    [ConnectedSpace M] :
    Odd (finrank ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype)) := by
  have := finiteDimensional_harmonicForms o (show 0 + (2 + 2) = 2 + 2 from rfl)
  have : FiniteDimensional ℝ ((harmonicForms o (show 2 + 2 = 2 + 2 from rfl)).comap
      (SmoothForm.selfDualForms o).subtype) :=
    finiteDimensional_comap_subtype_selfDualForms_harmonicForms (k := 1) o
  have h := even_finrank_ker_complexDeformationFormalAdjoint o J hJo
  rw [ker_complexDeformationFormalAdjoint_eq_prod_harmonicForms hJo hω hN,
    (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (harmonicFormsEquivDeRhamCohomology o _).finrank_eq,
    finrank_deRhamCohomology_zero (I := 𝓘(ℝ, CoordinateSpace n)) M, add_comm] at h
  exact Nat.not_even_iff_odd.1 (Nat.even_add_one.1 h)

end ClosedManifold

end TauCeti.SeibergWitten
