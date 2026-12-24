/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{Spin}^c` connection adapted to a unit spinor

Let $`P` be a smooth principal $`\operatorname{Spin}^c(n)`-bundle over $`B`, let $`F` be a complex
representation of $`\operatorname{Spin}^c(n)` on which the central circle acts with weight one,
$`[1, z] \cdot w = z \cdot w`, as it does on the half-spinors, and let
$`W = P \times_{\operatorname{Spin}^c(n)} F` be the associated bundle. For example, the spinor
bundles {name}`Orientation.spinorBundle` of a principal $`\operatorname{Spin}^c(4)`-bundle and the
half-spinor bundles
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Spinor")}`TauCeti.SpinCStructure.halfSpinorBundle`
of a $`\operatorname{Spin}^c` structure are of this form, built on the models
{name}`Orientation.SpinCHalfSpinor` and
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.Spinor")}`Orientation.HalfSpinModel`.
Let $`A` be a connection form on $`P`. Translating $`A` by the central lift {forward_lean}`ã` of a
real one-form $`a` ({name}`CliffordAlgebra.spinCGroup.realDetLiftForm`) changes the connection on
the determinant line by $`i a` and the connection on $`W` by $`i a / 2`
({name}`CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`,
and {name}`TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`
for central weight $`k = 1`). In the language of twists by scalar one-forms
({name}`CovariantDerivative.smulRightOneForm`), with $`J` the multiplication by $`i`, this reads

$`\nabla^{A + \pi^* \tilde{a}} = \nabla^A + (a / 2) \otimes J` on $`W`,
$`\nabla^{A + \pi^* \tilde{a}} = \nabla^A + a \otimes J` on $`L`

({name}`TauCeti.AssociatedBundle`.
{name (full := TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm)}`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm`,
{name}`CliffordAlgebra.spinCGroup`.
{name (full := TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm)}`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm`),
so the results on twisted connections and on the connection adapted to a unit section
({module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection`) apply to
$`\operatorname{Spin}^c` connections. On $`L` this gives the curvature
$`F_{A + \pi^* \tilde{a}} = F_A + i \, da` ({name}`CliffordAlgebra.spinCGroup`.
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.SpinC.Curvature")}`CliffordAlgebra.spinCGroup.curvatureOperator_covariantDerivative_add_mpullback_proj_realDetLiftForm`,
in {module -checked}`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Curvature`).

*The canonical connection of a unit spinor.* Let $`u` be a section of unit spinors, and let
$`\theta(v) = \langle i u, \nabla^A_v u \rangle` be its phase form for $`\nabla^A`
({name}`CovariantDerivative.phaseForm`), for the real inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle` of the Hermitian metric of $`W`, which exists when
$`\operatorname{Spin}^c(n)` acts isometrically on $`F`. Then:

* the phase form of $`u` for $`\nabla^{A + \pi^* \tilde{a}}` is $`\theta + \|u\|^2 a / 2`
  ({name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply)}`phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`),
  so it vanishes at a point where $`\|u\| = 1` exactly when $`a = -2 \theta` there
  ({name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff)}`phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`);
* for a smooth one-form $`\theta` with the values of the phase form, the connection form
  $`A_0 = A + \pi^* \widetilde{(-2 \theta)}` induces on $`W` the connection
  $`\nabla^A - \theta \otimes J` adapted to $`u`
  ({name}`CovariantDerivative.unitSectionConnection`), for which $`\nabla u` is orthogonal to the
  complex line $`\mathbb{C} u` ({name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection)}`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`);
* $`A_0` does not depend on the reference connection: starting from $`A + \pi^* \tilde{a}` instead
  of $`A` gives the same connection form when $`\|u\| = 1` ({name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq)}`add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq`);
* for a connection form $`A` and a smooth unit section $`u` the phase form is a smooth one-form, so
  $`A_0` exists and is a connection form on $`P` ({name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection)}`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`).
  Its smoothness uses that multiplication by $`i` is a smooth endomorphism field of $`W`
  ({name}`TauCeti.contMDiff_smulIEquiv_bundle`);
* among the central translates of a connection form $`A`, $`A_0` is the only one for which
  $`\nabla u` is Hermitian orthogonal to $`u` everywhere, $`\langle \nabla_v u, u \rangle = 0`: the
  real part of $`\langle \nabla_v u, u \rangle` vanishes because induced connections are metric
  ({name}`TauCeti.AssociatedBundle.isMetricCompatible_covariantDerivative`), and its imaginary part
  is the phase form
  ({name}`CovariantDerivative.IsMetricCompatible.inner_complex_apply_self_eq_zero`,
  {name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff)}`inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`).

On a symplectic four-manifold with its canonical $`\operatorname{Spin}^c` structure, Taubes takes
for $`u` the canonical spinor $`u_0`, spanning the trivial summand of
$`W^+ = \mathbb{C} \oplus K^{-1}`; then $`A_0` is his canonical connection, the connection on the
determinant line $`L = K^{-1}` characterized by $`\nabla_{A_0} u_0 \perp \mathbb{C} u_0`, and the
results above construct it as a global connection form on $`P`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalConnection")}`TauCeti.OrthonormalFrameBundle`.
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.CanonicalConnection") (full := TauCeti.OrthonormalFrameBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor)}`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`).
The pointwise identity $`D_{A_0} u_0 = 0` of its Dirac operator where the symplectic form is closed
is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Canonical.Manifold")}`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`,
stated for the connection adapted to $`u_0`.

The real inner product of $`F` is a separate instance with the same norm as the Hermitian one, so it
is the real part $`\operatorname{Re} \langle \cdot, \cdot \rangle` of the Hermitian inner product
({name (scope := "TauCeti.Analysis.InnerProductSpace.Complex.Basic")}`TauCeti.inner_real_eq_re_inner`);
the compatibility {name}`IsScalarTower` for ℝ, ℂ and $`F` of the real and complex scalar actions is
a separate assumption, used by the translation laws. For a particular model the real inner product
is {name}`InnerProductSpace.complexToReal`, which is not a global instance; a file using the
statements below makes it a local instance on the model, so that the fibres carry it through
{name}`TauCeti.AssociatedBundle.instInnerProductSpace` with their own real module structure.

## Main results

* {name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff)}`phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`:
  the translate by {forward_lean}`ã` is adapted to a unit spinor exactly when $`a = -2 \theta`.
* {name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection)}`covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection`:
  the connection form $`A + \pi^* \widetilde{(-2 \theta)}` induces the connection adapted to $`u`.
* {forward}`TauCeti.AssociatedBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`:
  the canonical connection of a smooth unit spinor exists as a connection form.
* {name}`TauCeti.AssociatedBundle`.
  {forward (full := TauCeti.AssociatedBundle.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff)}`inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`:
  it is the only central translate of $`A` with $`\langle \nabla u, u \rangle = 0`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection $`A_0`).
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra CovariantDerivative
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.AssociatedBundle

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) F]
  [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ F]
  [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ F]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) F]
  [IsIsometricSMul (spinCGroup (realCliffordForm n 0) hQ) F]
  [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, F) 1
    (spinCGroup (realCliffordForm n 0) hQ) F]
  (hk : ∀ (z : Circle) (w : F), spinCGroup.ofCircle _ hQ z • w = (z : ℂ) • w)
  (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
    (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
    (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
  {J : Π x, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x →L[ℝ]
    AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x}
  (hJ : ∀ x ψ, J x ψ = Complex.I • ψ)
  (u : Π x, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x)

include hk hJ in
/-- *The phase form of a spinor for a translated connection.* Translating a connection form
{lean}`A` by the central lift of a real one-form {lean}`a` adds $`\|u\|^2 a / 2` to the phase form
$`\langle i u, \nabla u \rangle` of a section {lean}`u` of a bundle of central weight one. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (a : SmoothForm IB B ℝ 1) (x : B) (v : TangentSpace IB x) :
    (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x v =
      (covariantDerivative A).phaseForm J u x v + ‖u x‖ ^ 2 * a.val x ![v] / 2 := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm 1
    (fun z w ↦ by rw [hk, zpow_one]) A a hJ, phaseForm_addOneForm_smulRightOneForm, hJ, norm_smul,
    Complex.norm_I, one_mul]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul, Int.cast_one]
  ring

include hk hJ in
/-- *Which translate is adapted to a unit spinor.* At a point where $`\|u\| = 1`, the translate of
{lean}`A` by the central lift of {lean}`a` makes $`\nabla u` orthogonal to $`i u`, its phase form
vanishing, exactly when $`a = -2 \theta` there, for the phase form $`\theta` of {lean}`u` for
{lean}`A`. -/
theorem phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (a : SmoothForm IB B ℝ 1) {x : B} (hu : ‖u x‖ = 1) :
    (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x = 0 ↔
      ∀ v : TangentSpace IB x, a.val x ![v] = -2 * (covariantDerivative A).phaseForm J u x v := by
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u, hu,
    zero_apply]
  constructor <;> intro h <;> linarith

include hk hJ in
/-- *The canonical connection of a unit spinor.* Let {lean}`θ` be a smooth one-form with the values
of the phase form $`\langle i u, \nabla^A u \rangle` of a section {lean}`u` of a bundle of central
weight one. Then the connection form $`A_0 = A + \pi^* \widetilde{(-2 \theta)}` induces on the
bundle the connection $`\nabla^A - \theta \otimes J` adapted to {lean}`u`
({name}`CovariantDerivative.unitSectionConnection`). For Taubes's canonical spinor $`u_0`, $`A_0` is
his canonical connection. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection
    (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v) :
    covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) =
      (covariantDerivative A).unitSectionConnection J u := by
  rw [covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_addOneForm_smulRightOneForm 1
    (fun z w ↦ by rw [hk, zpow_one]) A _ hJ,
    unitSectionConnection_eq_addOneForm_smulRightOneForm _ J u θ hθ, smul_smul]
  norm_num

include hk hJ in
/-- *The canonical connection does not depend on the reference connection.* For a section {lean}`u`
of unit spinors, let {lean}`θ` and {lean}`θ'` be smooth one-forms with the values of the phase forms
of {lean}`u` for {lean}`A` and for its translate $`A + \pi^* \tilde{a}` by the central lift of a
one-form {lean}`a`. Then the two canonical connection forms agree:
$`(A + \pi^* \tilde{a}) + \pi^* \widetilde{(-2 \theta')} = A + \pi^* \widetilde{(-2 \theta)}`. -/
theorem add_mpullback_proj_realDetLiftForm_add_mpullback_proj_realDetLiftForm_eq
    (hu : ∀ x, ‖u x‖ = 1) (a θ θ' : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v)
    (hθ' : ∀ x (v : TangentSpace IB x),
      θ'.val x ![v] = (covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ a))).phaseForm J u x v) :
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm n hQ a) +
      SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ')) =
    A + SmoothForm.mpullback (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ)) := by
  -- The phase form of the translate is `θ + a / 2`.
  have h : θ' = θ + (2⁻¹ : ℝ) • a := SmoothBundleForm.ext_eval₁ fun x v ↦ by
    rw [hθ', phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u,
      ← hθ, hu x]
    simp only [one_pow, one_mul, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
      Pi.smul_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h, smul_add, smul_smul, spinCGroup.realDetLiftForm_add, map_add,
    spinCGroup.realDetLiftForm_smul n hQ ((-2 : ℝ) * 2⁻¹), map_smul]
  module

include hk hJ in
/-- *The canonical connection of a smooth unit spinor exists as a connection form.* For a connection
form {lean}`A` on {lean}`P` and a smooth section {lean}`u` of a bundle of central weight one, the
phase form of {lean}`u` is a smooth one-form $`\theta`, and
$`A_0 = A + \pi^* \widetilde{(-2 \theta)}` is a connection form whose connection on the bundle is
the connection adapted to {lean}`u`. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection
    [FiniteDimensional ℝ EB] [FiniteDimensional ℂ F]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, F) ∞
      (spinCGroup (realCliffordForm n 0) hQ) F]
    (hA : PrincipalBundle.IsConnectionForm A)
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (u x))) :
    ∃ θ : SmoothForm IB B ℝ 1,
      (∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) ∧
      covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • θ))) =
      (covariantDerivative A).unitSectionConnection J u := by
  have : ContMDiffVectorBundle ∞ F (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F)
      IB :=
    contMDiffVectorBundle (𝕜 := ℝ) (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
  have : (covariantDerivative (F := F) A).ContMDiffCovariantDerivative (⊤ : ℕ∞) :=
    contMDiffCovariantDerivative_covariantDerivative hA ⊤
  -- `J` is the multiplication by `i`, a smooth endomorphism field.
  obtain rfl : J = fun x ↦ (Complex.smulIEquiv
      (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F x) : _ →L[ℝ] _) :=
    funext fun x ↦ ContinuousLinearMap.ext fun ψ ↦ (hJ x ψ).trans (Complex.smulIEquiv_apply ψ).symm
  obtain ⟨θ, hθ⟩ := (covariantDerivative A).exists_smoothForm_eq_phaseForm _ u
    contMDiff_smulIEquiv_bundle hu
  exact ⟨θ, hθ, hA.add_mpullback_proj_realDetLiftForm _,
    covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_unitSectionConnection hk A hJ u θ hθ⟩

include hk hJ in
/-- *Taubes's characterization of the canonical connection.* For a connection form {lean}`A`, a
differentiable section {lean}`u` of unit spinors of a bundle of central weight one and a one-form
{lean}`θ` with the values of the phase form of {lean}`u` for {lean}`A`, the translate
$`A + \pi^* \tilde{a}` of {lean}`A` by the central lift of a one-form {lean}`a` makes $`\nabla u`
Hermitian orthogonal to {lean}`u` everywhere exactly when $`a = -2 \theta`. -/
theorem inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    (hA : PrincipalBundle.IsConnectionForm A)
    (hu : MDifferentiable IB (IB.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (u x)))
    (hu₁ : ∀ x, ‖u x‖ = 1) (θ : SmoothForm IB B ℝ 1)
    (hθ : ∀ x (v : TangentSpace IB x), θ.val x ![v] = (covariantDerivative A).phaseForm J u x v)
    (a : SmoothForm IB B ℝ 1) :
    (∀ x (v : TangentSpace IB x), ⟪covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
        (spinCGroup.realDetLiftForm n hQ a)) u x v, u x⟫_ℂ = 0) ↔
      a = (-2 : ℝ) • θ := by
  set A' := A + SmoothForm.mpullback
    (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
    (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _) (spinCGroup.realDetLiftForm n hQ a)
  -- The phase form of `u` for the translate is `θ + a / 2`.
  have hphase (x : B) (v : TangentSpace IB x) :
      (covariantDerivative A').phaseForm J u x v = θ.val x ![v] + a.val x ![v] / 2 := by
    rw [phaseForm_covariantDerivative_add_mpullback_proj_realDetLiftForm_apply hk A hJ u, hu₁, hθ]
    ring
  constructor
  · intro h
    refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
    have him := (covariantDerivative A').phaseForm_apply_eq_im_inner J u hJ x v
    rw [hphase, ← inner_conj_symm, h x v, map_zero, Complex.zero_im] at him
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
    linarith
  · rintro rfl x v
    have : ContMDiffVectorBundle 1 F
        (AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P F) IB :=
      contMDiffVectorBundle (𝕜 := ℝ) (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
    refine (isMetricCompatible_covariantDerivative (hA.add_mpullback_proj_realDetLiftForm _)
      ).inner_complex_apply_self_eq_zero J u hJ (hu x) (.of_forall hu₁) ?_ v
    ext w
    rw [hphase]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul, zero_apply]
    ring

end TauCeti.AssociatedBundle
