/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.FubiniStudySphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fubini–Study area of a line in complex projective space

The coordinate line {forward_lean}`TauCeti.ComplexProjectiveSpace.coordinateLine n` of $`CP^{n+1}`
parametrizes the line $`X_2 = \cdots = X_{n+1} = 0` by the Riemann sphere,
$`z \mapsto [1 : z : 0 : \cdots : 0]` and $`\infty \mapsto [0 : 1 : 0 : \cdots : 0]`. This file
shows that it is holomorphic, and that it pulls the Fubini–Study form $`\omega_{FS}` of $`CP^{n+1}`
({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`) back to the Fubini–Study form of the
Riemann sphere ({name}`OnePoint.fubiniStudyForm`). Since that form has area $`1` on the standard
sphere, a line of $`CP^{n+1}` has Fubini–Study area $`1`: the integral of $`\omega_{FS}` over the
class of the line sphere {forward_lean}`TauCeti.ComplexProjectiveSpace.lineSquare n` in
$`\pi_2(CP^{n+1})` is $`1`. This is the normalization $`\omega_{FS}[\mathrm{line}] = 1` of the
Fubini–Study form: the symplectic area of the class of a line, the period of $`CP^{n+1}` with which
capped Hamiltonian Floer theory filters its Novikov coefficients. The other period of the same
class, its first Chern number, is the clutching number $`n + 2` of the tangent bundle on the line
sphere ({name}`TauCeti.ComplexProjectiveSpace.clutchingNumber_tangentSpace_lineSquare`).

* *Holomorphy.* Near a finite point the line is
  $`z \mapsto \operatorname{affineParam}(0, (z, 0, \ldots, 0))`, read through the affine chart of
  the Riemann sphere; near $`\infty` it is
  $`w \mapsto \operatorname{affineParam}(1, (w, 0, \ldots, 0))`, read through the inverted chart,
  since $`[1 : z : 0 : \cdots : 0] = [z^{-1} : 1 : 0 : \cdots : 0]` for $`z \ne 0`
  ({forward}`TauCeti.ComplexProjectiveSpace.contMDiff_coordinateLine`).
* *The pullback.* At a finite point $`z`, the Fubini–Study form of $`CP^{n+1}` in the chart
  $`X_0 \ne 0` is given by the Hermitian form
  $`(r \langle a, b\rangle - \langle a, w\rangle \langle w, b\rangle) / (\pi r^2)`,
  $`r = 1 + \sum |w_l|^2`
  ({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyHermitian_affineVector_insertZeroL`). Along the
  line $`w = (z, 0, \ldots, 0)` only tangent vectors $`a = b = (1, 0, \ldots, 0)` are seen, and the
  form gives $`((1 + |z|^2) - |z|^2) / (\pi (1 + |z|^2)^2) = 1 / (\pi (1 + |z|^2)^2)`, the density
  of the Fubini–Study form of the Riemann sphere. Two smooth forms which agree on the dense set of
  finite points are equal ({name}`TauCeti.SmoothBundleForm.eq_of_forall_mem_dense`), which gives
  {forward}`TauCeti.ComplexProjectiveSpace.mpullback_coordinateLine_fubiniStudyForm`.
* *The area.* By naturality of the integral over spheres ({name}`TauCeti.sphereIntegral_mpullback`),
  the integral of $`\omega_{FS}` over the line sphere is that of {name}`OnePoint.fubiniStudyForm`
  over the standard sphere of the Riemann sphere, which is $`1`
  ({name}`OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare`); hence
  {forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_lineSquare`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.contMDiff_coordinateLine`: the coordinate line is
  holomorphic; {forward}`TauCeti.ComplexProjectiveSpace.contMDiff_coordinateLine_real` is the same
  statement for the underlying real manifolds.
* {forward}`TauCeti.ComplexProjectiveSpace.mpullback_coordinateLine_fubiniStudyForm`: the coordinate
  line pulls the Fubini–Study form of $`CP^{n+1}` back to that of the Riemann sphere.
* {forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_lineSquare`: the
  Fubini–Study area of the class of a line is $`1`.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0,
  Section 2 (the Fubini–Study metric, normalized so that a line has area one).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Section 11.1 (the symplectic area and first Chern number of the line class of $`CP^n`).
-/

public section

open Bundle Filter Set Topology ComplexConjugate
open scoped Manifold OnePoint ContDiff Topology.Homotopy TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Holomorphy of the coordinate line -/

/-- The map $`z \mapsto \operatorname{affineParam}(k, (z, 0, \ldots, 0))` into $`CP^{n+1}` is
holomorphic. For $`k = 0` it is the parametrization $`z \mapsto [1 : z : 0 : \cdots : 0]` of the
finite part of the coordinate line, and for $`k = 1` it is $`w \mapsto [w : 1 : 0 : \cdots : 0]`,
the coordinate line read near $`\infty`.
-/
private theorem contMDiff_affineParam_single (k : Fin (n + 2)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      fun z : ℂ ↦ affineParam k (Pi.single 0 z : Fin (n + 1) → ℂ) :=
  ((contMDiff_affineChart_symm k ω).comp
    (contDiff_single (𝕜 := ℂ) (fun _ : Fin (n + 1) ↦ ℂ) ω 0).contMDiff).congr fun _ ↦
    (affineChart_symm_apply k _).symm

/-- *The coordinate line is holomorphic.* The map $`z \mapsto [1 : z : 0 : \cdots : 0]`,
$`\infty \mapsto [0 : 1 : 0 : \cdots : 0]` from the Riemann sphere to $`CP^{n+1}` is a holomorphic
map of complex manifolds. -/
theorem contMDiff_coordinateLine :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω (coordinateLine n) := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    -- Near `∞`, the line read through the inverted chart is `w ↦ [w : 1 : 0 : ⋯ : 0]`.
    have hev : ⇑(coordinateLine n) =ᶠ[𝓝 (∞ : OnePoint ℂ)]
        (fun w : ℂ ↦ affineParam 1 (Pi.single 0 w : Fin (n + 1) → ℂ)) ∘ OnePoint.invChart := by
      filter_upwards [OnePoint.invChart.open_source.mem_nhds (by simp)] with x hx
      induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        have hz : z ≠ 0 := by rintro rfl; simp at hx
        simp [affineParam_zero_single_eq hz]
    exact ((contMDiff_affineParam_single 1 _).comp _
      (contMDiffAt_of_mem_maximalAtlas OnePoint.invChart_mem_maximalAtlas
        (by simp))).congr_of_eventuallyEq hev
  | coe z =>
    -- Near a finite point, the line read through the affine chart is `z ↦ [1 : z : 0 : ⋯ : 0]`.
    have hev : ⇑(coordinateLine n) =ᶠ[𝓝 (z : OnePoint ℂ)]
        (fun w : ℂ ↦ affineParam 0 (Pi.single 0 w : Fin (n + 1) → ℂ)) ∘ OnePoint.affineChart := by
      filter_upwards [OnePoint.affineChart.open_source.mem_nhds (by simp)] with x hx
      induction x using OnePoint.rec with
      | infty => simp at hx
      | coe z => simp
    exact ((contMDiff_affineParam_single 0 _).comp _
      (contMDiffAt_of_mem_maximalAtlas OnePoint.affineChart_mem_maximalAtlas
        (by simp))).congr_of_eventuallyEq hev

/-- The coordinate line is a smooth map of the underlying real manifolds, of every order. -/
theorem contMDiff_coordinateLine_real {r : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) r (coordinateLine n) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((contMDiff_coordinateLine (n := n)).restrictScalars ℝ).of_le le_top

/-! ### The pullback of the Fubini–Study form -/

/-- At a finite point {lean}`z`, the derivative of the coordinate line, read in the affine chart of
the Riemann sphere, is the derivative of the chart parametrization {lean}`affineParam 0` at
$`(z, 0, \ldots, 0)` on the vector $`(v, 0, \ldots, 0)`. -/
private theorem mfderiv_coordinateLine_coe (z v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (coordinateLine n) (z : OnePoint ℂ) v =
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (affineParam 0)
        (Pi.single 0 z : Fin (n + 1) → ℂ) (Pi.single 0 v : Fin (n + 1) → ℂ) := by
  have hcoe := OnePoint.hasMFDerivAt_coe z
  have hline : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (coordinateLine n) z :=
    (contMDiff_coordinateLine_real (r := 1) _).mdifferentiableAt one_ne_zero
  have hparam : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (affineParam 0)
      (Pi.single 0 z : Fin (n + 1) → ℂ) :=
    (contMDiff_affineParam_real 0 1 _).mdifferentiableAt one_ne_zero
  have hsingle := hasFDerivAt_single (𝕜 := ℝ) (E := fun _ : Fin (n + 1) ↦ ℂ) (i := 0) z
  -- On `ℂ`, the coordinate line is the chart parametrization composed with `z ↦ (z, 0, …, 0)`.
  have hcomp : (coordinateLine n ∘ ((↑) : ℂ → OnePoint ℂ)) =
      affineParam 0 ∘ fun x : ℂ ↦ (Pi.single 0 x : Fin (n + 1) → ℂ) :=
    funext coordinateLine_coe
  have h₁ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (coordinateLine n ∘ ((↑) : ℂ → OnePoint ℂ))
      z v : Fin (n + 1) → ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (coordinateLine n) (z : OnePoint ℂ) v := by
    rw [mfderiv_comp z hline hcoe.mdifferentiableAt, hcoe.mfderiv]
    -- The tangent space of `ℂ` at `z` is `ℂ` itself, so the composite with the identity of `ℂ`
    -- applies `mfderiv (coordinateLine n) z` to `v`.
    rfl
  have h₂ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
      (affineParam 0 ∘ fun x : ℂ ↦ (Pi.single 0 x : Fin (n + 1) → ℂ)) z v : Fin (n + 1) → ℂ) =
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (affineParam 0)
          (Pi.single 0 z : Fin (n + 1) → ℂ) (Pi.single 0 v : Fin (n + 1) → ℂ) := by
    rw [mfderiv_comp z hparam hsingle.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hsingle.fderiv]
    refine congrArg (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) (affineParam 0)
      (Pi.single 0 z : Fin (n + 1) → ℂ)) ?_
    -- `NormedSpace.fromTangentSpace` is the identity of the model space.
    change ContinuousLinearMap.pi (Pi.single 0 (ContinuousLinearMap.id ℝ ℂ)) v =
      (Pi.single 0 v : Fin (n + 1) → ℂ)
    funext j
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  rw [← h₁, ← h₂, hcomp]

/-- At a finite point {lean}`z`, the Fubini–Study form of $`CP^{n+1}` pulled back along the
coordinate line is $`\operatorname{Im}(\operatorname{conj}(v) \cdot w) / (\pi (1 + |z|^2)^2)`, the
Fubini–Study form of the Riemann sphere. -/
private theorem eval₂_mpullback_coordinateLine_fubiniStudyForm_coe (z v w : ℂ) :
    SmoothBundleForm.eval₂
        (SmoothForm.mpullback (coordinateLine n) contMDiff_coordinateLine_real
          (fubiniStudyForm (n + 1))) (z : OnePoint ℂ) v w =
      OnePoint.fubiniStudyDensity z * (conj v * w).im := by
  refine (SmoothForm.eval₂_mpullback _ _ _ _ v w).trans ?_
  rw [mfderiv_coordinateLine_coe z v, mfderiv_coordinateLine_coe z w, coordinateLine_coe]
  refine (SmoothForm.eval₂_mpullback (affineParam 0) (contMDiff_affineParam_real 0 _) _ _ _
    _).symm.trans ?_
  refine (eval₂_mpullback_affineParam_fubiniStudyForm 0 (Pi.single 0 z) (Pi.single 0 v)
    (Pi.single 0 w)).trans ?_
  -- Along `(z, 0, …, 0)` only the entries in position `0` contribute to the sums.
  have hsum (a b : ℂ) : ∑ l, conj ((Pi.single 0 a : Fin (n + 1) → ℂ) l) *
      (Pi.single 0 b : Fin (n + 1) → ℂ) l = conj a * b := by
    rw [Finset.sum_eq_single 0 (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp
  have hnorm : ∑ l, ‖(Pi.single 0 z : Fin (n + 1) → ℂ) l‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Finset.sum_eq_single 0 (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp
  rw [fubiniStudyHermitian_affineVector_insertZeroL, hsum, hsum, hsum, hnorm,
    OnePoint.fubiniStudyDensity_def]
  -- The numerator is `(1 + |z|²) conj v w - |z|² conj v w = conj v w`.
  have hnum : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) * (conj v * w) - conj v * z * (conj z * w) = conj v * w := by
    rw [show conj v * z * (conj z * w) = (conj z * z) * (conj v * w) by ring, Complex.conj_mul']
    push_cast
    ring
  rw [hnum, Complex.div_ofReal_im, div_eq_inv_mul]

/-- *The coordinate line pulls the Fubini–Study form back to the Fubini–Study form.* Along the
coordinate line $`z \mapsto [1 : z : 0 : \cdots : 0]` of $`CP^{n+1}`, the Fubini–Study form of
$`CP^{n+1}` pulls back to the Fubini–Study form of the Riemann sphere. -/
@[simp]
theorem mpullback_coordinateLine_fubiniStudyForm :
    SmoothForm.mpullback (coordinateLine n) contMDiff_coordinateLine_real
        (fubiniStudyForm (n + 1)) = OnePoint.fubiniStudyForm := by
  -- The two forms agree at the finite points, which are dense in the Riemann sphere.
  refine SmoothBundleForm.eq_of_forall_mem_dense OnePoint.denseRange_coe ?_
  rintro _ ⟨z, rfl⟩
  refine SmoothBundleForm.apply_eq_of_eval₂_eq fun (v w : ℂ) ↦ ?_
  rw [eval₂_mpullback_coordinateLine_fubiniStudyForm_coe, OnePoint.eval₂_fubiniStudyForm_coe]

/-! ### The area of a line -/

/-- *A line has Fubini–Study area $`1`.* The integral of the Fubini–Study form of $`CP^{n+1}` over
the class of the line sphere {lean}`lineSquare n` in $`\pi_2(CP^{n+1}, [0 : 1 : 0 : \cdots : 0])` is
$`1`. On the same class the first Chern number of the tangent bundle is $`n + 2`
({name}`TauCeti.ComplexProjectiveSpace.clutchingNumber_tangentSpace_lineSquare`). -/
theorem sphereIntegral_fubiniStudyForm_lineSquare :
    sphereIntegral (fubiniStudyForm (n + 1)).val (affineParam 1 0) ⟦lineSquare n⟧ = 1 := by
  -- Naturality of the integral, with the base point `coordinateLine n ∞ = affineParam 1 0`.
  have hnat : ∀ y (hy : coordinateLine n ∞ = y),
      sphereIntegral (fubiniStudyForm (n + 1)).val y
          (HomotopyGroup.map (coordinateLine n) hy ⟦riemannSphereSquare⟧) =
        sphereIntegral (SmoothForm.mpullback (coordinateLine n) contMDiff_coordinateLine_real
          (fubiniStudyForm (n + 1))).val ∞ ⟦riemannSphereSquare⟧ := by
    rintro _ rfl
    rw [SmoothForm.coe_mpullback]
    exact (sphereIntegral_mpullback contMDiff_coordinateLine_real
      (isSmoothForm_fubiniStudyForm (n + 1)) (mextDeriv_fubiniStudyForm (n + 1)) _).symm
  -- The line sphere is the image of the standard sphere of the Riemann sphere.
  rw [mk_lineSquare_eq_map, hnat _ coordinateLine_infty, mpullback_coordinateLine_fubiniStudyForm,
    OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare]

/-- *The generator of $`\pi_2(CP^{n+1})` has Fubini–Study area $`1`*: it is the class of the
coordinate line ({name}`TauCeti.ComplexProjectiveSpace.pi2MulEquivInt_symm_ofAdd_one`). -/
@[simp]
theorem sphereIntegral_fubiniStudyForm_pi2MulEquivInt_symm_ofAdd_one :
    sphereIntegral (fubiniStudyForm (n + 1)).val (mk (n + 1) (affineUnitVector 1 0))
      ((pi2MulEquivInt (affineUnitVector 1 0) n.add_one_ne_zero).symm
        (Multiplicative.ofAdd 1)) = 1 := by
  rw [pi2MulEquivInt_symm_ofAdd_one]
  exact (apply_lineClass n fun y a ↦ sphereIntegral (fubiniStudyForm (n + 1)).val y a).trans
    sphereIntegral_fubiniStudyForm_lineSquare

end TauCeti.ComplexProjectiveSpace
