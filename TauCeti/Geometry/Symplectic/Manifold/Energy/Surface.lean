/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.TwoForm.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.Energy
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a map from a surface

Let $`(C, j)` be a surface with an almost complex structure, $`X` a manifold with a smooth two-form
$`\operatorname{form}` and an almost complex structure $`J`, and $`u : C \to X`. The energy of $`u`
is half the integral of $`|\operatorname{du}|^2`, measured with the metric
$`g(v, w) = \operatorname{form}(v, J(w))` on $`X` and a conformal metric on $`C`; it does not depend
on the conformal metric. This file defines it without choosing one. The *energy form* of $`u`
({forward}`TauCeti.SmoothTwoForm.energyForm`) is the top form

$`\varepsilon_u(v, w) = \frac{1}{2} (\operatorname{form}(\operatorname{du}(j(v)), J(\operatorname{du}(w))) - \operatorname{form}(\operatorname{du}(j(w)), J(\operatorname{du}(v))))`

on $`C` ({forward}`TauCeti.SmoothTwoForm.energyForm_apply`). On a frame $`(e, j(e))` it is
$`\frac{1}{2} (\operatorname{form}(\operatorname{du}(e), J(\operatorname{du}(e))) + \operatorname{form}(\operatorname{du}(j(e)), J(\operatorname{du}(j(e)))))`
({forward}`TauCeti.SmoothTwoForm.energyForm_apply_frame`), half the energy density
{name}`TauCeti.SmoothTwoForm.stdComplexLineEnergyDensity` of $`\operatorname{du}` read in the frame.
Since $`C` is two-dimensional, the energy form depends only on the quadratic form
$`v \mapsto \operatorname{form}(v, J(v))`, so it is the same for the symmetrization of
$`\operatorname{form}(\cdot, J \cdot)`, the metric associated with a taming form. On a surface
oriented so that the frames $`(e, j(e))` are positive, the *energy* of $`u`
({forward}`TauCeti.SmoothTwoForm.energy`) is the integral of its energy form.

* *The energy identity.* Where $`u` is pseudoholomorphic, its energy form is
  $`u^* \operatorname{form}`
  ({forward}`TauCeti.SmoothTwoForm.energyForm_eq_mpullback_of_isPseudoholomorphicAt`), so the energy
  of a pseudoholomorphic map is its symplectic area $`\int_C u^* \operatorname{form}`
  ({forward}`TauCeti.SmoothTwoForm.energy_eq_integralTopForm_mpullback`). No relation between
  $`\operatorname{form}` and $`J` is needed.
* *Positivity.* Under tameness the energy is nonnegative
  ({forward}`TauCeti.SmoothTwoForm.Tames.energy_nonneg`). For a $`C^1` map from a compact surface it
  vanishes exactly when $`\operatorname{du} = 0`
  ({forward}`TauCeti.SmoothTwoForm.Tames.energy_eq_zero_iff`), and then $`u` is constant on a
  connected surface ({forward}`TauCeti.SmoothTwoForm.Tames.apply_eq_of_energy_eq_zero`).
* *The Wirtinger inequality.* For a compatible pair, the symplectic area of a $`C^1` map from a
  compact surface is at most its energy
  ({forward}`TauCeti.SmoothTwoForm.Compatible.integralTopForm_mpullback_le_energy`), with equality
  exactly for pseudoholomorphic maps
  ({forward}`TauCeti.SmoothTwoForm.Compatible.energy_eq_integralTopForm_mpullback_iff`).
* *Changes of domain.* The energy form is natural under pseudoholomorphic maps of surfaces
  ({forward}`TauCeti.SmoothTwoForm.energyForm_comp_apply`). Hence the energy is invariant under
  pseudoholomorphic diffeomorphisms ({forward}`TauCeti.SmoothTwoForm.energy_comp_diffeomorph`), and
  precomposing a smooth map, pseudoholomorphic or not, with a proper pseudoholomorphic map
  multiplies its energy by the degree ({forward}`TauCeti.SmoothTwoForm.energy_comp_eq_degree_mul`).

The energy form of a $`C^n` map is $`C^m` for $`m + 1 \le n`
({forward}`TauCeti.SmoothTwoForm.isSmoothForm_energyForm`), because each value
$`\operatorname{form}(\operatorname{du}(P), J(\operatorname{du}(Q)))` on two $`C^m` tangent fields
is $`C^m` ({forward}`TauCeti.SmoothTwoForm.contMDiffAt_eval₂_mfderiv`). In particular it is
continuous for a $`C^1` map, so it is integrable on a compact surface; the integral statements about
compact surfaces rest on this. For a smooth map it is smooth, which is what the degree formula
needs. The comparison of $`\int_C u^* \operatorname{form}` with the pairing of
$`[\operatorname{form}]` with the homology class of $`u` is a de Rham comparison not made here.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (the energy of a map from a Riemann surface, and
  the energy identity of Lemma 2.2.1).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C]

/-- The *energy form* of a map {lean}`u` from a surface $`(C, j)` into {lean}`X`: the top form
$`\varepsilon_u(v, w) = \frac{1}{2} (\operatorname{form}(\operatorname{du}(j(v)), J(\operatorname{du}(w))) - \operatorname{form}(\operatorname{du}(j(w)), J(\operatorname{du}(v))))`
({forward}`TauCeti.SmoothTwoForm.energyForm_apply`). It is the polarization
$`\frac{1}{2} ((A + K)^* \operatorname{form} - A^* \operatorname{form} - K^* \operatorname{form})`
of the pullbacks of {lean}`form` along $`A = du \circ j` and $`K = J \circ du`. On a frame
$`(e, j(e))` of a tangent plane it is half the energy density of $`\operatorname{du}`
({forward}`TauCeti.SmoothTwoForm.energyForm_apply_frame`). -/
def energyForm (form : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (j : SmoothAlmostComplexStructure I' C) (u : C → X) : RoughForm I' C ℝ 2 := fun c ↦
  (2⁻¹ : ℝ) • ((form.val (u c)).compContinuousLinearMap
      ((mfderiv I' I u c).comp (j.toEndomorphism c) + (J.toEndomorphism (u c)).comp
        (mfderiv I' I u c)) -
    (form.val (u c)).compContinuousLinearMap ((mfderiv I' I u c).comp (j.toEndomorphism c)) -
    (form.val (u c)).compContinuousLinearMap ((J.toEndomorphism (u c)).comp (mfderiv I' I u c)))

variable {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {j : SmoothAlmostComplexStructure I' C} {u : C → X}

/-- The energy form evaluates on $`(v, w)` to
$`\frac{1}{2} (\operatorname{form}(\operatorname{du}(j(v)), J(\operatorname{du}(w))) - \operatorname{form}(\operatorname{du}(j(w)), J(\operatorname{du}(v))))`.
-/
@[simp]
theorem energyForm_apply (c : C) (v w : TangentSpace I' c) :
    form.energyForm J j u c ![v, w] = 2⁻¹ *
      (SmoothBundleForm.eval₂ form (u c) (mfderiv I' I u c (j c v))
          (J (u c) (mfderiv I' I u c w)) -
        SmoothBundleForm.eval₂ form (u c) (mfderiv I' I u c (j c w))
          (J (u c) (mfderiv I' I u c v))) := by
  simp only [energyForm, _root_.smul_apply, _root_.sub_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  congr 1
  have key (a b : TangentSpace I (u c)) :
      form.val (u c) ![a, b] = form.bilinFormAt (u c) a b := by
    rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  have hcomp (L : TangentSpace I' c →L[ℝ] TangentSpace I (u c)) :
      ⇑L ∘ ![v, w] = ![L v, L w] := by
    ext i
    fin_cases i <;> rfl
  simp only [hcomp, key, add_apply, ContinuousLinearMap.comp_apply, map_add, LinearMap.add_apply]
  rw [← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
  -- Expanding `(A + K)^* form - A^* form - K^* form` leaves `form(A v, K w) + form(K v, A w)`.
  have halt := LinearMap.IsAlt.neg (SmoothForm.isAlt_bilinFormAt form (u c))
    (mfderiv I' I u c (j.toEndomorphism c w)) (J.toEndomorphism (u c) (mfderiv I' I u c v))
  linarith

/-- On a frame $`(e, j(e))`, the energy form is
$`\frac{1}{2} (\operatorname{form}(\operatorname{du}(e), J(\operatorname{du}(e))) + \operatorname{form}(\operatorname{du}(j(e)), J(\operatorname{du}(j(e)))))`,
half the sum of the squared lengths of $`\operatorname{du}(e)` and $`\operatorname{du}(j(e))` for
the metric $`\operatorname{form}(\cdot, J \cdot)`. -/
theorem energyForm_apply_frame (c : C) (e : TangentSpace I' c) :
    form.energyForm J j u c ![e, j c e] = 2⁻¹ *
      (SmoothBundleForm.eval₂ form (u c) (mfderiv I' I u c e) (J (u c) (mfderiv I' I u c e)) +
        SmoothBundleForm.eval₂ form (u c) (mfderiv I' I u c (j c e))
          (J (u c) (mfderiv I' I u c (j c e)))) := by
  rw [energyForm_apply, j.apply_apply]
  simp only [map_neg, ← SmoothForm.bilinFormAt_apply, LinearMap.neg_apply]
  ring

/-- The value of the energy form on a frame $`(e, j(e))` is half the energy density of the map
$`(s, t) \mapsto \operatorname{du}(s \cdot e + t \cdot j(e))` from the standard complex line. -/
theorem energyForm_apply_frame_eq_stdComplexLineEnergyDensity (c : C) (e : TangentSpace I' c) :
    form.energyForm J j u c ![e, j c e] = 2⁻¹ * form.stdComplexLineEnergyDensity J (u c)
      ((mfderiv I' I u c).toLinearMap ∘ₗ
        (LinearMap.toSpanSingleton ℝ _ e).coprod (LinearMap.toSpanSingleton ℝ _ (j c e))) := by
  rw [energyForm_apply_frame, stdComplexLineEnergyDensity_def]
  simp [stdComplexLineReal, stdComplexLineImag]

omit [IsManifold I ∞ X] in
/-- The map $`(s, t) \mapsto \operatorname{du}(s \cdot e + t \cdot j(e))` sends the real unit
$`(1, 0)` to $`\operatorname{du}(e)`. -/
private theorem frameMap_apply_stdComplexLineReal (c : C) (e : TangentSpace I' c) :
    ((mfderiv I' I u c).toLinearMap ∘ₗ
      (LinearMap.toSpanSingleton ℝ _ e).coprod (LinearMap.toSpanSingleton ℝ _ (j c e)))
        stdComplexLineReal = mfderiv I' I u c e := by
  simp [stdComplexLineReal]

omit [IsManifold I ∞ X] in
/-- The map $`(s, t) \mapsto \operatorname{du}(s \cdot e + t \cdot j(e))` sends the imaginary unit
$`(0, 1)` to $`\operatorname{du}(j(e))`. -/
private theorem frameMap_apply_stdComplexLineImag (c : C) (e : TangentSpace I' c) :
    ((mfderiv I' I u c).toLinearMap ∘ₗ
      (LinearMap.toSpanSingleton ℝ _ e).coprod (LinearMap.toSpanSingleton ℝ _ (j c e)))
        stdComplexLineImag = mfderiv I' I u c (j c e) := by
  simp [stdComplexLineImag]

/-- *The energy form of a pseudoholomorphic map is the pulled-back form.* At a point {lean}`c` of a
surface where {lean}`u` is pseudoholomorphic, the energy form of {lean}`u` is
$`u^* \operatorname{form}`. Both are top forms on the tangent plane at {lean}`c`, and they agree on
a frame $`(e, j(e))`, where both equal
$`\operatorname{form}(\operatorname{du}(e), J(\operatorname{du}(e)))`. No relation between
{lean}`form` and {lean}`J` is needed. -/
theorem energyForm_eq_mpullback_of_isPseudoholomorphicAt {c : C}
    (hc : finrank ℝ (TangentSpace I' c) = 2) (hu : IsPseudoholomorphicAt j J u c) :
    form.energyForm J j u c = mpullback I' I u form.val c := by
  have : FiniteDimensional ℝ (TangentSpace I' c) := Module.finite_of_finrank_eq_succ hc
  obtain ⟨e, he⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ) (M := TangentSpace I' c)).1
    (by omega)
  -- Both top forms on the plane are determined by their values on the frame `(e, j e)`.
  refine j.eq_of_apply_frame_eq he hc ?_
  have halt := LinearMap.IsAlt.neg (SmoothForm.isAlt_bilinFormAt form (u c))
    (J (u c) (mfderiv I' I u c e)) (mfderiv I' I u c e)
  rw [energyForm_apply_frame, mpullback_apply_pair, hu.mfderiv_apply_commute, J.apply_apply,
    ← SmoothBundleForm.eval₂_apply]
  simp only [← SmoothForm.bilinFormAt_apply, map_neg] at halt ⊢
  linarith

/-- Under tameness, the energy form is nonnegative on every frame $`(e, j(e))`. -/
theorem Tames.energyForm_apply_frame_nonneg (htame : form.Tames J) (c : C)
    (e : TangentSpace I' c) : 0 ≤ form.energyForm J j u c ![e, j c e] := by
  rw [energyForm_apply_frame_eq_stdComplexLineEnergyDensity]
  exact mul_nonneg (by norm_num) (htame.stdComplexLineEnergyDensity_nonneg _ _)

/-- Under tameness, the energy form is positive on a frame $`(e, j(e))` with $`du e \ne 0`. -/
theorem Tames.energyForm_apply_frame_pos (htame : form.Tames J) {c : C}
    {e : TangentSpace I' c} (he : mfderiv I' I u c e ≠ 0) :
    0 < form.energyForm J j u c ![e, j c e] := by
  rw [energyForm_apply_frame_eq_stdComplexLineEnergyDensity]
  refine mul_pos (by norm_num) (htame.stdComplexLineEnergyDensity_pos _ fun h ↦ he ?_)
  simpa [stdComplexLineReal] using LinearMap.congr_fun h stdComplexLineReal

/-- *The pointwise Wirtinger inequality for a map from a surface.* For a compatible pair, the
pulled-back form $`u^* \operatorname{form}` is at most the energy form on every frame $`(e, j(e))`.
-/
theorem Compatible.mpullback_apply_frame_le_energyForm_apply_frame (hcompat : form.Compatible J)
    (c : C) (e : TangentSpace I' c) :
    mpullback I' I u form.val c ![e, j c e] ≤ form.energyForm J j u c ![e, j c e] := by
  have h := hcompat.two_mul_twoForm_le_stdComplexLineEnergyDensity (u c)
    ((mfderiv I' I u c).toLinearMap ∘ₗ
      (LinearMap.toSpanSingleton ℝ _ e).coprod (LinearMap.toSpanSingleton ℝ _ (j c e)))
  rw [frameMap_apply_stdComplexLineReal, frameMap_apply_stdComplexLineImag] at h
  rw [energyForm_apply_frame_eq_stdComplexLineEnergyDensity, mpullback_apply_pair,
    ← SmoothBundleForm.eval₂_apply]
  linarith

/-- *The equality case of the pointwise Wirtinger inequality.* For a compatible pair, the energy
form and $`u^* \operatorname{form}` agree on a frame $`(e, j(e))` exactly when
$`\operatorname{du}(j(e)) = J(\operatorname{du}(e))`. -/
theorem Compatible.energyForm_apply_frame_eq_mpullback_apply_frame_iff
    (hcompat : form.Compatible J) (c : C) (e : TangentSpace I' c) :
    form.energyForm J j u c ![e, j c e] = mpullback I' I u form.val c ![e, j c e] ↔
      mfderiv I' I u c (j c e) = J (u c) (mfderiv I' I u c e) := by
  -- Wirtinger's equality case for the frame map `F = du ∘ (s, t) ↦ s • e + t • j e`: equality
  -- holds exactly when `F` is complex-linear, i.e. `F (0, 1) = J F (1, 0)`.
  have h := (hcompat.stdComplexLineEnergyDensity_eq_two_mul_twoForm_iff (u c)
    ((mfderiv I' I u c).toLinearMap ∘ₗ
      (LinearMap.toSpanSingleton ℝ _ e).coprod (LinearMap.toSpanSingleton ℝ _ (j c e)))).trans
    (isComplexLinearMap_stdComplexLine_iff _)
  simp only [frameMap_apply_stdComplexLineReal, frameMap_apply_stdComplexLineImag,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  rw [energyForm_apply_frame_eq_stdComplexLineEnergyDensity, mpullback_apply_pair,
    ← SmoothBundleForm.eval₂_apply, ← h]
  constructor <;> intro h' <;> linarith

/-- Along a $`C^n` map {lean}`u`, the function
$`y \mapsto \operatorname{form}(\operatorname{du}(P(y)), J(\operatorname{du}(Q(y))))` of two tangent
fields {lean}`P` and {lean}`Q` that are $`C^m` at {lean}`x` is $`C^m` at {lean}`x`, whenever
$`m + 1 \le n`. -/
theorem contMDiffAt_eval₂_mfderiv {m n : WithTop ℕ∞} [ENat.LEInfty m] (hu : ContMDiff I' I n u)
    (hmn : m + 1 ≤ n) {x : C} {P Q : ∀ y, TangentSpace I' y}
    (hP : ContMDiffAt I' I'.tangent m (fun y ↦ (⟨y, P y⟩ : TangentBundle I' C)) x)
    (hQ : ContMDiffAt I' I'.tangent m (fun y ↦ (⟨y, Q y⟩ : TangentBundle I' C)) x) :
    ContMDiffAt I' 𝓘(ℝ) m (fun y ↦ SmoothBundleForm.eval₂ form (u y) (mfderiv I' I u y (P y))
      (J (u y) (mfderiv I' I u y (Q y)))) x := by
  -- The images of the tangent fields under `du`, and the image of the second under `J`.
  have hdu {W : ∀ y, TangentSpace I' y}
      (hW : ContMDiffAt I' I'.tangent m (fun y ↦ (⟨y, W y⟩ : TangentBundle I' C)) x) :
      ContMDiffAt I' I.tangent m
        (fun y ↦ (⟨u y, mfderiv I' I u y (W y)⟩ : TangentBundle I X)) x :=
    (hu.contMDiff_tangentMap hmn).contMDiffAt.comp x hW
  have hJdu : ContMDiffAt I' I.tangent m
      (fun y ↦ (⟨u y, J (u y) (mfderiv I' I u y (Q y))⟩ : TangentBundle I X)) x :=
    (((J.toEndomorphism.contMDiff (u x)).of_le ENat.LEInfty.out).comp x
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp x (hdu hQ))).clm_bundle_apply (hdu hQ)
  exact (Bundle.Trivial.contMDiffAt_mk_iff.1
    (SmoothBundleForm.contMDiffAt_eval₂ form (hdu hP) hJdu)).2

/-- *Regularity of the energy form.* The energy form of a $`C^n` map is $`C^m` whenever
$`m + 1 \le n`; in particular it is continuous for a $`C^1` map and smooth for a smooth map. -/
theorem isSmoothForm_energyForm [FiniteDimensional ℝ E'] {m n : WithTop ℕ∞} [ENat.LEInfty m]
    (hu : ContMDiff I' I n u) (hmn : m + 1 ≤ n) :
    IsSmoothForm I' m (form.energyForm J j u) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  -- The frame fields `y ↦ e.symmL y a` of the tangent trivialization `e` at `x`, and their
  -- images under `j`.
  have hV (a : E') : ContMDiffAt I' I'.tangent m
      (fun y ↦ (⟨y, (trivializationAt E' (TangentSpace I') x).symmL ℝ y a⟩ :
        TangentBundle I' C)) x :=
    ((trivializationAt E' (TangentSpace I') x).contMDiffOn_section_symmL subset_rfl
      contMDiffOn_const).contMDiffAt
      ((trivializationAt E' (TangentSpace I') x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E' (TangentSpace I') x))
  have hjV (a : E') : ContMDiffAt I' I'.tangent m
      (fun y ↦ (⟨y, j y ((trivializationAt E' (TangentSpace I') x).symmL ℝ y a)⟩ :
        TangentBundle I' C)) x :=
    ((j.toEndomorphism.contMDiff x).of_le ENat.LEInfty.out).clm_bundle_apply (hV a)
  have hfr (y : C) : ⇑((trivializationAt E' (TangentSpace I') x).symmL ℝ y) ∘ v =
      ![(trivializationAt E' (TangentSpace I') x).symmL ℝ y (v 0),
        (trivializationAt E' (TangentSpace I') x).symmL ℝ y (v 1)] := by
    ext i
    fin_cases i <;> rfl
  simp only [hfr, energyForm_apply]
  exact ((contDiff_const (c := (2⁻¹ : ℝ))).mul contDiff_id).comp_contMDiffAt
    ((contMDiffAt_eval₂_mfderiv hu hmn (hjV (v 0)) (hV (v 1))).sub
      (contMDiffAt_eval₂_mfderiv hu hmn (hjV (v 1)) (hV (v 0))))

/-! ### The energy of a map from an oriented surface -/

variable [FiniteDimensional ℝ E'] {o : Manifold.Orientation I' C (Fin 2)}

/-- The *energy* of a map {lean}`u` from an oriented surface $`(C, j)` into {lean}`X`: the integral
of its energy form {name}`TauCeti.SmoothTwoForm.energyForm` against the orientation {lean}`o`. For a
compact surface oriented so that the frames $`(e, j(e))` are positive and a $`C^1` map, this is half
the integral of $`|\operatorname{du}|^2`. As for every top-form integral, it is $`0` when the energy
form is not integrable. -/
def energy (form : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (j : SmoothAlmostComplexStructure I' C) (o : Manifold.Orientation I' C (Fin 2)) (u : C → X) :
    ℝ :=
  integralTopForm o (form.energyForm J j u)

/-- Unfolding the energy into the integral of the energy form. -/
theorem energy_def : form.energy J j o u = integralTopForm o (form.energyForm J j u) :=
  (rfl)

/-- *The energy identity.* The energy of a pseudoholomorphic map from an oriented surface is its
symplectic area $`\int_C u^* \operatorname{form}`. No relation between {lean}`form` and {lean}`J` is
needed. -/
theorem energy_eq_integralTopForm_mpullback (hhol : ∀ c, IsPseudoholomorphicAt j J u c) :
    form.energy J j o u = integralTopForm o (mpullback I' I u form.val) := by
  rw [energy, show form.energyForm J j u = mpullback I' I u form.val from funext fun c ↦
    energyForm_eq_mpullback_of_isPseudoholomorphicAt (by simpa using o.finrank_tangentSpace_eq c)
      (hhol c)]

/-- *Nonnegativity of energy.* Under tameness, the energy of every map from a surface oriented
so that the frames $`(e, j(e))` are positive is nonnegative. -/
theorem Tames.energy_nonneg (htame : form.Tames J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c) :
    0 ≤ form.energy J j o u :=
  integralTopForm_nonneg o fun c b hb ↦
    j.apply_basis_nonneg_of_forall_nonneg (ho c) (htame.energyForm_apply_frame_nonneg c) b hb

section Compact

variable [CompactSpace C]

/-- *The Wirtinger inequality for maps from a closed surface.* For a compatible pair, the symplectic
area $`\int_C u^* \operatorname{form}` of a $`C^1` map from a compact surface, oriented so that the
frames $`(e, j(e))` are positive, is at most its energy. -/
theorem Compatible.integralTopForm_mpullback_le_energy (hcompat : form.Compatible J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    integralTopForm o (mpullback I' I u form.val) ≤ form.energy J j o u :=
  j.integralTopForm_le_of_forall_le_of_compactSpace ho (isSmoothForm_mpullback hu)
    (isSmoothForm_energyForm hu le_rfl) hcompat.mpullback_apply_frame_le_energyForm_apply_frame

/-- *The equality case of the Wirtinger inequality.* For a compatible pair, a $`C^1` map from a
compact surface, oriented so that the frames $`(e, j(e))` are positive, has energy equal to its
symplectic area exactly when it is pseudoholomorphic. -/
theorem Compatible.energy_eq_integralTopForm_mpullback_iff (hcompat : form.Compatible J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    form.energy J j o u = integralTopForm o (mpullback I' I u form.val) ↔
      ∀ c, IsPseudoholomorphicAt j J u c := by
  refine ⟨fun h c ↦ isPseudoholomorphicAt_iff_mfderiv.2
    ⟨(hu c).mdifferentiableAt one_ne_zero, fun e ↦ ?_⟩, energy_eq_integralTopForm_mpullback⟩
  -- Equal integrals force the energy form and `u^* form` to agree on every frame.
  rw [energy_def, eq_comm, j.integralTopForm_eq_iff_of_forall_le_of_compactSpace ho
    (isSmoothForm_mpullback hu) (isSmoothForm_energyForm hu le_rfl)
    hcompat.mpullback_apply_frame_le_energyForm_apply_frame] at h
  exact (hcompat.energyForm_apply_frame_eq_mpullback_apply_frame_iff c e).1 (h c e).symm

/-- *Zero energy.* Under tameness, a $`C^1` map from a compact surface, oriented so that the frames
$`(e, j(e))` are positive, has zero energy exactly when its differential vanishes everywhere. -/
theorem Tames.energy_eq_zero_iff (htame : form.Tames J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) :
    form.energy J j o u = 0 ↔ ∀ c, mfderiv I' I u c = 0 := by
  refine ⟨fun h c ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hne
    have := j.integralTopForm_pos_of_forall_nonneg ho (isSmoothForm_energyForm hu le_rfl)
      (isClosed_tsupport _).isCompact (htame.energyForm_apply_frame_nonneg (u := u))
      (htame.energyForm_apply_frame_pos he)
    rw [← energy_def, h] at this
    exact this.false
  · rw [energy, show form.energyForm J j u = 0 from funext fun c ↦ ?_, integralTopForm_zero]
    ext v
    rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm, energyForm_apply, h c]
    simp

/-- *Zero energy forces constancy.* Under tameness, a $`C^1` map of zero energy from a compact
connected surface, oriented so that the frames $`(e, j(e))` are positive, is constant. -/
theorem Tames.apply_eq_of_energy_eq_zero [PreconnectedSpace C] (htame : form.Tames J)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hu : ContMDiff I' I 1 u) (h : form.energy J j o u = 0) (c c' : C) : u c = u c' :=
  (hu.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
    ((htame.energy_eq_zero_iff ho hu).1 h) c c'

end Compact

/-! ### Changes of domain -/

section Reparametrization

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {C' : Type*}
  [TopologicalSpace C'] [ChartedSpace H'' C'] [IsManifold I'' ∞ C']
  {j' : SmoothAlmostComplexStructure I'' C'} {o' : Manifold.Orientation I'' C' (Fin 2)}

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- If {lean}`φ` is pseudoholomorphic at {lean}`c'` and the chain rule holds for $`u \circ \varphi`
at {lean}`c'`, the energy form of $`u \circ \varphi` at {lean}`c'` is the pullback by {lean}`φ` of
the energy form of {lean}`u`. -/
private theorem energyForm_comp_apply_of_mfderiv_comp {φ : C' → C} {c' : C'}
    (hφ : IsPseudoholomorphicAt j' j φ c')
    (hd : mfderiv I'' I (u ∘ φ) c' = (mfderiv I' I u (φ c')).comp (mfderiv I'' I' φ c')) :
    form.energyForm J j' (u ∘ φ) c' = mpullback I'' I' φ (form.energyForm J j u) c' := by
  ext v
  rw [show v = ![v 0, v 1] from (FinVec.etaExpand_eq v).symm, energyForm_apply,
    mpullback_apply_pair, energyForm_apply, hd]
  simp only [ContinuousLinearMap.comp_apply, hφ.mfderiv_apply_commute, Function.comp_apply]

omit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- *Naturality of the energy form.* If {lean}`φ` is pseudoholomorphic at {lean}`c'` and {lean}`u`
is differentiable at {lean}`φ c'`, the energy form of $`u \circ \varphi` at {lean}`c'` is the
pullback by {lean}`φ` of the energy form of {lean}`u`. -/
theorem energyForm_comp_apply {φ : C' → C} {c' : C'} (hφ : IsPseudoholomorphicAt j' j φ c')
    (hu : MDifferentiableAt I' I u (φ c')) :
    form.energyForm J j' (u ∘ φ) c' = mpullback I'' I' φ (form.energyForm J j u) c' :=
  energyForm_comp_apply_of_mfderiv_comp hφ (mfderiv_comp c' hu hφ.mdifferentiableAt)

/-- *Conformal invariance of energy.* Let {lean}`Φ` be a pseudoholomorphic $`C^n` diffeomorphism,
$`n \ne 0`, between surfaces oriented so that their frames $`(e, j(e))` are positive. Then for every
map {lean}`u`, the energy of $`u \circ \Phi` is the energy of {lean}`u`. -/
theorem energy_comp_diffeomorph
    (ho' : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I'' c)), b 1 = j' c (b 0) →
      b.orientation = o'.orientationAt c)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {n : WithTop ℕ∞} (Φ : C' ≃ₘ^n⟮I'', I'⟯ C) (hn : n ≠ 0)
    (hΦ : ∀ c', IsPseudoholomorphicAt j' j Φ c') :
    form.energy J j' o' (u ∘ Φ) = form.energy J j o u := by
  -- The tangent planes of `C` are nontrivial, so the derivative of `Φ` is nonzero.
  have (c : C) : Nontrivial (TangentSpace I' c) :=
    Module.nontrivial_of_finrank_pos (by rw [o.finrank_tangentSpace_eq c]; simp)
  rw [energy, show form.energyForm J j' (u ∘ Φ) =
      mpullback I'' I' Φ (form.energyForm J j u) from
    funext fun c' ↦ energyForm_comp_apply_of_mfderiv_comp (hΦ c')
      ((Φ.isLocalDiffeomorph c').mfderiv_comp hn u)]
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (fun c' ↦ (hΦ c').isOrientationPreservingAt (ho' c') (ho (Φ c'))
      ((Φ.mfderiv_ne_zero_iff hn).2 inferInstance))
    (by simp)

end Reparametrization

section DegreeScaling

variable {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E' H''} {C' : Type*}
  [TopologicalSpace C'] [ChartedSpace H'' C'] [IsManifold I'' ∞ C']
  {j' : SmoothAlmostComplexStructure I'' C'} {o' : Manifold.Orientation I'' C' (Fin 2)}

/-- *Degree scaling of energy.* Let {lean}`u` be a smooth map from a compact connected boundaryless
surface {lean}`C`, and $`\varphi : C' \to C` a proper smooth pseudoholomorphic map from a
boundaryless surface. Then the energy of $`u \circ \varphi` is the degree of {lean}`φ` times the
energy of {lean}`u`. The map {lean}`u` need not be pseudoholomorphic. -/
theorem energy_comp_eq_degree_mul [BoundarylessManifold I'' C'] [T2Space C']
    [BoundarylessManifold I' C] [T2Space C] [CompactSpace C] [ConnectedSpace C] {φ : C' → C}
    (hφ : ContMDiff I'' I' ∞ φ) (hφp : IsProperMap φ)
    (hφhol : ∀ c', IsPseudoholomorphicAt j' j φ c') (hu : ContMDiff I' I ∞ u) :
    form.energy J j' o' (u ∘ φ) = degree o' o φ * form.energy J j o u := by
  rw [energy, energy, show form.energyForm J j' (u ∘ φ) =
      mpullback I'' I' φ (form.energyForm J j u) from
    funext fun c' ↦ energyForm_comp_apply (hφhol c') (hu.mdifferentiableAt (by simp))]
  exact integralTopForm_mpullback_eq_degree_mul o' o hφ hφp
    (isSmoothForm_energyForm hu (by simp)) (isClosed_tsupport _).isCompact

end DegreeScaling

end SmoothTwoForm

end TauCeti
