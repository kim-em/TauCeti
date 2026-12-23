/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Solvability
public import TauCeti.Analysis.Holder.Translation
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Spatial translations of parabolic problems at every order

For $`v : E`, the spatial translation $`u \mapsto u(\cdot + v, \cdot)` is a linear isometric
equivalence of the bounded parabolic Hölder space $`C_{\mathrm{par},b}^{k+\alpha}(E \times [a, b])`
of every order $`k` ({forward}`TauCeti.ParabolicCkHolderSpace.translateLIE`). Its mixed derivatives
$`D_t^r D_x^m`, its time slices and its top-order Hölder fields are the translated ones of $`u`, and
its spatial traces are the translated traces.

Translating $`u` and the coefficient fields of
$`P u = \partial_t u - A \cdot D_x^2 u - B \cdot D_x u - C \cdot u` translates $`P u`, and the same
holds for the backward operator
$`P_{\mathrm{back}} u = \partial_t u + A \cdot D_x^2 u + B \cdot D_x u + C \cdot u`. Consequently,
on $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` with scalar coefficients
$`a^{ij}`, $`b^i`, $`c` in $`C_{\mathrm{par},b}^{k+\alpha}(\mathbb{R}^n \times [0, T])`, the
solution operator of the Cauchy problem $`P u = f`, $`u(\cdot, 0) = g` in
$`C_{\mathrm{par},b}^{k+2+\alpha}` is covariant: the solution with translated coefficients and
translated data $`(f(\cdot + v, \cdot), g(\cdot + v))` is the translate of the solution
({forward}`TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE_symm_translate`). When the
coefficients are invariant under the translation, the solution operator commutes with it
({forward}`TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE_symm_translate_of_invariant`). The
same holds for the solution operator of the terminal-value problem $`P_{\mathrm{back}} u = f`,
$`u(\cdot, T) = g`. On the order-two carrier {name}`TauCeti.ParabolicC2HolderSpace`, whose data are
in $`C_b^{\alpha,\alpha/2}`, the same statements are those of
{module}`TauCeti.Analysis.PDE.Parabolic.Holder.Translation`.

## Main declarations

All declarations are in the {name}`TauCeti.ParabolicCkHolderSpace` namespace.

* {forward (full := TauCeti.ParabolicCkHolderSpace.translateLIE)}`translateLIE`: the spatial
  translation $`u \mapsto u(\cdot + v, \cdot)`, with its fields
  ({forward (full := TauCeti.ParabolicCkHolderSpace.mixedDerivL_translateLIE)}`mixedDerivL_translateLIE`,
  {forward (full := TauCeti.ParabolicCkHolderSpace.timeSliceL_translateLIE)}`timeSliceL_translateLIE`,
  {forward (full := TauCeti.ParabolicCkHolderSpace.mixedDerivHolderL_translateLIE)}`mixedDerivHolderL_translateLIE`)
  and its spatial traces
  ({forward (full := TauCeti.ParabolicCkHolderSpace.spatialTraceL_translateLIE)}`spatialTraceL_translateLIE`).
* {forward (full := TauCeti.ParabolicCkHolderSpace.parabolicOperatorL_translateLIE)}`parabolicOperatorL_translateLIE`
  and
  {forward (full := TauCeti.ParabolicCkHolderSpace.backwardParabolicOperatorL_translateLIE)}`backwardParabolicOperatorL_translateLIE`:
  translating the coefficients and the solution translates the forcing.
* {forward (full := TauCeti.ParabolicCkHolderSpace.translateLIE_euclideanSecondOrderCoeff)}`translateLIE_euclideanSecondOrderCoeff`,
  {forward (full := TauCeti.ParabolicCkHolderSpace.translateLIE_euclideanFirstOrderCoeff)}`translateLIE_euclideanFirstOrderCoeff`,
  {forward (full := TauCeti.ParabolicCkHolderSpace.translateLIE_euclideanZerothOrderCoeff)}`translateLIE_euclideanZerothOrderCoeff`
  and
  {forward (full := TauCeti.ParabolicCkHolderSpace.ellipticity_translateLIE)}`ellipticity_translateLIE`:
  translating the coordinate coefficient fields translates their scalar coefficients, and keeps the
  second-order ones uniformly elliptic.
* {forward (full := TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE_symm_translate)}`euclideanInitialDataCLE_symm_translate`
  and
  {forward (full := TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE_symm_translate_of_invariant)}`euclideanInitialDataCLE_symm_translate_of_invariant`:
  translation covariance of the solution operator of the Cauchy problem.
* {forward (full := TauCeti.ParabolicCkHolderSpace.euclideanTerminalDataCLE_symm_translate)}`euclideanTerminalDataCLE_symm_translate`
  and
  {forward (full := TauCeti.ParabolicCkHolderSpace.euclideanTerminalDataCLE_symm_translate_of_invariant)}`euclideanTerminalDataCLE_symm_translate_of_invariant`:
  the same for the terminal-value problem.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4.
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction

namespace ParabolicCkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

/-! ### The translation isometry -/

section Translation

/-- The fields $`(D_t^r D_x^m u)(\cdot + v, \cdot)` of the translate of $`u`. -/
private def translateField (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ) :
    slab (E := E) a b →ᵇ (E [×m]→L[ℝ] F) :=
  (mixedDerivL r m f).compContinuous
    ⟨_, (slabSpaceIsometryEquiv (a := a) (b := b) (IsometryEquiv.addRight v)).continuous⟩

private theorem translateField_apply (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ)
    (p : slab (E := E) a b) :
    translateField v f r m p = mixedDerivL r m f (slabSpaceMap (IsometryEquiv.addRight v) p) := by
  simp [translateField]

/-- The spatial derivative identities of the translated fields. -/
private theorem hasFDerivAt_translateField (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    {r m : ℕ} (h : 2 * r + m + 1 ≤ k) (t : Icc a b) (x : E) :
    HasFDerivAt (fun y ↦ translateField v f r m (slabMk y t))
      (translateField v f r (m + 1) (slabMk x t)).curryLeft x := by
  simpa [translateField_apply] using
    (hasFDerivAt_comp_add_right v).2 (f.hasFDerivAt_mixedDerivL h t (x + v))

/-- The time derivative identities of the translated fields. -/
private theorem hasDerivWithinAt_translateField (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    {r m : ℕ} (h : 2 * r + m + 2 ≤ k) (x : E) (t : Icc a b) :
    HasDerivWithinAt (ParabolicC2HolderSpace.timeExtension hab.le (translateField v f r m) x)
      (translateField v f (r + 1) m (slabMk x t)) (Icc a b) t := by
  simpa [ParabolicC2HolderSpace.timeExtension_def, translateField_apply] using
    f.hasDerivWithinAt_mixedDerivL h (x + v) t

/-- The translated fields of order $`k - 1` have uniformly Hölder time slices: the slice at $`x` is
the slice of $`u` at $`x + v`. -/
private theorem exists_holderWith_translateField (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    {r m : ℕ} (h : 2 * r + m + 1 = k) :
    ∃ C, ∀ x : E,
      HolderWith C ((1 + α) / 2) fun t : Icc a b ↦ translateField v f r m (slabMk x t) := by
  refine ⟨‖timeSliceL r m f‖₊, fun x ↦ ?_⟩
  have hx : ‖timeSliceL r m f (x + v)‖₊ ≤ ‖timeSliceL r m f‖₊ := by
    exact_mod_cast lp.norm_apply_le_norm ENNReal.top_ne_zero _ (x + v)
  convert (timeSliceL r m f (x + v)).holderWith_nnnorm.mono hx using 2 with t
  simp [translateField_apply, timeSliceL_apply f h]

/-- The translated fields of order {lean}`k` are parabolically {lean}`α`-Hölder, because the
translation of the slab is an isometry. -/
private theorem memHolder_translateField (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    {r m : ℕ} (h : 2 * r + m = k) :
    MemHolder α (translateField v f r m : slab (E := E) a b → E [×m]→L[ℝ] F) := by
  refine ⟨‖mixedDerivHolderL r m f‖₊, ?_⟩
  convert (mixedDerivHolderL r m f).holderWith_nnnorm.comp_lipschitzWith_one
    (slabSpaceIsometryEquiv (a := a) (b := b) (IsometryEquiv.addRight v)).isometry.lipschitzWith
    using 1
  funext p
  rw [translateField_apply, Function.comp_apply, slabSpaceIsometryEquiv_apply,
    ← HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_mixedDerivHolderL f h]

/-- The translate $`u(\cdot + v, \cdot)` of a parabolic Hölder map of order {lean}`k`. -/
private def translate (v : E) (f : ParabolicCkHolderSpace k α E F hab) :
    ParabolicCkHolderSpace k α E F hab :=
  mk (translateField v f) (fun _ _ h t x ↦ hasFDerivAt_translateField v f h t x)
    (fun _ _ h x t ↦ hasDerivWithinAt_translateField v f h x t)
    (fun _ _ h ↦ exists_holderWith_translateField v f h)
    (fun _ _ h ↦ memHolder_translateField v f h)

private theorem translate_apply (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    (p : slab (E := E) a b) : translate v f p = f (slabSpaceMap (IsometryEquiv.addRight v) p) := by
  rw [translate, mk_apply, translateField_apply, ContinuousMultilinearMap.curry0_apply,
    mixedDerivL_zero_zero_apply]

private theorem mixedDerivL_translate (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ)
    (p : slab (E := E) a b) : mixedDerivL r m (translate v f) p =
      mixedDerivL r m f (slabSpaceMap (IsometryEquiv.addRight v) p) := by
  by_cases h : 2 * r + m ≤ k
  · rw [translate, mixedDerivL_mk _ _ _ _ h, translateField_apply]
  · simp [mixedDerivL_of_lt (not_le.1 h)]

private theorem timeSliceL_translate (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ)
    (x : E) : timeSliceL r m (translate v f) x = timeSliceL r m f (x + v) := by
  by_cases h : 2 * r + m + 1 = k
  · refine HolderSpace.ext fun t ↦ ?_
    rw [timeSliceL_apply _ h, timeSliceL_apply _ h, mixedDerivL_translate, slabSpaceMap_slabMk,
      IsometryEquiv.addRight_apply]
  · simp [timeSliceL_of_ne h]

private theorem mixedDerivHolderL_translate (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    (r m : ℕ) : mixedDerivHolderL r m (translate v f) =
      HolderSpace.compIsometryEquivLIE α _ (slabSpaceIsometryEquiv (IsometryEquiv.addRight v))
        (mixedDerivHolderL r m f) := by
  by_cases h : 2 * r + m = k
  · refine HolderSpace.ext fun p ↦ ?_
    rw [HolderSpace.compIsometryEquivLIE_apply, mixedDerivHolderL_apply _ h,
      mixedDerivHolderL_apply _ h, mixedDerivL_translate, slabSpaceIsometryEquiv_apply]
  · simp [mixedDerivHolderL_of_ne h]

private theorem norm_translate_le (v : E) (f : ParabolicCkHolderSpace k α E F hab) :
    ‖translate v f‖ ≤ ‖f‖ := by
  rw [norm_eq, norm_eq f]
  refine Finset.sum_le_sum fun p _ ↦ add_le_add ?_ (add_le_add ?_ ?_)
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg (mixedDerivL p.1 p.2 f))).2 fun q ↦ ?_
    rw [mixedDerivL_translate]
    exact (mixedDerivL p.1 p.2 f).norm_coe_le_norm _
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun x ↦ ?_
    rw [timeSliceL_translate]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ (x + v)
  · rw [mixedDerivHolderL_translate, LinearIsometryEquiv.norm_map]

variable (k α F hab) in
/-- The spatial translation $`u \mapsto u(\cdot + v, \cdot)` of parabolic Hölder maps of order
{lean}`k` on $`E \times [a, b]`, as a linear isometric equivalence. Its inverse is the translation
by $`-v`. -/
def translateLIE (v : E) :
    ParabolicCkHolderSpace k α E F hab ≃ₗᵢ[ℝ] ParabolicCkHolderSpace k α E F hab :=
  LinearIsometryEquiv.ofBounds
    { toFun := translate v
      invFun := translate (-v)
      map_add' f g := by ext p; simp only [translate_apply, coe_add, Pi.add_apply]
      map_smul' c f := by
        ext p
        simp only [translate_apply, coe_smul, Pi.smul_apply, RingHom.id_apply]
      left_inv f := by
        ext p
        obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
        simp [translate_apply]
      right_inv f := by
        ext p
        obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
        simp [translate_apply] }
    (norm_translate_le v) (norm_translate_le (-v))

private theorem translateLIE_eq_translate (v : E) (f : ParabolicCkHolderSpace k α E F hab) :
    translateLIE k α F hab v f = translate v f :=
  (rfl)

@[simp]
theorem translateLIE_apply (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    (p : slab (E := E) a b) :
    translateLIE k α F hab v f p = f (slabSpaceMap (IsometryEquiv.addRight v) p) := by
  rw [translateLIE_eq_translate, translate_apply]

/-- The mixed derivatives of a translate are the translated mixed derivatives:
$`D_t^r D_x^m (u(\cdot + v, \cdot)) = (D_t^r D_x^m u)(\cdot + v, \cdot)`. -/
@[simp]
theorem mixedDerivL_translateLIE (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ)
    (p : slab (E := E) a b) :
    mixedDerivL r m (translateLIE k α F hab v f) p =
      mixedDerivL r m f (slabSpaceMap (IsometryEquiv.addRight v) p) := by
  rw [translateLIE_eq_translate, mixedDerivL_translate]

/-- The time slice at {lean}`x` of a translate is the time slice of $`u` at $`x + v`. -/
@[simp]
theorem timeSliceL_translateLIE (v : E) (f : ParabolicCkHolderSpace k α E F hab) (r m : ℕ)
    (x : E) : timeSliceL r m (translateLIE k α F hab v f) x = timeSliceL r m f (x + v) := by
  rw [translateLIE_eq_translate, timeSliceL_translate]

/-- The top-order Hölder fields of a translate are the translated Hölder fields. -/
@[simp]
theorem mixedDerivHolderL_translateLIE (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    (r m : ℕ) : mixedDerivHolderL r m (translateLIE k α F hab v f) =
      HolderSpace.compIsometryEquivLIE α _ (slabSpaceIsometryEquiv (IsometryEquiv.addRight v))
        (mixedDerivHolderL r m f) := by
  rw [translateLIE_eq_translate, mixedDerivHolderL_translate]

@[simp]
theorem translateLIE_symm (v : E) :
    (translateLIE k α F hab v).symm = translateLIE k α F hab (-v) := by
  ext f p
  rfl

@[simp]
theorem translateLIE_zero (f : ParabolicCkHolderSpace k α E F hab) :
    translateLIE k α F hab (0 : E) f = f := by
  ext p
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  simp

/-- The spatial trace of a translate at time {lean}`t` is the translate of the spatial trace. -/
@[simp]
theorem spatialTraceL_translateLIE (v : E) (f : ParabolicCkHolderSpace k α E F hab)
    (t : Icc a b) :
    spatialTraceL t (translateLIE k α F hab v f) =
      CkHolderSpace.translateLIE k α F v (spatialTraceL t f) := by
  ext x
  simp

end Translation

/-! ### Translation covariance of the parabolic operators -/

section Operator

/- The shortcut instances for operator-valued fields with which the parabolic operators are
stated, as in `TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Operator`. -/
attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

variable (hα : α ≤ 1) (v : E)
  (A : ParabolicCkHolderSpace k α E ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F) hab)
  (B : ParabolicCkHolderSpace k α E ((E →L[ℝ] F) →L[ℝ] F) hab)
  (C : ParabolicCkHolderSpace k α E (F →L[ℝ] F) hab)
  (u : ParabolicCkHolderSpace (k + 2) α E F hab)

/-- Translating the coefficient fields {lean}`A`, {lean}`B`, {lean}`C` and the map {lean}`u`
translates $`P u = \partial_t u - A \cdot D_x^2 u - B \cdot D_x u - C \cdot u`. -/
@[simp]
theorem parabolicOperatorL_translateLIE :
    parabolicOperatorL hα (translateLIE k α _ hab v A) (translateLIE k α _ hab v B)
        (translateLIE k α _ hab v C) (translateLIE (k + 2) α F hab v u) =
      translateLIE k α F hab v (parabolicOperatorL hα A B C u) :=
  ext fun p ↦ by simp

/-- Translating the coefficient fields {lean}`A`, {lean}`B`, {lean}`C` and the map {lean}`u`
translates $`P_{\mathrm{back}} u = \partial_t u + A \cdot D_x^2 u + B \cdot D_x u + C \cdot u`. -/
@[simp]
theorem backwardParabolicOperatorL_translateLIE :
    backwardParabolicOperatorL hα (translateLIE k α _ hab v A) (translateLIE k α _ hab v B)
        (translateLIE k α _ hab v C) (translateLIE (k + 2) α F hab v u) =
      translateLIE k α F hab v (backwardParabolicOperatorL hα A B C u) :=
  ext fun p ↦ by simp

end Operator

/-! ### Translation of the coordinate coefficients on Euclidean space -/

section Euclidean

variable {ι : Type*} [Fintype ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

attribute [local instance] instNormedAddCommGroupEuclideanCovector
  instNormedSpaceEuclideanCovector instNormedAddCommGroupEuclideanHessian
  instNormedSpaceEuclideanHessian

/-- Translating the second-order coefficient field translates its scalar coefficients. -/
@[simp]
theorem translateLIE_euclideanSecondOrderCoeff [DecidableEq ι] (v : EuclideanSpace ℝ ι)
    (c : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ ht) :
    translateLIE k α _ ht v (euclideanSecondOrderCoeff c) =
      euclideanSecondOrderCoeff fun i j ↦ translateLIE k α ℝ ht v (c i j) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Translating the first-order coefficient field translates its scalar coefficients. -/
@[simp]
theorem translateLIE_euclideanFirstOrderCoeff [DecidableEq ι] (v : EuclideanSpace ℝ ι)
    (c : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ ht) :
    translateLIE k α _ ht v (euclideanFirstOrderCoeff c) =
      euclideanFirstOrderCoeff fun i ↦ translateLIE k α ℝ ht v (c i) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Translating the zeroth-order coefficient field translates its scalar coefficient. -/
@[simp]
theorem translateLIE_euclideanZerothOrderCoeff (v : EuclideanSpace ℝ ι)
    (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ ht) :
    translateLIE k α _ ht v (euclideanZerothOrderCoeff c) =
      euclideanZerothOrderCoeff (translateLIE k α ℝ ht v c) :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

/-- Translating the second-order scalar coefficients preserves uniform ellipticity, with the same
constant. -/
theorem ellipticity_translateLIE [DecidableEq ι] (v : EuclideanSpace ℝ ι)
    {c : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ ht}
    (hc : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ c i j p).toQuadraticForm' ξ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun i j ↦ translateLIE k α ℝ ht v (c i j) p).toQuadraticForm' ξ :=
  hc.imp fun _ h ↦ ⟨h.1, fun p ξ ↦ by
    simpa only [translateLIE_apply] using h.2 (slabSpaceMap (IsometryEquiv.addRight v) p) ξ⟩

/-! ### Translation covariance of the solution operators -/

variable [DecidableEq ι] {T : ℝ≥0} {hT : (0 : ℝ) < T} {hα₀ : 0 < α} {hα₁ : α < 1}

/-- *Translation covariance of the Cauchy problem at every order.* The solution in
$`C_{\mathrm{par},b}^{k+2+\alpha}` of the Cauchy problem $`P u = f(\cdot + v, \cdot)`,
$`u(\cdot, 0) = g(\cdot + v)` for the operator with translated coefficients
$`a^{ij}(\cdot + v, \cdot)`, $`b^i(\cdot + v, \cdot)`, $`c(\cdot + v, \cdot)` is the translate
$`u(\cdot + v, \cdot)` of the solution of $`P u = f`, $`u(\cdot, 0) = g` for the original
coefficients. -/
theorem euclideanInitialDataCLE_symm_translate (v : EuclideanSpace ℝ ι)
    {a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanInitialDataCLE hα₀ hα₁ (fun i j ↦ translateLIE k α ℝ hT v (a i j))
        (fun i ↦ translateLIE k α ℝ hT v (b i)) (translateLIE k α ℝ hT v c)
        (ellipticity_translateLIE v ha)).symm
        (translateLIE k α ℝ hT v f, CkHolderSpace.translateLIE (k + 2) α ℝ v g) =
      translateLIE (k + 2) α ℝ hT v ((euclideanInitialDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, euclideanInitialDataCLE_apply, initialDataL_apply,
    ← translateLIE_euclideanSecondOrderCoeff, ← translateLIE_euclideanFirstOrderCoeff,
    ← translateLIE_euclideanZerothOrderCoeff, parabolicOperatorL_translateLIE,
    spatialTraceL_translateLIE, parabolicOperatorL_euclideanInitialDataCLE_symm_apply,
    spatialTraceL_euclideanInitialDataCLE_symm_apply]

/-- *The solution operator commutes with translations leaving the coefficients invariant.* If
$`a^{ij}(\cdot + v, \cdot) = a^{ij}`, $`b^i(\cdot + v, \cdot) = b^i` and $`c(\cdot + v, \cdot) = c`,
then the solution in $`C_{\mathrm{par},b}^{k+2+\alpha}` of the Cauchy problem
$`P u = f(\cdot + v, \cdot)`, $`u(\cdot, 0) = g(\cdot + v)` is the translate $`u(\cdot + v, \cdot)`
of the solution of $`P u = f`, $`u(\cdot, 0) = g`. -/
theorem euclideanInitialDataCLE_symm_translate_of_invariant (v : EuclideanSpace ℝ ι)
    {a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ha_inv : ∀ i j, translateLIE k α ℝ hT v (a i j) = a i j)
    (hb_inv : ∀ i, translateLIE k α ℝ hT v (b i) = b i)
    (hc_inv : translateLIE k α ℝ hT v c = c)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanInitialDataCLE hα₀ hα₁ a b c ha).symm
        (translateLIE k α ℝ hT v f, CkHolderSpace.translateLIE (k + 2) α ℝ v g) =
      translateLIE (k + 2) α ℝ hT v ((euclideanInitialDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  have h := euclideanInitialDataCLE_symm_translate (hα₀ := hα₀) (hα₁ := hα₁) (b := b)
    (c := c) v ha f g
  simpa only [ha_inv, hb_inv, hc_inv] using h

/-- *Translation covariance of the terminal-value problem at every order.* The solution in
$`C_{\mathrm{par},b}^{k+2+\alpha}` of the terminal-value problem
$`P_{\mathrm{back}} u = f(\cdot + v, \cdot)`, $`u(\cdot, T) = g(\cdot + v)` for the backward
operator with translated coefficients $`a^{ij}(\cdot + v, \cdot)`, $`b^i(\cdot + v, \cdot)`,
$`c(\cdot + v, \cdot)` is the translate $`u(\cdot + v, \cdot)` of the solution of
$`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` for the original coefficients. -/
theorem euclideanTerminalDataCLE_symm_translate (v : EuclideanSpace ℝ ι)
    {a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanTerminalDataCLE hα₀ hα₁ (fun i j ↦ translateLIE k α ℝ hT v (a i j))
        (fun i ↦ translateLIE k α ℝ hT v (b i)) (translateLIE k α ℝ hT v c)
        (ellipticity_translateLIE v ha)).symm
        (translateLIE k α ℝ hT v f, CkHolderSpace.translateLIE (k + 2) α ℝ v g) =
      translateLIE (k + 2) α ℝ hT v ((euclideanTerminalDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, euclideanTerminalDataCLE_apply, terminalDataL_def,
    ContinuousLinearMap.prod_apply, ← translateLIE_euclideanSecondOrderCoeff,
    ← translateLIE_euclideanFirstOrderCoeff, ← translateLIE_euclideanZerothOrderCoeff,
    backwardParabolicOperatorL_translateLIE, spatialTraceL_translateLIE,
    backwardParabolicOperatorL_euclideanTerminalDataCLE_symm_apply,
    spatialTraceL_euclideanTerminalDataCLE_symm_apply]

/-- *The terminal-value solution operator commutes with translations leaving the coefficients
invariant.* If $`a^{ij}(\cdot + v, \cdot) = a^{ij}`, $`b^i(\cdot + v, \cdot) = b^i` and
$`c(\cdot + v, \cdot) = c`, then the solution in $`C_{\mathrm{par},b}^{k+2+\alpha}` of the
terminal-value problem $`P_{\mathrm{back}} u = f(\cdot + v, \cdot)`, $`u(\cdot, T) = g(\cdot + v)`
is the translate $`u(\cdot + v, \cdot)` of the solution of $`P_{\mathrm{back}} u = f`,
$`u(\cdot, T) = g`. -/
theorem euclideanTerminalDataCLE_symm_translate_of_invariant (v : EuclideanSpace ℝ ι)
    {a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    {c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT}
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (ha_inv : ∀ i j, translateLIE k α ℝ hT v (a i j) = a i j)
    (hb_inv : ∀ i, translateLIE k α ℝ hT v (b i) = b i)
    (hc_inv : translateLIE k α ℝ hT v c = c)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ) :
    (euclideanTerminalDataCLE hα₀ hα₁ a b c ha).symm
        (translateLIE k α ℝ hT v f, CkHolderSpace.translateLIE (k + 2) α ℝ v g) =
      translateLIE (k + 2) α ℝ hT v ((euclideanTerminalDataCLE hα₀ hα₁ a b c ha).symm (f, g)) := by
  have h := euclideanTerminalDataCLE_symm_translate (hα₀ := hα₀) (hα₁ := hα₁) (b := b)
    (c := c) v ha f g
  simpa only [ha_inv, hb_inv, hc_inv] using h

end Euclidean

end ParabolicCkHolderSpace

end TauCeti
