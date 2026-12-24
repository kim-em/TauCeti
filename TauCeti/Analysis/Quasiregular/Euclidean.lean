/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasiregular maps of Euclidean domains

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, with Lebesgue measure
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`, and let $`\Omega \subseteq E` be open.
A map $`f : E \to E` is *$`K`-quasiregular on $`\Omega`*
({forward_lean}`TauCeti.IsQuasiregularOn K Ω f`) when $`1 \le K`, $`f` is continuous on $`\Omega`,
and $`f` has a weak derivative $`Du` on $`\Omega`
({name}`TauCeti.HasWeakFDerivOn`) with $`\|Du\|^n` locally integrable on $`\Omega` and

$`\|Du(x)\|^n \le K \det Du(x)` for almost every $`x \in \Omega`,

with the operator norm and Mathlib's {name}`LinearMap.det`. The condition uses $`\det Du`, not
$`|\det Du|`: a quasiregular map preserves orientation almost everywhere.

## Main statements

* {forward}`TauCeti.IsQuasiregularOn.one_le`, {forward}`TauCeti.IsQuasiregularOn.continuousOn` and
  {forward}`TauCeti.IsQuasiregularOn.exists_hasWeakFDerivOn`: the parts of the definition.
* {forward}`TauCeti.IsQuasiregularOn.locallyIntegrableOn_norm_pow`,
  {forward}`TauCeti.IsQuasiregularOn.ae_norm_pow_le_mul_det` and
  {forward}`TauCeti.isQuasiregularOn_iff`: the condition does not depend on the choice of the weak
  derivative, since two weak derivatives agree almost everywhere
  ({name}`TauCeti.HasWeakFDerivOn.ae_eq`).
* {forward}`TauCeti.IsQuasiregularOn.ae_det_nonneg`: a quasiregular map preserves orientation almost
  everywhere.
* {forward}`TauCeti.IsQuasiregularOn.weaken` and {forward}`TauCeti.IsQuasiregularOn.mono`: it is
  monotone in $`K` and passes to open subsets.
* {forward}`TauCeti.isQuasiregularOn_iff_of_differentiableAt`: for $`f` differentiable on $`\Omega`
  with locally integrable derivative, the weak derivative may be taken to be
  $`\operatorname{fderiv}(\mathbb{R}, f)`.
* {forward}`TauCeti.IsQuasiregularOn.norm_pow_le_mul_det_of_eqOn`: where a quasiregular map agrees,
  on a nonempty open subset of $`\Omega`, with a linear map $`A`, the outer inequality
  $`\|A\|^n \le K \det A` holds.
* {forward}`TauCeti.not_isQuasiregularOn_of_eqOn_of_det_nonpos`: a map that agrees, on a nonempty
  open subset of $`\Omega`, with a nonzero linear map of nonpositive determinant is not quasiregular
  on $`\Omega`.
* {forward}`TauCeti.not_isQuasiregularOn_of_eqOn_of_det_neg`: a map that agrees, on a nonempty open
  subset of $`\Omega`, with a linear map of negative determinant is not quasiregular on $`\Omega`.

## Checks

* {forward}`TauCeti.isQuasiregularOn_id`: the identity is $`1`-quasiregular on every open set.
* {forward}`TauCeti.not_isQuasiregularOn_fold`: the fold
  $`x \mapsto x + (|\langle u, x\rangle| - \langle u, x\rangle) u` along a unit vector $`u`, which
  is $`(x_1, \ldots, x_n) \mapsto (|x_1|, x_2, \ldots, x_n)` for $`u = e_1`, is not
  $`K`-quasiregular on any open set meeting $`\{\langle u, x\rangle < 0\}`, for any $`K`: there it
  is the reflection in $`u^\perp`, whose determinant is $`-1`. A definition with $`|\det Du|` would
  accept it with $`K = 1`.

## References

* O. Martio, S. Rickman, J. Väisälä, _Definitions for quasiregular mappings_, Ann. Acad. Sci.
  Fenn. Ser. A I 448 (1969). Their analytic definition asks $`f` to be ACLⁿ; here the Sobolev
  condition (a weak derivative with $`\|Du\|^n` locally integrable) takes its place.
* S. Rickman, _Quasiregular Mappings_, Ergebnisse der Mathematik und ihrer Grenzgebiete 26,
  Springer, 1993, Chapter I.
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *{lean}`K`-quasiregular maps of a Euclidean domain.* For a finite-dimensional real inner product
space {lean}`E` of dimension $`n` with Lebesgue measure and $`\Omega \subseteq E` open, {lean}`f` is
{lean}`K`-quasiregular on {lean}`Ω` when $`1 \le K`, {lean}`f` is continuous on {lean}`Ω`, and
{lean}`f` has a weak derivative $`Du` on {lean}`Ω` with $`\|Du\|^n` locally integrable on {lean}`Ω`
and $`\|Du(x)\|^n \le K \cdot \det Du(x)` for almost every $`x \in \Omega`, with the operator norm.
The weak derivative condition replaces the ACLⁿ condition of Martio, Rickman and Väisälä. -/
def IsQuasiregularOn (K : ℝ) (Ω : Opens E) (f : E → E) : Prop :=
  1 ≤ K ∧ ContinuousOn f Ω ∧
    ∃ Du : E → E →L[ℝ] E, HasWeakFDerivOn volume Ω f Du ∧
      LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ finrank ℝ E) Ω volume ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E),
        ‖Du x‖ ^ finrank ℝ E ≤ K * LinearMap.det (Du x : E →ₗ[ℝ] E)

variable {K K' : ℝ} {Ω Ω' : Opens E} {f : E → E}

/-- The constant of a {lean}`K`-quasiregular map satisfies $`1 \le K`. -/
theorem IsQuasiregularOn.one_le (hf : IsQuasiregularOn K Ω f) : 1 ≤ K :=
  hf.1

/-- A quasiregular map is continuous on its domain. -/
theorem IsQuasiregularOn.continuousOn (hf : IsQuasiregularOn K Ω f) : ContinuousOn f Ω :=
  hf.2.1

/-- A quasiregular map has a weak derivative on its domain. -/
theorem IsQuasiregularOn.exists_hasWeakFDerivOn (hf : IsQuasiregularOn K Ω f) :
    ∃ Du : E → E →L[ℝ] E, HasWeakFDerivOn volume Ω f Du :=
  let ⟨Du, hDu, _⟩ := hf.2.2
  ⟨Du, hDu⟩

/-- For a quasiregular map, $`\|Du\|^n` is locally integrable for every weak derivative {lean}`Du`:
two weak derivatives agree almost everywhere on {lean}`Ω`. -/
theorem IsQuasiregularOn.locallyIntegrableOn_norm_pow (hf : IsQuasiregularOn K Ω f)
    {Du : E → E →L[ℝ] E} (hDu : HasWeakFDerivOn volume Ω f Du) :
    LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ finrank ℝ E) Ω volume := by
  obtain ⟨-, -, Du', hDu', hint, -⟩ := hf
  exact hint.congr ((hDu'.ae_eq hDu).mono fun x hx ↦ by simp only [hx])

/-- For a {lean}`K`-quasiregular map, $`\|Du\|^n \le K \det Du` holds almost everywhere for every
weak derivative {lean}`Du`: two weak derivatives agree almost everywhere on {lean}`Ω`. -/
theorem IsQuasiregularOn.ae_norm_pow_le_mul_det (hf : IsQuasiregularOn K Ω f)
    {Du : E → E →L[ℝ] E} (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖Du x‖ ^ finrank ℝ E ≤ K * LinearMap.det (Du x : E →ₗ[ℝ] E) := by
  obtain ⟨-, -, Du', hDu', -, hle⟩ := hf
  filter_upwards [hDu'.ae_eq hDu, hle] with x hx hxle
  rwa [← hx]

/-- *Quasiregularity through a given weak derivative.* If {lean}`Du` is a weak derivative of
{lean}`f` on {lean}`Ω`, then {lean}`f` is {lean}`K`-quasiregular on {lean}`Ω` exactly when
$`1 \le K`, {lean}`f` is continuous on {lean}`Ω`, $`\|Du\|^n` is locally integrable on {lean}`Ω` and
$`\|Du\|^n \le K \det Du` almost everywhere on {lean}`Ω`. -/
theorem isQuasiregularOn_iff {Du : E → E →L[ℝ] E} (hDu : HasWeakFDerivOn volume Ω f Du) :
    IsQuasiregularOn K Ω f ↔ 1 ≤ K ∧ ContinuousOn f Ω ∧
      LocallyIntegrableOn (fun x ↦ ‖Du x‖ ^ finrank ℝ E) Ω volume ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E),
        ‖Du x‖ ^ finrank ℝ E ≤ K * LinearMap.det (Du x : E →ₗ[ℝ] E) :=
  ⟨fun hf ↦ ⟨hf.one_le, hf.continuousOn, hf.locallyIntegrableOn_norm_pow hDu,
      hf.ae_norm_pow_le_mul_det hDu⟩,
    fun ⟨hK, hc, hint, hle⟩ ↦ ⟨hK, hc, Du, hDu, hint, hle⟩⟩

/-- *Quasiregular maps preserve orientation.* Every weak derivative {lean}`Du` of a quasiregular map
has $`\det Du \ge 0` almost everywhere, since $`0 \le \|Du\|^n \le K \det Du` with $`K > 0`. -/
theorem IsQuasiregularOn.ae_det_nonneg (hf : IsQuasiregularOn K Ω f)
    {Du : E → E →L[ℝ] E} (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ LinearMap.det (Du x : E →ₗ[ℝ] E) := by
  filter_upwards [hf.ae_norm_pow_le_mul_det hDu] with x hx
  exact nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) _).trans hx)
    (zero_lt_one.trans_le hf.one_le)

/-- A {lean}`K`-quasiregular map is {lean}`K'`-quasiregular for every $`K' \ge K`: the determinant
of the weak derivative is almost everywhere nonnegative. -/
theorem IsQuasiregularOn.weaken (hf : IsQuasiregularOn K Ω f) (hKK' : K ≤ K') :
    IsQuasiregularOn K' Ω f := by
  obtain ⟨Du, hDu⟩ := hf.exists_hasWeakFDerivOn
  refine (isQuasiregularOn_iff hDu).2 ⟨hf.one_le.trans hKK', hf.continuousOn,
    hf.locallyIntegrableOn_norm_pow hDu, ?_⟩
  filter_upwards [hf.ae_norm_pow_le_mul_det hDu, hf.ae_det_nonneg hDu] with x hx hdet
  exact hx.trans (mul_le_mul_of_nonneg_right hKK' hdet)

/-- A map that is {lean}`K`-quasiregular on {lean}`Ω` is {lean}`K`-quasiregular on every open subset
of {lean}`Ω`. -/
theorem IsQuasiregularOn.mono (hf : IsQuasiregularOn K Ω f) (hΩ : Ω' ≤ Ω) :
    IsQuasiregularOn K Ω' f := by
  obtain ⟨hK, hc, Du, hDu, hint, hle⟩ := hf
  exact ⟨hK, hc.mono hΩ, Du, hDu.mono hΩ, hint.mono_set hΩ,
    ae_restrict_of_ae_restrict_of_subset hΩ hle⟩

/-- *Quasiregularity of differentiable maps.* If {lean}`f` is differentiable at every point of
{lean}`Ω` and its derivative is locally integrable on {lean}`Ω`, then {lean}`f` is
{lean}`K`-quasiregular on {lean}`Ω` exactly when $`1 \le K`, $`\|Df\|^n` is locally integrable on
{lean}`Ω` and $`\|Df(x)\|^n \le K \det Df(x)` for almost every $`x \in \Omega`. -/
theorem isQuasiregularOn_iff_of_differentiableAt
    (hd : ∀ x ∈ (Ω : Set E), DifferentiableAt ℝ f x)
    (hDf : LocallyIntegrableOn (fderiv ℝ f) Ω volume) :
    IsQuasiregularOn K Ω f ↔ 1 ≤ K ∧
      LocallyIntegrableOn (fun x ↦ ‖fderiv ℝ f x‖ ^ finrank ℝ E) Ω volume ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set E),
        ‖fderiv ℝ f x‖ ^ finrank ℝ E ≤ K * LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) := by
  rw [isQuasiregularOn_iff (hasWeakFDerivOn_of_differentiableOn hDf hd)]
  exact ⟨fun ⟨hK, _, hint, hle⟩ ↦ ⟨hK, hint, hle⟩, fun ⟨hK, hint, hle⟩ ↦
    ⟨hK, fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt, hint, hle⟩⟩

/-- *The identity is $`1`-quasiregular* on every open set: its weak derivative is the constant
identity map, with $`\|\operatorname{id}\|^n \le 1 = \det \operatorname{id}`. -/
theorem isQuasiregularOn_id (Ω : Opens E) : IsQuasiregularOn 1 Ω (id : E → E) := by
  have hD : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_id
  refine (isQuasiregularOn_iff_of_differentiableAt (fun x _ ↦ differentiableAt_id) ?_).2
    ⟨le_rfl, ?_, .of_forall fun x ↦ ?_⟩
  · rw [hD]
    exact locallyIntegrableOn_const _
  · rw [hD]
    exact locallyIntegrableOn_const _
  · rw [hD, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
    exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- *The outer inequality for a linear piece.* If a {lean}`K`-quasiregular map {lean}`f` on
{lean}`Ω` agrees, on a nonempty open subset {lean}`U` of {lean}`Ω`, with a continuous linear map
{lean}`A`, then $`\|A\|^n \le K \det A`: on {lean}`U` the weak derivative is {lean}`A` almost
everywhere, and {lean}`U` has positive measure. -/
theorem IsQuasiregularOn.norm_pow_le_mul_det_of_eqOn (hf : IsQuasiregularOn K Ω f) {U : Opens E}
    (hU : U ≤ Ω) (hUne : (U : Set E).Nonempty) {A : E →L[ℝ] E} (hfA : EqOn f A U) :
    ‖A‖ ^ finrank ℝ E ≤ K * LinearMap.det (A : E →ₗ[ℝ] E) := by
  obtain ⟨Du, hDu⟩ := hf.exists_hasWeakFDerivOn
  have := ae_restrict_neBot.2 (U.isOpen.measure_pos volume hUne).ne'
  obtain ⟨x, hx, hle⟩ :=
    (((hDu.mono hU).ae_eq (hasWeakFDerivOn_of_eqOn_continuousLinearMap hfA)).and
      (ae_restrict_of_ae_restrict_of_subset hU (hf.ae_norm_pow_le_mul_det hDu))).exists
  rwa [hx] at hle

/-- *Degenerate or orientation-reversing linear maps exclude quasiregularity.* If {lean}`f` agrees,
on a nonempty open subset {lean}`U` of {lean}`Ω`, with a nonzero continuous linear map {lean}`A`
with $`\det A \le 0`, then {lean}`f` is not {lean}`K`-quasiregular on {lean}`Ω` for any {lean}`K`:
$`0 < \|A\|^n \le K \det A \le 0` would follow
({name}`TauCeti.IsQuasiregularOn.norm_pow_le_mul_det_of_eqOn`). -/
theorem not_isQuasiregularOn_of_eqOn_of_det_nonpos {U : Opens E} (hU : U ≤ Ω)
    (hUne : (U : Set E).Nonempty) {A : E →L[ℝ] E} (hA : A ≠ 0)
    (hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≤ 0) (hfA : EqOn f A U) :
    ¬ IsQuasiregularOn K Ω f := fun hf ↦
  (pow_pos (norm_pos_iff.2 hA) _).not_ge ((hf.norm_pow_le_mul_det_of_eqOn hU hUne hfA).trans
    (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hf.one_le) hdet))

/-- *Orientation reversal excludes quasiregularity.* If {lean}`f` agrees, on a nonempty open subset
{lean}`U` of {lean}`Ω`, with a continuous linear map {lean}`A` with $`\det A < 0`, then {lean}`f` is
not {lean}`K`-quasiregular on {lean}`Ω` for any {lean}`K`. This is
{name}`TauCeti.not_isQuasiregularOn_of_eqOn_of_det_nonpos`, since $`\det 0 \ge 0` forces $`A \ne 0`.
-/
theorem not_isQuasiregularOn_of_eqOn_of_det_neg {U : Opens E} (hU : U ≤ Ω)
    (hUne : (U : Set E).Nonempty) {A : E →L[ℝ] E} (hA : LinearMap.det (A : E →ₗ[ℝ] E) < 0)
    (hfA : EqOn f A U) : ¬ IsQuasiregularOn K Ω f := by
  refine not_isQuasiregularOn_of_eqOn_of_det_nonpos hU hUne ?_ hA.le hfA
  rintro rfl
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero] at hA
  exact (pow_nonneg le_rfl _).not_gt hA

/-- *The fold is not quasiregular.* For a unit vector {lean}`u`, the fold
$`x \mapsto x + (|\langle u, x\rangle| - \langle u, x\rangle) u`, which is
$`(x_1, \ldots, x_n) \mapsto (|x_1|, x_2, \ldots, x_n)` for $`u = e_1`, is not
{lean}`K`-quasiregular, for any {lean}`K`, on any open set {lean}`Ω` meeting the half-space
$`\{\langle u, x\rangle < 0\}`: there it is the reflection in the hyperplane $`u^\perp`, of
determinant $`-1`. -/
theorem not_isQuasiregularOn_fold {u : E} (hu : ‖u‖ = 1)
    (hΩ : ((Ω : Set E) ∩ {x | ⟪u, x⟫ < 0}).Nonempty) :
    ¬ IsQuasiregularOn K Ω (fun x ↦ x + (|⟪u, x⟫| - ⟪u, x⟫) • u) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  refine not_isQuasiregularOn_of_eqOn_of_det_neg
    (U := Ω ⊓ ⟨{x | ⟪u, x⟫ < 0}, isOpen_lt (by fun_prop) continuous_const⟩) inf_le_left
    (by simpa only [Opens.coe_inf, Opens.coe_mk] using hΩ)
    (A := ((ℝ ∙ u)ᗮ.reflection.toContinuousLinearEquiv : E →L[ℝ] E)) ?_ fun x hx ↦ ?_
  · have hdet := (ℝ ∙ u)ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu0, pow_one] at hdet
    have hR : (((ℝ ∙ u)ᗮ.reflection.toContinuousLinearEquiv : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (ℝ ∙ u)ᗮ.reflection.toLinearMap := LinearMap.ext fun x ↦ by simp
    rw [hR, hdet]
    norm_num
  · simp only [Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
    have hx0 : ⟪u, x⟫ < 0 := hx.2
    simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      abs_of_neg hx0, hu, sub_eq_add_neg, add_smul, two_smul]

end TauCeti
