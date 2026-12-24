/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.LinearAlgebra.BilinearForm.Contact.NormalForm
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.IsManifold.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact forms

A real one-form $`\alpha` on a manifold $`M` is a *contact form* when, at every point $`x`, the
covector $`\alpha_x` is nonzero and the two-form $`d\alpha_x` is nondegenerate on the hyperplane
$`\ker \alpha_x` ({forward}`TauCeti.SmoothForm.IsContactForm`). Its kernel $`\xi = \ker \alpha`
({forward}`TauCeti.SmoothForm.kerDistribution`) is then a field of hyperplanes, the contact
distribution. Pointwise, this is the linear condition {name}`Module.Dual.IsContact` applied to
$`\alpha_x` and $`d\alpha_x`.

This intrinsic formulation needs no dimension index. In finite dimension it forces the model space
to have odd dimension $`2 n + 1` ({forward}`TauCeti.SmoothForm.IsContactForm.odd_finrank`), and the
contact distribution then has rank $`2 n`
({forward}`TauCeti.SmoothForm.IsContactForm.finrank_kerDistribution_add_one`). At each point the
form and its exterior derivative are then the standard $`dz` and $`\Sigma_i dq_i \land dp_i` in
suitable linear coordinates on the tangent space
({forward}`TauCeti.SmoothForm.IsContactForm.exists_linearEquiv_eq_stdContact`).

Only the hyperplane field $`\xi` is invariant: multiplying $`\alpha` by a nowhere vanishing $`C^1`
function $`f` leaves $`\xi` unchanged and gives again a contact form
({forward}`TauCeti.SmoothForm.isContactForm_iff_of_eq_smul`). The proof is the Leibniz rule
$`d(f \alpha) = df \land \alpha + f \, d\alpha`: the term $`df \land \alpha` vanishes on
$`\xi \times \xi`, so on $`\xi` the form $`d(f \alpha)` is $`f \, d\alpha`. In particular
$`-\alpha`, which defines the opposite coorientation of $`\xi`, is again a contact form
({forward}`TauCeti.SmoothForm.isContactForm_neg_iff`).

A rough one-form satisfies the pointwise condition {forward}`TauCeti.IsContactFormAt` at $`x` when
it is nonzero there and its exterior derivative is nondegenerate on its kernel. This condition
imposes no global regularity. For a smooth one-form it agrees with the canonical contact condition,
by {forward}`TauCeti.SmoothForm.isContactForm_iff_forall_isContactFormAt`. For a one-form and a
scalar function that are both differentiable at $`x`, rescaling by the function preserves the
pointwise condition whenever its value at $`x` is nonzero
({forward}`TauCeti.isContactFormAt_fun_smul_iff`). The condition at $`x` only depends on the value
of the form at $`x` and on its exterior derivative at $`x` restricted to the hyperplane
({forward}`TauCeti.isContactFormAt_congr`), and it is unchanged when both are multiplied by a common
nonzero factor ({forward}`TauCeti.isContactFormAt_congr_smul`). At an interior point the condition
can be checked in the preferred chart ({forward}`TauCeti.isContactFormAt_inChartAt_iff`), which
reduces local questions about contact forms on manifolds, such as the existence of Darboux charts,
to open subsets of the model space. On a normed space it is the linear condition
{name}`Module.Dual.IsContact` for the covector $`\alpha(x)` and the bilinear form of $`d\alpha(x)`
({forward}`TauCeti.isContactFormAt_modelSpace_iff_isContact`).

## Main declarations

* {forward}`TauCeti.SmoothForm.kerDistribution`: the hyperplane field $`\ker \alpha` of a real
  one-form.
* {forward}`TauCeti.SmoothForm.IsContactForm`: the contact condition.
* {forward}`TauCeti.SmoothForm.isContactForm_def`, {forward}`TauCeti.SmoothForm.isContactForm_iff`:
  the pointwise and elementwise statements of the contact condition.
* {forward}`TauCeti.SmoothForm.isContactForm_iff_of_eq_smul`,
  {forward}`TauCeti.SmoothForm.kerDistribution_of_eq_smul`: rescaling by a nowhere vanishing
  function.
* {forward}`TauCeti.SmoothForm.apply_eq_smul_of_kerDistribution_le`: a one-form whose kernel at a
  point contains that of another is proportional to it there.
* {forward}`TauCeti.SmoothForm.isContactForm_smul_iff`,
  {forward}`TauCeti.SmoothForm.isContactForm_neg_iff`: rescaling by a nonzero constant.
* {forward}`TauCeti.SmoothForm.IsContactForm.odd_finrank`: contact manifolds are odd-dimensional.
* {forward}`TauCeti.SmoothForm.IsContactForm.exists_linearEquiv_eq_stdContact`: at each point, a
  contact form and its exterior derivative are standard in suitable linear coordinates.
* {forward}`TauCeti.IsContactFormAt`: the pointwise contact condition for a rough one-form, with
  {forward}`TauCeti.isContactFormAt_neg_iff`, {forward}`TauCeti.isContactFormAt_fun_smul_iff`,
  {forward}`TauCeti.isContactFormAt_congr`, {forward}`TauCeti.isContactFormAt_congr_smul`,
  {forward}`TauCeti.SmoothForm.isContactFormAt_iff_isContact` and
  {forward}`TauCeti.SmoothForm.isContactForm_iff_forall_isContactFormAt`.
* {forward}`TauCeti.isContactFormAt_inChartAt_iff`: at an interior point, the pointwise contact
  condition holds exactly when it holds for the coordinate expression in the preferred chart.
* {forward}`TauCeti.isContactFormAt_modelSpace_iff_isContact`: on a normed space, the pointwise
  contact condition is the linear contact condition for the values of $`\alpha` and $`d\alpha`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Sections 1.1 and 2.1.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017, Section 3.5.
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The kernel $`\ker \alpha_x` of a real one-form {lean}`α` at each point {lean}`x`, as a family of
subspaces of the tangent spaces. For a contact form this is the contact distribution. -/
def kerDistribution (α : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  RoughForm.ker α.val x

@[simp]
theorem mem_kerDistribution {α : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ α.kerDistribution x ↔ α.val x ![v] = 0 := by
  exact RoughForm.mem_ker

/-- The kernel distribution of a smooth one-form is the pointwise kernel of its underlying rough
form. -/
theorem kerDistribution_eq_ker (α : SmoothForm I M ℝ 1) (x : M) :
    α.kerDistribution x = RoughForm.ker α.val x := by
  ext
  rw [mem_kerDistribution, RoughForm.mem_ker]

/-- The kernel of a smooth one-form at {lean}`x` is the whole tangent space exactly when the form
vanishes at {lean}`x`. -/
@[simp]
theorem kerDistribution_eq_top_iff {α : SmoothForm I M ℝ 1} {x : M} :
    α.kerDistribution x = ⊤ ↔ α.val x = 0 := by
  rw [kerDistribution_eq_ker, RoughForm.ker_eq_top_iff]

/-- At each point, {lean}`kerDistribution α` is the kernel of the covector $`\alpha_x`. -/
theorem kerDistribution_def (α : SmoothForm I M ℝ 1) (x : M) :
    α.kerDistribution x = LinearMap.ker (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) := by
  ext v
  rw [mem_kerDistribution, LinearMap.mem_ker, degreeOneEquiv_coe_apply]

/-- Two tangent vectors are congruent modulo $`\ker \alpha_x` exactly when {lean}`α` takes the same
value on them. -/
theorem sub_mem_kerDistribution_iff {α : SmoothForm I M ℝ 1} {x : M} {v w : TangentSpace I x} :
    v - w ∈ α.kerDistribution x ↔ α.val x ![v] = α.val x ![w] := by
  rw [kerDistribution_def, LinearMap.sub_mem_ker_iff, degreeOneEquiv_coe_apply,
    degreeOneEquiv_coe_apply]

/-- A real one-form {lean}`α` is a *contact form* when, at every point $`x`, the covector
$`\alpha_x` is nonzero and $`d\alpha_x` restricts to a nondegenerate bilinear form on
$`\ker \alpha_x`. -/
def IsContactForm (α : SmoothForm I M ℝ 1) : Prop :=
  ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
    ((mextDerivₗ I 1 α).bilinFormAt x)

/-- The contact condition, pointwise: at each point, $`\alpha_x` is a contact covector for
$`d\alpha_x`.
-/
theorem isContactForm_def {α : SmoothForm I M ℝ 1} :
    α.IsContactForm ↔
      ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
        ((mextDerivₗ I 1 α).bilinFormAt x) :=
  Iff.rfl

/-- The contact condition, elementwise: at each point {lean}`α` does not vanish, and the only vector
of $`\ker \alpha` which is $`d\alpha`-orthogonal to all of $`\ker \alpha` is zero. -/
theorem isContactForm_iff {α : SmoothForm I M ℝ 1} :
    α.IsContactForm ↔
      ∀ x, (∃ v : TangentSpace I x, α.val x ![v] ≠ 0) ∧
        ∀ v : TangentSpace I x, α.val x ![v] = 0 →
          (∀ w : TangentSpace I x, α.val x ![w] = 0 → mextDeriv α.val x ![v, w] = 0) → v = 0 := by
  refine forall_congr' fun x ↦ ?_
  rw [Module.Dual.isContact_iff_of_isRefl (isAlt_bilinFormAt _ x).isRefl]
  simp only [degreeOneEquiv_coe_apply, ← mextDeriv_eq_bilinFormAt, ne_eq, LinearMap.ext_iff,
    LinearMap.zero_apply, not_forall]

/-- On a one-dimensional manifold every nowhere vanishing one-form is a contact form: its kernel
is zero at each point, so the nondegeneracy condition on the kernel holds vacuously. -/
theorem isContactForm_of_finrank_eq_one (hdim : finrank ℝ E = 1) {α : SmoothForm I M ℝ 1}
    (hα : ∀ x, α.val x ≠ 0) : α.IsContactForm := by
  refine isContactForm_iff.2 fun x ↦ ?_
  have : FiniteDimensional ℝ (TangentSpace I x) := .of_finrank_eq_succ hdim
  have ha : (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) ≠ 0 :=
    mt degreeOneEquiv_coe_eq_zero_iff.1 (hα x)
  have hinj : Function.Injective (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_tangentSpace x).trans (hdim.trans (finrank_self ℝ).symm))).2
      (surjective_of_ne_zero_of_finrank_eq_one (finrank_self ℝ) ha)
  refine ⟨?_, fun v hv _ ↦ hinj ?_⟩
  · obtain ⟨v, hv⟩ := not_forall.1 (mt LinearMap.ext ha)
    exact ⟨v, by rwa [← degreeOneEquiv_coe_apply]⟩
  · rw [map_zero, degreeOneEquiv_coe_apply, hv]

/-- A contact form does not vanish. -/
theorem IsContactForm.exists_ne_zero {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M) :
    ∃ v : TangentSpace I x, α.val x ![v] ≠ 0 :=
  (isContactForm_iff.1 hα x).1

/-- A contact form vanishes nowhere. -/
theorem IsContactForm.apply_ne_zero {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M) :
    α.val x ≠ 0 := fun h ↦
  let ⟨_, hv⟩ := hα.exists_ne_zero x
  hv (by simp [h])

/-- Two one-forms with the same kernels vanish at the same points: a covector vanishes exactly
when its kernel is the whole tangent space. -/
theorem apply_eq_zero_iff_of_kerDistribution_eq {α β : SmoothForm I M ℝ 1}
    (hker : β.kerDistribution = α.kerDistribution) (x : M) : β.val x = 0 ↔ α.val x = 0 := by
  rw [← RoughForm.ker_eq_top_iff, ← RoughForm.ker_eq_top_iff]
  exact Eq.congr_left (congrFun hker x)

/-- If $`\beta = f \alpha` for a nowhere vanishing function {lean}`f`, then {lean}`α` and {lean}`β`
have the same kernel. -/
theorem kerDistribution_of_eq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ}
    (hf₀ : ∀ x, f x ≠ 0) (hβ : ∀ x, β.val x = f x • α.val x) :
    β.kerDistribution = α.kerDistribution := by
  ext x v
  rw [mem_kerDistribution, mem_kerDistribution, hβ, _root_.smul_apply,
    smul_eq_mul, mul_eq_zero, or_iff_right (hf₀ x)]

/-- Conversely, if the kernel of {lean}`α` at {lean}`x` lies in that of {lean}`β`, then {lean}`β` is
proportional to {lean}`α` there: if $`\alpha_x(v) = 1`, then $`\beta_x = \beta_x(v) \alpha_x`. -/
theorem apply_eq_smul_of_kerDistribution_le {α β : SmoothForm I M ℝ 1} {x : M}
    {v : TangentSpace I x} (hker : α.kerDistribution x ≤ β.kerDistribution x)
    (hv : α.val x ![v] = 1) : β.val x = β.val x ![v] • α.val x := by
  ext w
  obtain ⟨u, rfl⟩ : ∃ u, w = ![u] := ⟨w 0, by
    rw [Matrix.vec_single_eq_const]
    exact funext fun i ↦ congrArg w (Subsingleton.elim i 0)⟩
  -- `u - α(u) v` lies in `ker α ⊆ ker β`.
  have hmem : u - α.val x ![u] • v ∈ β.kerDistribution x := hker <| by
    rw [kerDistribution_def, LinearMap.mem_ker, map_sub, map_smul, degreeOneEquiv_coe_apply,
      degreeOneEquiv_coe_apply, hv, smul_eq_mul, mul_one, sub_self]
  rw [kerDistribution_def, LinearMap.mem_ker, map_sub, map_smul, degreeOneEquiv_coe_apply,
    degreeOneEquiv_coe_apply, smul_eq_mul, sub_eq_zero] at hmem
  rw [_root_.smul_apply, hmem, smul_eq_mul, mul_comm]

/-- *Rescaling of contact forms.* If $`\beta = f \alpha` for a nowhere vanishing $`C^1` function
{lean}`f`, then {lean}`β` is a contact form exactly when {lean}`α` is. -/
theorem isContactForm_iff_of_eq_smul {α β : SmoothForm I M ℝ 1} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hf₀ : ∀ x, f x ≠ 0) (hβ : ∀ x, β.val x = f x • α.val x) :
    β.IsContactForm ↔ α.IsContactForm := by
  refine forall_congr' fun x ↦ ?_
  set a := (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
  have ha : ∀ v, a v = α.val x ![v] := degreeOneEquiv_coe_apply α x
  have hb : (degreeOneEquiv β x : TangentSpace I x →ₗ[ℝ] ℝ) = f x • a := by
    ext v
    rw [degreeOneEquiv_coe_apply, hβ, LinearMap.smul_apply, _root_.smul_apply,
      ha]
  -- On `ker α`, the Leibniz rule `d(f α) = df ∧ α + f dα` reduces `dβ` to `f dα`.
  have hdβ : ∀ v w, a v = 0 → a w = 0 →
      (mextDerivₗ I 1 β).bilinFormAt x v w = (f x • (mextDerivₗ I 1 α).bilinFormAt x) v w := by
    intro v w hv hw
    have hβ' : β.val = fun y ↦ f y • α.val y := funext hβ
    rw [ha] at hv hw
    simp only [← mextDeriv_eq_bilinFormAt, LinearMap.smul_apply, smul_eq_mul, hβ',
      mextDeriv_fun_smul_apply ((hf x).mdifferentiableAt one_ne_zero) (α.mdifferentiableAt x),
      hv, hw, mul_zero, sub_zero, zero_add]
  rw [hb, Module.Dual.isContact_smul_iff (hf₀ x), Module.Dual.isContact_congr hdβ,
    Module.Dual.isContact_smul_bilinForm_iff (hf₀ x)]

/-- A nonzero constant multiple of a one-form has the same kernel as the form. -/
@[simp]
theorem kerDistribution_smul {α : SmoothForm I M ℝ 1} {c : ℝ} (hc : c ≠ 0) :
    (c • α).kerDistribution = α.kerDistribution :=
  kerDistribution_of_eq_smul (fun _ ↦ hc) fun _ ↦ by rw [Submodule.coe_smul, Pi.smul_apply]

/-- The negative of a one-form has the same kernel as the form. -/
@[simp]
theorem kerDistribution_neg {α : SmoothForm I M ℝ 1} :
    (-α).kerDistribution = α.kerDistribution := by
  rw [← neg_one_smul ℝ α, kerDistribution_smul (by norm_num)]

/-- A nonzero constant multiple of a one-form is a contact form exactly when the form is. -/
@[simp]
theorem isContactForm_smul_iff {α : SmoothForm I M ℝ 1} {c : ℝ} (hc : c ≠ 0) :
    (c • α).IsContactForm ↔ α.IsContactForm :=
  isContactForm_iff_of_eq_smul contMDiff_const (fun _ ↦ hc) fun _ ↦ by
    rw [Submodule.coe_smul, Pi.smul_apply]

/-- The negative of a one-form, which defines the opposite coorientation of its kernel, is a
contact form exactly when the form is. -/
@[simp]
theorem isContactForm_neg_iff {α : SmoothForm I M ℝ 1} :
    (-α).IsContactForm ↔ α.IsContactForm := by
  rw [← neg_one_smul ℝ α, isContactForm_smul_iff (by norm_num)]

/-- The contact distribution of a contact form has codimension one. -/
theorem IsContactForm.finrank_kerDistribution_add_one [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M) :
    finrank ℝ (α.kerDistribution x) + 1 = finrank ℝ E := by
  rw [kerDistribution_def]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero (hα x).ne_zero

/-- The model space of a manifold carrying a contact form is odd-dimensional, as soon as the
manifold is nonempty. -/
theorem IsContactForm.odd_finrank [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x : M) : Odd (finrank ℝ E) :=
  (hα x).odd_finrank (isAlt_bilinFormAt _ x)

/-- *Linear normal form of a contact form at a point.* At each point {lean}`x`, there are linear
coordinates $`e : T_x M \simeq \mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` on the tangent
space in which $`\alpha_x` is the standard contact covector $`dz` and $`d\alpha_x` is the standard
form $`\Sigma_i dq_i \land dp_i`. These are the values at the origin of the standard contact form
$`dz - \Sigma_i p_i dq_i` and of its exterior derivative. -/
theorem IsContactForm.exists_linearEquiv_eq_stdContact [FiniteDimensional ℝ E]
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) (x : M) :
    ∃ (n : ℕ) (e : TangentSpace I x ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) × ℝ),
      (∀ v, α.val x ![v] = stdContactCovector ℝ n (e v)) ∧
        ∀ v w, mextDeriv α.val x ![v, w] = stdContactBilinForm ℝ n (e v) (e w) := by
  obtain ⟨n, e, ha, hB⟩ := (hα x).exists_linearEquiv_eq_stdContact (isAlt_bilinFormAt _ x)
  refine ⟨n, e, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [← degreeOneEquiv_coe_apply, ← ha, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  · simpa [bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using
      (LinearMap.congr_fun₂ hB v w).symm

end SmoothForm

section Pointwise

open Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A one-form {lean}`α` is a *contact form at {lean}`x`* when $`\alpha_x \ne 0` and $`d\alpha_x` is
nondegenerate on the hyperplane $`\ker \alpha_x`: the only vector of $`\ker \alpha_x` that is
$`d\alpha_x`-orthogonal to all of $`\ker \alpha_x` is zero. This is the pointwise algebraic
condition only: it imposes no regularity on {lean}`α`, and is meaningful when {lean}`α` is
differentiable at {lean}`x`. The global notion {name}`TauCeti.SmoothForm.IsContactForm` is defined
on smooth forms. -/
structure IsContactFormAt (α : RoughForm I M ℝ 1) (x : M) : Prop where
  /-- A contact form does not vanish, so its kernel is a hyperplane. -/
  ne_zero : α x ≠ 0
  /-- The exterior derivative of a contact form is nondegenerate on its kernel. -/
  nondegenerate : ∀ v ∈ α.ker x, (∀ w ∈ α.ker x, mextDeriv α x ![v, w] = 0) → v = 0

/-- Reversing the coorientation, $`\alpha \mapsto -\alpha`, preserves the contact condition. -/
@[simp]
theorem isContactFormAt_neg_iff {α : RoughForm I M ℝ 1} {x : M} :
    IsContactFormAt (-α) x ↔ IsContactFormAt α x := by
  suffices ∀ α : RoughForm I M ℝ 1, IsContactFormAt α x → IsContactFormAt (-α) x from
    ⟨fun h ↦ neg_neg α ▸ this _ h, this α⟩
  intro α h
  refine ⟨by simpa using h.ne_zero, fun v hv hvw ↦ h.nondegenerate v (by simpa using hv)
    fun w hw ↦ ?_⟩
  have := hvw w (by simpa using hw)
  simpa [mextDeriv_neg] using this

open Topology in
/-- *The contact condition in a chart.* At an interior point {lean}`x₀`, a one-form {lean}`α` is a
contact form exactly when its coordinate expression in the preferred chart at {lean}`x₀` is a
contact form, on the model space, at the chart image of {lean}`x₀`. No regularity of {lean}`α` is
needed: both the value and the exterior derivative of {lean}`α` at {lean}`x₀` are read off this
coordinate expression. -/
theorem isContactFormAt_inChartAt_iff [IsManifold I 1 M] {α : RoughForm I M ℝ 1} {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    IsContactFormAt (I := 𝓘(ℝ, E)) (α.inChartAt x₀) (extChartAt I x₀ x₀) ↔
      IsContactFormAt α x₀ := by
  have hval : α.inChartAt x₀ (extChartAt I x₀ x₀) = α x₀ := α.inChartAt_extChartAt_self x₀
  -- The model range is a neighbourhood of the chart image of an interior point, so the
  -- exterior derivative within it is the flat exterior derivative.
  have hnhds : Set.range I ∈ 𝓝 (extChartAt I x₀ x₀) := range_mem_nhds_isInteriorPoint hx₀
  have hd : mextDeriv (I := 𝓘(ℝ, E)) (α.inChartAt x₀) (extChartAt I x₀ x₀) = mextDeriv α x₀ := by
    refine (mextDeriv_eq_extDeriv (E := E) (F := ℝ) (k := 1) (α.inChartAt x₀) _).trans ?_
    rw [mextDeriv_def, ← extDerivWithin_univ,
      extDerivWithin_congr_set (Filter.eventuallyEqSet_univ.2 hnhds)]
  have hev (v : E) : α.inChartAt x₀ (extChartAt I x₀ x₀) ![v] = α x₀ ![v] :=
    congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ ↦ A ![v]) hval
  refine ⟨fun h ↦ ⟨hval ▸ h.ne_zero, fun v hv hvw ↦ ?_⟩,
    fun h ↦ ⟨hval ▸ h.ne_zero, fun v hv hvw ↦ ?_⟩⟩
  · refine h.nondegenerate v (RoughForm.mem_ker.2 ((hev v).trans (RoughForm.mem_ker.1 hv)))
      fun w hw ↦ (congrArg (fun A ↦ A ![v, w]) hd).trans (hvw w ?_)
    exact RoughForm.mem_ker.2 ((hev w).symm.trans (RoughForm.mem_ker.1 hw))
  · refine h.nondegenerate v (RoughForm.mem_ker.2 ((hev v).symm.trans (RoughForm.mem_ker.1 hv)))
      fun w hw ↦ (congrArg (fun A ↦ A ![v, w]) hd).symm.trans (hvw w ?_)
    exact RoughForm.mem_ker.2 ((hev w).trans (RoughForm.mem_ker.1 hw))

/-- *The contact condition at a point is congruent up to a nonzero factor.* If
$`\beta x = c \alpha x` for a nonzero real number {lean}`c`, and the exterior derivatives satisfy
$`d\beta(x) = c \, d\alpha(x)` on the common hyperplane $`\ker \alpha_x`, then {lean}`β` and
{lean}`α` are contact at {lean}`x` together. Their exterior derivatives may differ off
$`\ker \alpha_x`. -/
theorem isContactFormAt_congr_smul {α β : RoughForm I M ℝ 1} {x : M} {c : ℝ} (hc : c ≠ 0)
    (hval : β x = c • α x)
    (hd : ∀ v ∈ α.ker x, ∀ w ∈ α.ker x, mextDeriv β x ![v, w] = c * mextDeriv α x ![v, w]) :
    IsContactFormAt β x ↔ IsContactFormAt α x := by
  have hker {v : TangentSpace I x} : v ∈ β.ker x ↔ v ∈ α.ker x := by
    rw [RoughForm.mem_ker, RoughForm.mem_ker, hval, _root_.smul_apply,
      smul_eq_mul, mul_eq_zero, or_iff_right hc]
  refine ⟨fun h ↦ ⟨fun h0 ↦ h.ne_zero (by rw [hval, h0, smul_zero]), fun v hv hvw ↦
      h.nondegenerate v (hker.2 hv) fun w hw ↦ ?_⟩,
    fun h ↦ ⟨fun h0 ↦ h.ne_zero ((smul_eq_zero.1 (hval ▸ h0)).resolve_left hc), fun v hv hvw ↦
      h.nondegenerate v (hker.1 hv) fun w hw ↦ ?_⟩⟩
  · rw [hd v hv w (hker.1 hw), hvw w (hker.1 hw), mul_zero]
  · have h := hvw w (hker.2 hw)
    rw [hd v (hker.1 hv) w hw] at h
    exact (mul_eq_zero.1 h).resolve_left hc

/-- *The contact condition at a point is congruent.* Two one-forms with the same value at {lean}`x`
whose exterior derivatives at {lean}`x` agree on the common hyperplane $`\ker \alpha_x` are contact
at {lean}`x` together. Their exterior derivatives may differ off $`\ker \alpha_x`. -/
theorem isContactFormAt_congr {α β : RoughForm I M ℝ 1} {x : M} (hval : β x = α x)
    (hd : ∀ v ∈ α.ker x, ∀ w ∈ α.ker x, mextDeriv β x ![v, w] = mextDeriv α x ![v, w]) :
    IsContactFormAt β x ↔ IsContactFormAt α x :=
  isContactFormAt_congr_smul one_ne_zero (by rw [hval, one_smul]) fun v hv w hw ↦ by
    rw [hd v hv w hw, one_mul]

section Rescaling

variable [IsManifold I 1 M] {α : RoughForm I M ℝ 1} {f : M → ℝ} {x : M}

/-- *Rescaling a contact form*: for a one-form {lean}`α` differentiable at {lean}`x` and a function
{lean}`f` differentiable at {lean}`x` with {lean}`f x ≠ 0`, the one-form $`f \alpha` is a contact
form at {lean}`x` exactly when {lean}`α` is. On $`\ker \alpha_x` the Leibniz rule reads
$`d(f \alpha)_x = f(x) \, d\alpha_x`. -/
theorem isContactFormAt_fun_smul_iff (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x) (hfx : f x ≠ 0) :
    IsContactFormAt (fun y ↦ f y • α y) x ↔ IsContactFormAt α x :=
  isContactFormAt_congr_smul hfx rfl fun v hv w hw ↦ by
    rw [RoughForm.mem_ker] at hv hw
    rw [mextDeriv_fun_smul_apply hf hα, hv, hw]
    ring

end Rescaling

/-- For a smooth one-form, the pointwise contact condition at {lean}`x` is the linear contact
condition {name}`Module.Dual.IsContact` for the covector $`\alpha_x` and the bilinear form of
$`d\alpha_x`. -/
theorem SmoothForm.isContactFormAt_iff_isContact [IsManifold I 2 M] {α : SmoothForm I M ℝ 1}
    {x : M} :
    IsContactFormAt α.val x ↔ Module.Dual.IsContact
      (SmoothForm.degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      ((mextDerivₗ I 1 α).bilinFormAt x) := by
  rw [Module.Dual.isContact_iff_of_isRefl (isAlt_bilinFormAt _ x).isRefl]
  simp only [SmoothForm.degreeOneEquiv_coe_apply, ← mextDeriv_eq_bilinFormAt, ne_eq,
    LinearMap.ext_iff, LinearMap.zero_apply, not_forall]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hn
      push Not at hn
      apply h.ne_zero
      ext v
      have hv : ![v 0] = v := by
        ext i
        fin_cases i
        rfl
      simpa only [hv, FunLike.coe_zero, Pi.zero_apply] using hn (v 0)
    · simpa only [RoughForm.mem_ker] using h.nondegenerate
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨fun hz ↦ hv (by rw [hz]; rfl), ?_⟩
    simpa only [RoughForm.mem_ker] using h

/-- A smooth one-form is contact exactly when it satisfies the pointwise contact condition
at every point. -/
theorem SmoothForm.isContactForm_iff_forall_isContactFormAt [IsManifold I 2 M]
    {α : SmoothForm I M ℝ 1} : α.IsContactForm ↔ ∀ x, IsContactFormAt α.val x :=
  forall_congr' fun _ ↦ SmoothForm.isContactFormAt_iff_isContact.symm

end Pointwise

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a normed space, a one-form {lean}`α` is a contact form at {lean}`x` exactly when the covector
$`\alpha(x)` is a contact covector for the bilinear form of $`d\alpha(x)`. -/
theorem isContactFormAt_modelSpace_iff_isContact {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} {x : E} :
    IsContactFormAt (I := 𝓘(ℝ, E)) α x ↔
      Module.Dual.IsContact (ContinuousAlternatingMap.toDual (α x) : E →ₗ[ℝ] ℝ)
        (ContinuousAlternatingMap.flatL ℝ E ℝ (extDeriv α x)).toLinearMap₁₂ := by
  rw [Module.Dual.isContact_iff_of_isRefl
    (ContinuousAlternatingMap.isAlt_toLinearMap₁₂_flatL (extDeriv α x)).isRefl]
  have hB (v w : E) :
      (ContinuousAlternatingMap.flatL ℝ E ℝ (extDeriv α x)).toLinearMap₁₂ v w =
        extDeriv α x ![v, w] :=
    ContinuousAlternatingMap.flatL_apply_apply _ v w
  simp only [ContinuousLinearMap.coe_coe, ContinuousAlternatingMap.toDual_apply, hB]
  have hd (v w : E) : mextDeriv α x ![v, w] = extDeriv α x ![v, w] :=
    DFunLike.congr_fun (mextDeriv_eq_extDeriv α x) _
  refine ⟨fun h ↦ ⟨fun h0 ↦ h.ne_zero <| RoughForm.ker_eq_top_iff.1 <| eq_top_iff.2 fun v _ ↦
    RoughForm.mem_ker.2 <| (ContinuousAlternatingMap.toDual_apply (α x) v).symm.trans
      (LinearMap.congr_fun h0 v),
    fun v hv hvw ↦ h.nondegenerate v (RoughForm.mem_ker.2 hv) fun w hw ↦
      (hd v w).trans (hvw w (RoughForm.mem_ker.1 hw))⟩,
    fun ⟨h0, h⟩ ↦ ⟨fun hz ↦ h0 <| LinearMap.ext fun v ↦
      (ContinuousAlternatingMap.toDual_apply (α x) v).trans (by rw [hz]; rfl),
      fun v hv hvw ↦ h v (RoughForm.mem_ker.1 hv) fun w hw ↦
        (hd v w).symm.trans (hvw w (RoughForm.mem_ker.2 hw))⟩⟩

end ModelSpace

end TauCeti
