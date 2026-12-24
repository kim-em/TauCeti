/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.StableHamiltonian
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import scripts.DocRoles

set_option doc.verso true

/-!
# The Reeb vector field of a contact form

Let $`\alpha` be a contact form on a finite-dimensional manifold $`M`. At each point $`x`, the
two-form $`d\alpha_x` is nondegenerate on the hyperplane $`\xi_x = \ker \alpha_x`, so it has a
one-dimensional kernel transverse to $`\xi_x`. The *Reeb vector field* $`R_{\alpha}`
({forward}`TauCeti.SmoothForm.reebVectorField`) is the vector field spanning this kernel and
normalized by $`\alpha`:

$`\alpha(R_{\alpha}) = 1`, $`\iota_{R_{\alpha}} d\alpha = 0`.

These two equations determine $`R_{\alpha}` uniquely
({forward}`TauCeti.SmoothForm.IsContactForm.eq_reebVectorField_iff`), and it is enough to test the
second one against vectors of $`\xi`
({forward}`TauCeti.SmoothForm.IsContactForm.eq_reebVectorField_iff_kerDistribution`). At each point
the tangent space splits as $`\xi_x \oplus \mathbb{R} R_{\alpha}(x)`.

Unlike the contact distribution $`\xi`, the Reeb field depends on the contact form, not only on its
kernel. For a nowhere vanishing function $`f`, the *rescaling law*
({forward}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_add_iff`) reads

$`R_{f \alpha} = R_{\alpha} / f + Y`,

where $`Y` is the unique vector field in $`\xi` with $`d\alpha(Y, w) = df(w) / f^2` for all
$`w \in \xi`. Where $`f \ne 0` it takes the normalized form
({forward}`TauCeti.SmoothForm.IsContactForm.smul_reebVectorField_eq_add_iff`)

$`R_{f \alpha} = (R_{\alpha} + Z) / f`,

where $`Z = f Y = f R_{f \alpha} - R_{\alpha}` is the unique vector field in $`\xi` with
$`d\alpha(Z, w) = df(w) / f` for all $`w \in \xi`
({forward}`TauCeti.SmoothForm.IsContactForm.eq_smul_reebVectorField_sub_reebVectorField_iff`).
Evaluating $`\alpha` on it gives $`\alpha(R_{f \alpha}) = 1 / f`
({forward}`TauCeti.SmoothForm.IsContactForm.apply_reebVectorField_of_eq_smul`), which is where the
factor $`f^2` in the equation for $`Y` comes from. For a constant $`c` this gives
$`R_{c \alpha} = R_{\alpha} / c` ({forward}`TauCeti.SmoothForm.IsContactForm.reebVectorField_smul`),
and in particular $`R_{-\alpha} = -R_{\alpha}`; the same holds for a locally constant factor
({forward}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_of_isLocallyConstant`).

The Reeb vector field is the characteristic vector field of the stable Hamiltonian structure
$`(\alpha, d\alpha)` ({forward}`TauCeti.SmoothForm.characteristicVectorField_mextDerivₗ`), so its
basic equations are the special case $`\omega = d\alpha` of those in
{module}`TauCeti.Geometry.Contact.StableHamiltonian`. The rescaling law is pointwise linear algebra
at each point, applying {name}`Module.Dual.reebVector` to the covector $`\alpha_x` and the bilinear
form $`d\alpha_x`.

## Main declarations

* {forward}`TauCeti.SmoothForm.reebVectorField`: the Reeb vector field of a one-form.
* {forward}`TauCeti.SmoothForm.reebVectorField_congr`: the Reeb vector at a point only depends on
  the values of the form and of its exterior derivative there.
* {forward}`TauCeti.SmoothForm.IsContactForm.apply_reebVectorField`,
  {forward}`TauCeti.SmoothForm.IsContactForm.mextDeriv_reebVectorField_left`: the Reeb equations,
  with pointwise versions {forward}`TauCeti.SmoothForm.apply_reebVectorField_of_isContactFormAt` and
  {forward}`TauCeti.SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt` at a single
  contact point.
* {forward}`TauCeti.SmoothForm.IsContactForm.interior_mextDeriv_reebVectorField`: the second Reeb
  equation $`\iota_{R_{\alpha}} d\alpha = 0` as an identity of one-forms.
* {forward}`TauCeti.SmoothForm.IsContactForm.eq_reebVectorField_iff`: uniqueness, with the pointwise
  version {forward}`TauCeti.SmoothForm.eq_reebVectorField_iff_of_isContactFormAt`.
* {forward}`TauCeti.SmoothForm.IsContactForm.isCompl_kerDistribution_span_reebVectorField`: the
  splitting $`T_x M = \xi_x \oplus \mathbb{R} R_{\alpha}(x)`.
* {forward}`TauCeti.SmoothForm.reebProj`: the projection $`v \mapsto v - \alpha(v) R_{\alpha}` along
  the Reeb vector, onto $`\ker \alpha_x` at contact points.
* {forward}`TauCeti.SmoothForm.apply_eq_apply_reebVectorField_mul_of_isContactFormAt`: a covector
  vanishing on $`\ker \alpha_x` is $`\varphi(R_{\alpha}) \alpha_x`.
* {forward}`TauCeti.SmoothForm.IsContactForm.exists_contMDiffAt_and_mvfderiv_reebVectorField_eq_one`:
  existence of a function $`g`, $`C^n` at $`x`, with $`dg_x(R_{\alpha} x) = 1`.
* {forward}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_add_iff`: the rescaling
  law.
* {forward}`TauCeti.SmoothForm.IsContactForm.smul_reebVectorField_eq_add_iff`: its normalized form
  $`f R_{f \alpha} = R_{\alpha} + Z`.
* {forward}`TauCeti.SmoothForm.IsContactForm.eq_smul_reebVectorField_sub_reebVectorField_iff`: the
  correction $`Z = f R_{f \alpha} - R_{\alpha}` is the unique such vector.
* {forward}`TauCeti.SmoothForm.IsContactForm.apply_reebVectorField_of_eq_smul`:
  $`\alpha(R_{f \alpha}) = 1 / f`.
* {forward}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_of_isLocallyConstant`:
  $`R_{c \alpha} = R_{\alpha} / c` for a locally constant $`c`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Section 1.1.
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The *Reeb vector field* of a one-form {lean}`α`: at each point {lean}`x`, the tangent vector
$`R` with $`\alpha_x(R) = 1` and $`d\alpha_x(R, w) = 0` for every $`w \in \ker \alpha_x`. For a
contact form on a finite-dimensional manifold it exists and is unique
({forward}`TauCeti.SmoothForm.IsContactForm.eq_reebVectorField_iff`); it is the characteristic
vector field of the pair $`(\alpha, d\alpha)`, the Reeb vector {name}`Module.Dual.reebVector` of the
covector $`\alpha_x` for the bilinear form $`d\alpha_x`. -/
def reebVectorField (α : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  α.characteristicVectorField (mextDerivₗ I 1 α) x

/-- The characteristic vector field of a one-form {lean}`α` and its exterior derivative is the Reeb
vector field of {lean}`α`. -/
@[simp]
theorem characteristicVectorField_mextDerivₗ (α : SmoothForm I M ℝ 1) :
    α.characteristicVectorField (mextDerivₗ I 1 α) = α.reebVectorField :=
  (rfl)

/-- The Reeb vector of a one-form at a point only depends on the values at that point of the form
and of its exterior derivative. -/
theorem reebVectorField_congr {α β : SmoothForm I M ℝ 1} {x : M} (h : α.val x = β.val x)
    (hd : mextDeriv α.val x = mextDeriv β.val x) :
    α.reebVectorField x = β.reebVectorField x := by
  rw [reebVectorField, reebVectorField, characteristicVectorField_def,
    characteristicVectorField_def]
  congr 1
  · ext v
    rw [degreeOneEquiv_coe_apply, degreeOneEquiv_coe_apply, h]
  · ext v w
    rw [bilinFormAt_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, mextDerivₗ_apply, hd]

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}

/-- *Characterization of the Reeb vector field*, tested on the contact distribution:
$`R_{\alpha}(x)` is the unique tangent vector {lean}`v` with $`\alpha(v) = 1` and
$`d\alpha(v, w) = 0` for all $`w \in \ker \alpha_x`. -/
theorem IsContactForm.eq_reebVectorField_iff_kerDistribution (hα : α.IsContactForm) {x : M}
    {v : TangentSpace I x} :
    v = α.reebVectorField x ↔
      α.val x ![v] = 1 ∧ ∀ w : TangentSpace I x, α.val x ![w] = 0 → mextDeriv α.val x ![v, w] = 0
          := by
  rw [reebVectorField, characteristicVectorField_def,
    (isContactForm_def.1 hα x).eq_reebVector_iff]
  simp only [degreeOneEquiv_coe_apply, ← mextDeriv_eq_bilinFormAt]

/-- At a point where {lean}`α` is a contact form, {lean}`α` takes the value $`1` on the Reeb vector.
-/
theorem apply_reebVectorField_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x) :
    α.val x ![α.reebVectorField x] = 1 := by
  rw [← characteristicVectorField_mextDerivₗ]
  exact apply_characteristicVectorField (isContactFormAt_iff_isContact.1 h)

/-- At a point where {lean}`α` is a contact form, the Reeb vector lies in the kernel of
$`d\alpha_x`. -/
theorem mextDeriv_reebVectorField_left_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x)
    (w : TangentSpace I x) : mextDeriv α.val x ![α.reebVectorField x, w] = 0 := by
  rw [← characteristicVectorField_mextDerivₗ, ← mextDerivₗ_apply]
  exact apply_characteristicVectorField_left (isContactFormAt_iff_isContact.1 h) w

/-- At a point where {lean}`α` is a contact form, $`d\alpha_x` vanishes when its second argument is
the Reeb vector. -/
theorem mextDeriv_reebVectorField_right_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x)
    (w : TangentSpace I x) : mextDeriv α.val x ![w, α.reebVectorField x] = 0 := by
  rw [← characteristicVectorField_mextDerivₗ, ← mextDerivₗ_apply]
  exact apply_characteristicVectorField_right (isContactFormAt_iff_isContact.1 h) w

/-- *Characterization of the Reeb vector at a contact point*: if {lean}`α` is a contact form at
{lean}`x`, $`R_{\alpha}(x)` is the unique tangent vector {lean}`v` with $`\alpha(v) = 1` and
$`\iota_v d\alpha = 0`. -/
theorem eq_reebVectorField_iff_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x)
    {v : TangentSpace I x} :
    v = α.reebVectorField x ↔
      α.val x ![v] = 1 ∧ ∀ w : TangentSpace I x, mextDeriv α.val x ![v, w] = 0 := by
  rw [reebVectorField, eq_characteristicVectorField_iff (isContactFormAt_iff_isContact.1 h),
    mextDerivₗ_apply]

/-- A contact form takes the value $`1` on its Reeb vector field. -/
@[simp]
theorem IsContactForm.apply_reebVectorField (hα : α.IsContactForm) (x : M) :
    α.val x ![α.reebVectorField x] = 1 :=
  apply_reebVectorField_of_isContactFormAt (isContactForm_iff_forall_isContactFormAt.1 hα x)

/-- The Reeb vector field lies in the kernel of $`d\alpha`: $`\iota_{R_{\alpha}} d\alpha = 0`. -/
@[simp]
theorem IsContactForm.mextDeriv_reebVectorField_left (hα : α.IsContactForm) (x : M)
    (w : TangentSpace I x) : mextDeriv α.val x ![α.reebVectorField x, w] = 0 :=
  mextDeriv_reebVectorField_left_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 hα x) w

/-- The Reeb vector field lies in the kernel of $`d\alpha`: $`d\alpha` vanishes when its second
argument is the Reeb vector field. -/
@[simp]
theorem IsContactForm.mextDeriv_reebVectorField_right (hα : α.IsContactForm) (x : M)
    (w : TangentSpace I x) : mextDeriv α.val x ![w, α.reebVectorField x] = 0 :=
  mextDeriv_reebVectorField_right_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 hα x) w

/-- The second Reeb equation as an identity of one-forms: $`\iota_{R_{\alpha}} d\alpha = 0`. -/
theorem IsContactForm.interior_mextDeriv_reebVectorField (hα : α.IsContactForm) :
    (mextDeriv α.val).interior α.reebVectorField = 0 :=
  hα.isStableHamiltonian.interior_mextDeriv_characteristicVectorField

/-- *Characterization of the Reeb vector field*: $`R_{\alpha}(x)` is the unique tangent vector
{lean}`v` with $`\alpha(v) = 1` and $`\iota_v d\alpha = 0`. -/
theorem IsContactForm.eq_reebVectorField_iff (hα : α.IsContactForm) {x : M}
    {v : TangentSpace I x} :
    v = α.reebVectorField x ↔
      α.val x ![v] = 1 ∧ ∀ w : TangentSpace I x, mextDeriv α.val x ![v, w] = 0 :=
  eq_reebVectorField_iff_of_isContactFormAt (isContactForm_iff_forall_isContactFormAt.1 hα x)

/-- The Reeb vector field of a contact form vanishes nowhere. -/
theorem IsContactForm.reebVectorField_ne_zero (hα : α.IsContactForm) (x : M) :
    α.reebVectorField x ≠ 0 :=
  characteristicVectorField_ne_zero (isContactForm_def.1 hα x)

/-- The Reeb vector field is transverse to the contact distribution. -/
theorem IsContactForm.reebVectorField_notMem_kerDistribution (hα : α.IsContactForm) (x : M) :
    α.reebVectorField x ∉ α.kerDistribution x :=
  characteristicVectorField_notMem_kerDistribution (isContactForm_def.1 hα x)

/-- The tangent space of a contact manifold splits as the contact hyperplane plus the Reeb line,
$`T_x M = \xi_x \oplus \mathbb{R} R_{\alpha}(x)`. -/
theorem IsContactForm.isCompl_kerDistribution_span_reebVectorField (hα : α.IsContactForm)
    (x : M) : IsCompl (α.kerDistribution x) (ℝ ∙ α.reebVectorField x) :=
  isCompl_kerDistribution_span_characteristicVectorField (isContactForm_def.1 hα x)

/-- At any point {lean}`x` and for any regularity {lean}`n`, there exists a function
$`g : M \to \mathbb{R}`, $`C^n` at {lean}`x`, with $`dg_x(R_{\alpha} x) = 1`, whose level
$`\{g = g(x)\}` is a local section transverse to the Reeb vector field. -/
theorem IsContactForm.exists_contMDiffAt_and_mvfderiv_reebVectorField_eq_one
    (hα : α.IsContactForm) (n : ℕ∞ω) (x : M) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) n g x ∧ mvfderiv I g x (α.reebVectorField x) = 1 :=
  exists_contMDiffAt_mvfderiv_eq_one (hα.reebVectorField_ne_zero x) n

/-- At a point where {lean}`α` is a contact form, removing its Reeb component
$`\alpha(v) R_{\alpha}` from a tangent vector {lean}`v` leaves a vector of $`\ker \alpha_x`. -/
theorem sub_smul_reebVectorField_mem_kerDistribution_of_isContactFormAt {x : M}
    (h : IsContactFormAt α.val x) (v : TangentSpace I x) :
    v - α.val x ![v] • α.reebVectorField x ∈ α.kerDistribution x := by
  simp [mem_kerDistribution, ContinuousAlternatingMap.vecCons_smul,
    apply_reebVectorField_of_isContactFormAt h]

/-- Removing its Reeb component $`\alpha(v) R_{\alpha}` from a tangent vector {lean}`v` leaves a
vector of the contact distribution. -/
theorem IsContactForm.sub_smul_reebVectorField_mem_kerDistribution (hα : α.IsContactForm)
    {x : M} (v : TangentSpace I x) :
    v - α.val x ![v] • α.reebVectorField x ∈ α.kerDistribution x :=
  sub_smul_reebVectorField_mem_kerDistribution_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 hα x) v

/-! ### The projection along the Reeb vector -/

omit [FiniteDimensional ℝ E] in
/-- The projection $`v \mapsto v - \alpha(v) R_{\alpha}` of $`T_x M` along the Reeb vector. At a
contact point it projects onto $`\ker \alpha_x`
({forward}`TauCeti.SmoothForm.apply_reebProj_of_isContactFormAt`). -/
def reebProj (α : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) - (degreeOneEquiv α x).smulRight (α.reebVectorField x)

omit [FiniteDimensional ℝ E] in
theorem reebProj_apply (α : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    α.reebProj x v = v - α.val x ![v] • α.reebVectorField x := by
  simp [reebProj]

omit [FiniteDimensional ℝ E] in
/-- A tangent vector is its projection along the Reeb vector plus its Reeb component. -/
theorem reebProj_add_smul_reebVectorField (x : M) (v : TangentSpace I x) :
    α.reebProj x v + α.val x ![v] • α.reebVectorField x = v := by
  rw [reebProj_apply, sub_add_cancel]

/-- At a contact point, the projection along the Reeb vector lands in $`\ker \alpha_x`. -/
theorem apply_reebProj_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x)
    (v : TangentSpace I x) : α.val x ![α.reebProj x v] = 0 := by
  rw [reebProj_apply]
  exact mem_kerDistribution.1 (sub_smul_reebVectorField_mem_kerDistribution_of_isContactFormAt h v)

/-- At a contact point, the projection along the Reeb vector kills the Reeb vector. -/
theorem reebProj_reebVectorField_of_isContactFormAt {x : M} (h : IsContactFormAt α.val x) :
    α.reebProj x (α.reebVectorField x) = 0 := by
  rw [reebProj_apply, apply_reebVectorField_of_isContactFormAt h, one_smul, sub_self]

omit [FiniteDimensional ℝ E] in
/-- The projection along the Reeb vector fixes $`\ker \alpha_x`. -/
theorem reebProj_of_apply_eq_zero {x : M} {v : TangentSpace I x} (hv : α.val x ![v] = 0) :
    α.reebProj x v = v := by
  rw [reebProj_apply, hv, zero_smul, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- A covector composed with the projection along the Reeb vector. -/
theorem comp_reebProj (x : M) (φ : TangentSpace I x →L[ℝ] ℝ) :
    φ.comp (α.reebProj x) = φ - φ (α.reebVectorField x) • degreeOneEquiv α x := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, reebProj_apply, map_sub, map_smul,
    sub_apply, smul_apply, degreeOneEquiv_apply_apply_vec, smul_eq_mul]
  ring

/-- At a contact point, a covector vanishing on $`\ker \alpha_x` is the multiple
$`\varphi(R_{\alpha}) \alpha_x` of $`\alpha_x`. -/
theorem apply_eq_apply_reebVectorField_mul_of_isContactFormAt {x : M}
    (h : IsContactFormAt α.val x) {φ : TangentSpace I x →L[ℝ] ℝ}
    (hφ : ∀ v, α.val x ![v] = 0 → φ v = 0) (v : TangentSpace I x) :
    φ v = φ (α.reebVectorField x) * α.val x ![v] := by
  have h₀ := DFunLike.congr_fun (comp_reebProj (α := α) x φ) v
  rw [ContinuousLinearMap.comp_apply, hφ _ (apply_reebProj_of_isContactFormAt h v), sub_apply,
    smul_apply, degreeOneEquiv_apply_apply_vec, smul_eq_mul, eq_comm, sub_eq_zero] at h₀
  exact h₀

/-- *Rescaling law for the Reeb vector field.* Let {lean}`α` be a contact form and
$`\beta = f \alpha` for a function {lean}`f`, $`C^1` at {lean}`x`. Then
$`R_{\beta}(x) = R_{\alpha}(x) / f(x) + y` exactly when {lean}`y` lies in $`\xi_x = \ker \alpha_x`
and $`d\alpha(y, w) = df(w) / f(x)^2` for all $`w \in \xi_x`. In particular
$`R_{\beta}(x) - R_{\alpha}(x) / f(x)` is the unique such vector. For $`f(x) = 0` both sides say
$`y = 0`, by the junk values $`0^{-1} = 0` and $`\operatorname{df}(w) / 0 = 0`. -/
theorem IsContactForm.reebVectorField_eq_inv_smul_add_iff (hα : α.IsContactForm)
    {β : SmoothForm I M ℝ 1} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x)
    (hβ : ∀ y, β.val y = f y • α.val y) (y : TangentSpace I x) :
    β.reebVectorField x = (f x)⁻¹ • α.reebVectorField x + y ↔
      α.val x ![y] = 0 ∧ ∀ w : TangentSpace I x, α.val x ![w] = 0 →
        mextDeriv α.val x ![y, w] = mvfderiv I f x w / f x ^ 2 := by
  set a := (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
  have ha : ∀ v, a v = α.val x ![v] := degreeOneEquiv_coe_apply α x
  have hb : (degreeOneEquiv β x : TangentSpace I x →ₗ[ℝ] ℝ) = f x • a := by
    ext v
    rw [degreeOneEquiv_coe_apply, hβ, LinearMap.smul_apply, _root_.smul_apply,
      ha]
  -- The Leibniz rule `d(f α) = df ∧ α + f dα`, evaluated against a vector of `ker α`.
  have hdβ : ∀ v w, a w = 0 → (mextDerivₗ I 1 β).bilinFormAt x v w =
      f x * (mextDerivₗ I 1 α).bilinFormAt x v w -
        (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℝ) w * a v := by
    intro v w hw
    have hβ' : β.val = fun y ↦ f y • α.val y := funext hβ
    rw [ha] at hw
    simp only [← mextDeriv_eq_bilinFormAt, hβ', mextDeriv_fun_smul_apply
      (hf.mdifferentiableAt one_ne_zero) (α.mdifferentiableAt x), hw, ha,
      ContinuousLinearMap.coe_coe]
    ring
  rw [reebVectorField, reebVectorField, characteristicVectorField_def,
    characteristicVectorField_def, hb,
    (isContactForm_def.1 hα x).reebVector_smul_eq_inv_smul_add_iff hdβ y]
  simp only [degreeOneEquiv_coe_apply, ← mextDeriv_eq_bilinFormAt]
  simp only [ContinuousLinearMap.coe_coe]

/-- *Normalized rescaling law for the Reeb vector field.* Let {lean}`α` be a contact form and
$`\beta = f \alpha` for a function {lean}`f`, $`C^1` at {lean}`x`, with $`f(x) \ne 0`. Then
$`f(x) R_{\beta}(x) = R_{\alpha}(x) + z`, that is $`R_{\beta}(x) = (R_{\alpha}(x) + z) / f(x)`,
exactly when {lean}`z` lies in $`\xi_x = \ker \alpha_x` and $`d\alpha(z, w) = df(w) / f(x)` for all
$`w \in \xi_x`. In particular $`f(x) R_{\beta}(x) - R_{\alpha}(x)` is the unique such vector. -/
theorem IsContactForm.smul_reebVectorField_eq_add_iff (hα : α.IsContactForm)
    {β : SmoothForm I M ℝ 1} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x)
    (hfx : f x ≠ 0) (hβ : ∀ y, β.val y = f y • α.val y) (z : TangentSpace I x) :
    f x • β.reebVectorField x = α.reebVectorField x + z ↔
      α.val x ![z] = 0 ∧ ∀ w : TangentSpace I x, α.val x ![w] = 0 →
        mextDeriv α.val x ![z, w] = mvfderiv I f x w / f x := by
  -- This is the rescaling law for the correction `y = z / f(x)`.
  rw [← eq_inv_smul_iff₀ hfx, smul_add, hα.reebVectorField_eq_inv_smul_add_iff hf hβ,
    ContinuousAlternatingMap.vecCons_smul, smul_eq_zero, or_iff_right (inv_ne_zero hfx)]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [ContinuousAlternatingMap.vecCons_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hfx]
  field_simp

/-- *The correction term of the rescaled Reeb vector field.* Let {lean}`α` be a contact form and
$`\beta = f \alpha` for a function {lean}`f`, $`C^1` at {lean}`x` with $`f(x) \ne 0`. The vector
$`f(x) R_{\beta}(x) - R_{\alpha}(x)` is the unique $`z \in \xi_x = \ker \alpha_x` with
$`d\alpha(z, w) = df(w) / f(x)` for all $`w \in \xi_x`, so that
$`R_{\beta}(x) = (R_{\alpha}(x) + z) / f(x)`. -/
theorem IsContactForm.eq_smul_reebVectorField_sub_reebVectorField_iff
    (hα : α.IsContactForm) {β : SmoothForm I M ℝ 1} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x) (hfx : f x ≠ 0) (hβ : ∀ y, β.val y = f y • α.val y)
    (z : TangentSpace I x) :
    z = f x • β.reebVectorField x - α.reebVectorField x ↔
      α.val x ![z] = 0 ∧ ∀ w : TangentSpace I x, α.val x ![w] = 0 →
        mextDeriv α.val x ![z, w] = mvfderiv I f x w / f x := by
  rw [← hα.smul_reebVectorField_eq_add_iff hf hfx hβ, eq_sub_iff_add_eq', eq_comm]

/-- *The contact form on the rescaled Reeb vector field.* Let {lean}`α` be a contact form and
$`\beta = f \alpha` for a function {lean}`f`, $`C^1` at {lean}`x`. Then
$`\alpha(R_{\beta}(x)) = 1 / f(x)`. For $`f(x) = 0` both sides are $`0`, by the junk value
$`0^{-1} = 0`. -/
theorem IsContactForm.apply_reebVectorField_of_eq_smul (hα : α.IsContactForm)
    {β : SmoothForm I M ℝ 1} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x)
    (hβ : ∀ y, β.val y = f y • α.val y) : α.val x ![β.reebVectorField x] = (f x)⁻¹ := by
  -- By the rescaling law, `R_β(x) = R_α(x) / f(x) + y` with `y ∈ ξ_x`.
  have hy := (hα.reebVectorField_eq_inv_smul_add_iff hf hβ _).1
    (add_sub_cancel _ _).symm
  rw [← add_sub_cancel ((f x)⁻¹ • α.reebVectorField x) (β.reebVectorField x),
    ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul,
    hα.apply_reebVectorField, hy.1, smul_eq_mul, mul_one, add_zero]

/-- *Reeb vector field under a locally constant rescaling.* If $`\beta = c \alpha` for a locally
constant function {lean}`c`, such as a constant on each connected component, then
$`R_{\beta} = R_{\alpha} / c`. -/
theorem IsContactForm.reebVectorField_eq_inv_smul_of_isLocallyConstant (hα : α.IsContactForm)
    {β : SmoothForm I M ℝ 1} {c : M → ℝ} (hc : IsLocallyConstant c)
    (hβ : ∀ y, β.val y = c y • α.val y) (x : M) :
    β.reebVectorField x = (c x)⁻¹ • α.reebVectorField x := by
  simpa using (hα.reebVectorField_eq_inv_smul_add_iff (hc.contMDiff x) hβ 0).2
    ⟨(α.val x).map_coord_zero (m := ![0]) 0 rfl, fun w _ ↦ by
      rw [hc.mvfderiv_eq_zero x, zero_apply, zero_div]
      exact (mextDeriv α.val x).map_coord_zero (m := ![0, w]) 0 rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Multiplying a contact form by a constant {lean}`c` divides its Reeb vector field by {lean}`c`.
For $`c = 0` both sides are $`0`. Unlike the locally constant version
{name}`TauCeti.SmoothForm.IsContactForm.reebVectorField_eq_inv_smul_of_isLocallyConstant`, this
needs no finite-dimensionality. -/
theorem IsContactForm.reebVectorField_smul (hα : α.IsContactForm) (c : ℝ) (x : M) :
    (c • α).reebVectorField x = c⁻¹ • α.reebVectorField x := by
  have ha : (degreeOneEquiv (c • α) x : TangentSpace I x →ₗ[ℝ] ℝ) =
      c • (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) := by
    ext v
    simp only [degreeOneEquiv_coe_apply, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply,
      _root_.smul_apply]
  have hB : (mextDerivₗ I 1 (c • α)).bilinFormAt x = c • (mextDerivₗ I 1 α).bilinFormAt x := by
    ext v w
    simp only [map_smul, bilinFormAt_apply, SmoothBundleForm.eval₂_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply]
  rw [reebVectorField, reebVectorField, characteristicVectorField_def,
    characteristicVectorField_def, ha]
  rcases eq_or_ne c 0 with rfl | hc
  · -- The zero covector has the junk Reeb vector `0`.
    rw [zero_smul, Module.Dual.reebVector_zero, inv_zero, zero_smul]
  · rw [hB, Module.Dual.reebVector_smul_bilinForm hc, (isContactForm_def.1 hα x).reebVector_smul hc]

omit [FiniteDimensional ℝ E] in
/-- The Reeb vector field of $`-\alpha` is $`-R_{\alpha}`. -/
theorem IsContactForm.reebVectorField_neg (hα : α.IsContactForm) (x : M) :
    (-α).reebVectorField x = -α.reebVectorField x := by
  rw [← neg_one_smul ℝ α, hα.reebVectorField_smul, inv_neg, inv_one, neg_one_smul]

end SmoothForm

end TauCeti
