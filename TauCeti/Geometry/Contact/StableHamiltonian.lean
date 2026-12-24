/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import scripts.DocRoles

set_option doc.verso true

/-!
# Stable Hamiltonian structures

A *stable Hamiltonian structure* on a manifold $`M` is a pair $`(\alpha, \omega)` of a one-form and
a closed two-form such that, at every point $`x`, the covector $`\alpha_x` is nonzero and
$`\omega_x` is nondegenerate on the hyperplane $`\ker \alpha_x`, and such that
$`\ker \omega \subseteq \ker d\alpha` ({forward}`TauCeti.SmoothForm.IsStableHamiltonian`). On a
manifold of dimension $`2m - 1` the pointwise condition says that $`\omega` has rank $`2m - 2` and
$`\alpha \land \omega^{m - 1}` vanishes nowhere; we use the equivalent linear formulation
{name}`Module.Dual.IsContact` of $`\alpha_x` for $`\omega_x`, which needs no dimension index. The
manifold then has odd dimension ({forward}`TauCeti.SmoothForm.IsStableHamiltonian.odd_finrank`). On
an oriented manifold, positivity of $`\alpha \land \omega^{m - 1}` is a compatibility of
$`(\alpha, \omega)` with the orientation, which is not imposed here.

The *characteristic vector field* $`R` of $`(\alpha, \omega)`
({forward}`TauCeti.SmoothForm.characteristicVectorField`) spans the kernel line of $`\omega`, the
tangent line of its characteristic foliation
({name (scope := "TauCeti.Geometry.Manifold.TwoForm.Kernel")}`TauCeti.SmoothForm.characteristicFoliation`),
and is normalized by $`\alpha`. It is the unique vector field with

$`\alpha(R) = 1`, $`\iota_R \omega = 0`,

({forward}`TauCeti.SmoothForm.eq_characteristicVectorField_iff`), and the stability condition
$`\ker \omega \subseteq \ker d\alpha` is the further equation $`\iota_R d\alpha = 0`
({forward}`TauCeti.SmoothForm.isStableHamiltonian_iff_mextDeriv_characteristicVectorField`). These
are the end data of the cylindrical compactness theorem of
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder: holomorphic curves in $`\mathbb{R} \times M` are taken
for almost complex structures sending $`\partial_s` to $`R`, and their energy is built from
$`\alpha` and $`\omega`.

Two cases are basic.

* For a contact form $`\alpha`, the pair $`(\alpha, d\alpha)` is a stable Hamiltonian structure
  ({forward}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian`). Its characteristic field is by
  definition the Reeb vector field
  ({name (scope := "TauCeti.Geometry.Contact.Reeb")}`TauCeti.SmoothForm.reebVectorField` in
  {module -checked}`TauCeti.Geometry.Contact.Reeb`), whose API is the special case
  $`\omega = d\alpha` of the one here.
* For a closed one-form $`\alpha`, the stability condition is empty: $`(\alpha, \omega)` is a stable
  Hamiltonian structure as soon as $`\omega` is closed and nondegenerate on $`\ker \alpha`
  ({forward}`TauCeti.SmoothForm.isStableHamiltonian_of_isClosed`). This is the Levi-flat case; the
  product $`S^1 \times \Sigma` with $`\alpha = d\theta` and $`\omega` an area form on $`\Sigma` is
  of this kind. On a normed space, constant forms give examples
  ({forward}`TauCeti.SmoothForm.isStableHamiltonian_const`).

## Main declarations

* {forward}`TauCeti.SmoothForm.characteristicVectorField`: the characteristic vector field of a
  one-form and a two-form.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian`: stable Hamiltonian structures.
* {forward}`TauCeti.SmoothForm.isStableHamiltonian_iff`: the elementwise statement.
* {forward}`TauCeti.SmoothForm.apply_characteristicVectorField`,
  {forward}`TauCeti.SmoothForm.interior_characteristicVectorField`,
  {forward}`TauCeti.SmoothForm.IsStableHamiltonian.interior_mextDeriv_characteristicVectorField`:
  the equations $`\alpha(R) = 1`, $`\iota_R \omega = 0` and $`\iota_R d\alpha = 0`. The first two,
  and the uniqueness and splitting statements, need only that $`\alpha_x` is contact for
  $`\omega_x`.
* {forward}`TauCeti.SmoothForm.eq_characteristicVectorField_iff`: uniqueness.
* {forward}`TauCeti.SmoothForm.isCompl_kerDistribution_span_characteristicVectorField`: the
  splitting $`T_x M = \ker \alpha_x \oplus \mathbb{R} R(x)`.
* {forward}`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian`,
  {forward}`TauCeti.SmoothForm.isStableHamiltonian_of_isClosed`: the contact and Levi-flat cases.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1.
* K. Cieliebak, K. Mohnke, _Compactness for punctured holomorphic curves_, J. Symplectic Geom. 3
  (2005), 589–654, §2.
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The *characteristic vector field* of a one-form {lean}`α` and a two-form {lean}`ω`: at each
point {lean}`x`, the tangent vector $`R` with $`\alpha_x(R) = 1` and $`\omega_x(R, w) = 0` for every
$`w \in \ker \alpha_x`, the Reeb vector {name}`Module.Dual.reebVector` of the covector $`\alpha_x`
for the bilinear form $`\omega_x`. For a stable Hamiltonian structure, or whenever $`\alpha_x` is
contact for $`\omega_x`, it exists and is unique, and spans the kernel of {lean}`ω`
({forward}`TauCeti.SmoothForm.eq_characteristicVectorField_iff`). -/
def characteristicVectorField (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2) (x : M) :
    TangentSpace I x :=
  Module.Dual.reebVector (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x)

/-- The characteristic vector field is pointwise the Reeb vector of $`\alpha_x` for $`\omega_x`. -/
theorem characteristicVectorField_def (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2) (x : M) :
    α.characteristicVectorField ω x =
      Module.Dual.reebVector (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x) :=
  (rfl)

/-- A pair $`(\alpha, \omega)` of a one-form and a two-form is a *stable Hamiltonian structure* when
{lean}`ω` is closed, at every point $`x` the covector $`\alpha_x` is nonzero and $`\omega_x` is
nondegenerate on $`\ker \alpha_x`, and the kernel of $`\omega_x` lies in the kernel of $`d\alpha_x`.
-/
structure IsStableHamiltonian (α : SmoothForm I M ℝ 1) (ω : SmoothForm I M ℝ 2) : Prop where
  /-- The two-form is closed. -/
  isClosed : ω.IsClosed
  /-- At every point, $`\alpha_x` is nonzero and $`\omega_x` is nondegenerate on $`\ker \alpha_x`.
-/
  isContact : ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
    (ω.bilinFormAt x)
  /-- The kernel of {lean}`ω` lies in the kernel of $`d\alpha`. -/
  ker_le_ker : ∀ x, LinearMap.ker (ω.bilinFormAt x) ≤
    LinearMap.ker ((mextDerivₗ I 1 α).bilinFormAt x)

variable {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- The kernel condition of a stable Hamiltonian structure, elementwise: a vector {lean}`v` with
$`\omega(v, \cdot) = 0` also satisfies $`d\alpha(v, \cdot) = 0`. -/
theorem IsStableHamiltonian.mextDeriv_eq_zero (h : α.IsStableHamiltonian ω) {x : M}
    {v : TangentSpace I x} (hv : ∀ w, ω.val x ![v, w] = 0) (w : TangentSpace I x) :
    mextDeriv α.val x ![v, w] = 0 :=
  mem_ker_bilinFormAt_mextDerivₗ_iff.1 (h.ker_le_ker x (mem_ker_bilinFormAt_iff.2 hv)) w

/-- *Stable Hamiltonian structures, elementwise.* $`(\alpha, \omega)` is a stable Hamiltonian
structure exactly when {lean}`ω` is closed, at each point {lean}`α` does not vanish and the only
vector of $`\ker \alpha` which is {lean}`ω`-orthogonal to all of $`\ker \alpha` is zero, and every
vector $`v` with $`\omega(v, \cdot) = 0` satisfies $`d\alpha(v, \cdot) = 0`. -/
theorem isStableHamiltonian_iff :
    α.IsStableHamiltonian ω ↔
      ω.IsClosed ∧
        (∀ x, (∃ v : TangentSpace I x, α.val x ![v] ≠ 0) ∧
          ∀ v : TangentSpace I x, α.val x ![v] = 0 →
            (∀ w : TangentSpace I x, α.val x ![w] = 0 → ω.val x ![v, w] = 0) → v = 0) ∧
        ∀ x (v : TangentSpace I x), (∀ w, ω.val x ![v, w] = 0) →
          ∀ w, mextDeriv α.val x ![v, w] = 0 := by
  have hcontact : ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x) ↔ (∃ v : TangentSpace I x, α.val x ![v] ≠ 0) ∧
        ∀ v : TangentSpace I x, α.val x ![v] = 0 →
          (∀ w : TangentSpace I x, α.val x ![w] = 0 → ω.val x ![v, w] = 0) → v = 0 := fun x ↦ by
    rw [Module.Dual.isContact_iff_of_isRefl (isAlt_bilinFormAt _ x).isRefl]
    simp only [degreeOneEquiv_coe_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply, ne_eq,
      LinearMap.ext_iff, LinearMap.zero_apply, not_forall]
  refine ⟨fun h ↦ ⟨h.isClosed, fun x ↦ (hcontact x).1 (h.isContact x),
    fun x v hv w ↦ h.mextDeriv_eq_zero hv w⟩, fun ⟨hω, hc, hker⟩ ↦
    ⟨hω, fun x ↦ (hcontact x).2 (hc x), fun x v hv ↦
      mem_ker_bilinFormAt_mextDerivₗ_iff.2 (hker x v (mem_ker_bilinFormAt_iff.1 hv))⟩⟩

/-- The one-form of a stable Hamiltonian structure vanishes nowhere. -/
theorem IsStableHamiltonian.apply_ne_zero (h : α.IsStableHamiltonian ω) (x : M) : α.val x ≠ 0 :=
  fun h0 ↦ (h.isContact x).ne_zero <| LinearMap.ext fun v ↦ by
    simp [degreeOneEquiv_coe_apply, h0]

variable [FiniteDimensional ℝ E]

/-- A manifold carrying a stable Hamiltonian structure has odd dimension. -/
theorem IsStableHamiltonian.odd_finrank (h : α.IsStableHamiltonian ω) (x : M) :
    Odd (finrank ℝ E) :=
  (h.isContact x).odd_finrank (isAlt_bilinFormAt _ x)

variable {x : M}

/-- If $`\alpha_x` is contact for $`\omega_x`, then {lean}`α` takes the value $`1` on the
characteristic vector field at {lean}`x`. -/
@[simp]
theorem apply_characteristicVectorField
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.val x ![α.characteristicVectorField ω x] = 1 := by
  rw [← degreeOneEquiv_coe_apply]
  exact hc.apply_reebVector

/-- If $`\alpha_x` is contact for $`\omega_x`, then the characteristic vector field at {lean}`x`
lies in the kernel of $`\omega_x`. -/
@[simp]
theorem apply_characteristicVectorField_left
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) (w : TangentSpace I x) :
    ω.val x ![α.characteristicVectorField ω x, w] = 0 :=
  mem_ker_bilinFormAt_iff.1 (hc.reebVector_mem_ker (isAlt_bilinFormAt _ x)) w

/-- If $`\alpha_x` is contact for $`\omega_x`, then $`\omega_x` vanishes when its second argument is
the characteristic vector field at {lean}`x`. -/
@[simp]
theorem apply_characteristicVectorField_right
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) (w : TangentSpace I x) :
    ω.val x ![w, α.characteristicVectorField ω x] = 0 := by
  have := hc.apply_reebVector_right (isAlt_bilinFormAt _ x) w
  rwa [bilinFormAt_apply, SmoothBundleForm.eval₂_apply] at this

/-- The equation $`\iota_R \omega = 0` as an identity of one-forms, when $`\alpha_x` is contact for
$`\omega_x` at every point. -/
theorem interior_characteristicVectorField
    (hc : ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    RoughForm.interior (α.characteristicVectorField ω) ω.val = 0 :=
  RoughForm.interior_eq_zero_iff.2 fun x ↦ apply_characteristicVectorField_left (hc x)

/-- *Characterization of the characteristic vector field*: if $`\alpha_x` is contact for
$`\omega_x`, then $`R(x)` is the unique tangent vector {lean}`v` with $`\alpha(v) = 1` and
$`\iota_v \omega = 0`. -/
theorem eq_characteristicVectorField_iff
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) {v : TangentSpace I x} :
    v = α.characteristicVectorField ω x ↔
      α.val x ![v] = 1 ∧ ∀ w : TangentSpace I x, ω.val x ![v, w] = 0 := by
  rw [characteristicVectorField_def, hc.eq_reebVector_iff_of_isAlt (isAlt_bilinFormAt _ x),
    degreeOneEquiv_coe_apply, LinearMap.ext_iff]
  simp only [bilinFormAt_apply, SmoothBundleForm.eval₂_apply, LinearMap.zero_apply]

/-- If $`\alpha_x` is contact for $`\omega_x`, then the kernel of $`\omega_x` is the line spanned by
the characteristic vector field at {lean}`x`. -/
theorem ker_bilinFormAt_eq_span_characteristicVectorField
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    LinearMap.ker (ω.bilinFormAt x) = ℝ ∙ α.characteristicVectorField ω x :=
  hc.ker_eq_span_reebVector (isAlt_bilinFormAt _ x)

/-- If $`\alpha_x` is contact for $`\omega_x`, then the characteristic vector field does not vanish
at {lean}`x`. -/
theorem characteristicVectorField_ne_zero
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.characteristicVectorField ω x ≠ 0 :=
  hc.reebVector_ne_zero

/-- If $`\alpha_x` is contact for $`\omega_x`, then the characteristic vector field at {lean}`x` is
transverse to the hyperplane $`\ker \alpha_x`. -/
theorem characteristicVectorField_notMem_kerDistribution
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.characteristicVectorField ω x ∉ α.kerDistribution x := by
  rw [kerDistribution_def]
  exact hc.reebVector_notMem_ker

/-- If $`\alpha_x` is contact for $`\omega_x`, then the tangent space splits as the hyperplane
$`\ker \alpha` plus the characteristic line, $`T_x M = \ker \alpha_x \oplus \mathbb{R} R(x)`. -/
theorem isCompl_kerDistribution_span_characteristicVectorField
    (hc : Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    IsCompl (α.kerDistribution x) (ℝ ∙ α.characteristicVectorField ω x) := by
  rw [kerDistribution_def]
  exact hc.isCompl_ker_span_reebVector

/-- The characteristic vector field of a stable Hamiltonian structure lies in the kernel of
$`d\alpha`. -/
@[simp]
theorem IsStableHamiltonian.mextDeriv_characteristicVectorField_left
    (h : α.IsStableHamiltonian ω) (x : M) (w : TangentSpace I x) :
    mextDeriv α.val x ![α.characteristicVectorField ω x, w] = 0 :=
  h.mextDeriv_eq_zero (apply_characteristicVectorField_left (h.isContact x)) w

/-- The characteristic vector field of a stable Hamiltonian structure lies in the kernel of
$`d\alpha`: $`d\alpha` vanishes when its second argument is the characteristic vector field. -/
@[simp]
theorem IsStableHamiltonian.mextDeriv_characteristicVectorField_right
    (h : α.IsStableHamiltonian ω) (x : M) (w : TangentSpace I x) :
    mextDeriv α.val x ![w, α.characteristicVectorField ω x] = 0 := by
  have := h.mextDeriv_characteristicVectorField_left x w
  rw [mextDeriv_eq_bilinFormAt] at this ⊢
  rw [← (isAlt_bilinFormAt _ x).neg_eq, this, neg_zero]

/-- The equation $`\iota_R d\alpha = 0` as an identity of one-forms. -/
theorem IsStableHamiltonian.interior_mextDeriv_characteristicVectorField
    (h : α.IsStableHamiltonian ω) :
    (mextDeriv α.val).interior (α.characteristicVectorField ω) = 0 :=
  RoughForm.interior_eq_zero_iff.2 h.mextDeriv_characteristicVectorField_left

/-- *Stable Hamiltonian structures via the characteristic vector field.* $`(\alpha, \omega)` is a
stable Hamiltonian structure exactly when {lean}`ω` is closed, $`\alpha_x` is contact for
$`\omega_x` at every point, and the characteristic vector field satisfies $`\iota_R d\alpha = 0`. -/
theorem isStableHamiltonian_iff_mextDeriv_characteristicVectorField :
    α.IsStableHamiltonian ω ↔
      ω.IsClosed ∧
        (∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
          (ω.bilinFormAt x)) ∧
        ∀ x (w : TangentSpace I x), mextDeriv α.val x ![α.characteristicVectorField ω x, w] = 0
            := by
  refine ⟨fun h ↦ ⟨h.isClosed, h.isContact, h.mextDeriv_characteristicVectorField_left⟩,
    fun ⟨hω, hc, hR⟩ ↦ ⟨hω, hc, fun x v hv ↦ ?_⟩⟩
  rw [ker_bilinFormAt_eq_span_characteristicVectorField (hc x)] at hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  exact Submodule.smul_mem _ t (mem_ker_bilinFormAt_mextDerivₗ_iff.2 (hR x))

omit [FiniteDimensional ℝ E] in
/-- *The contact case.* For a contact form {lean}`α`, the pair $`(\alpha, d\alpha)` is a stable
Hamiltonian structure. Its characteristic vector field is the Reeb vector field
({name (scope := "TauCeti.Geometry.Contact.Reeb")}`TauCeti.SmoothForm.characteristicVectorField_mextDerivₗ`).
-/
theorem IsContactForm.isStableHamiltonian (hα : α.IsContactForm) :
    α.IsStableHamiltonian (mextDerivₗ I 1 α) :=
  ⟨isClosed_mextDerivₗ α, isContactForm_def.1 hα, fun _ ↦ le_rfl⟩

omit [FiniteDimensional ℝ E] in
/-- *The Levi-flat case.* If {lean}`α` and {lean}`ω` are closed and, at every point, $`\alpha_x` is
nonzero and $`\omega_x` is nondegenerate on $`\ker \alpha_x`, then $`(\alpha, \omega)` is a stable
Hamiltonian structure. -/
theorem isStableHamiltonian_of_isClosed (hα : α.IsClosed) (hω : ω.IsClosed)
    (h : ∀ x, Module.Dual.IsContact (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ)
      (ω.bilinFormAt x)) :
    α.IsStableHamiltonian ω :=
  ⟨hω, h, fun x v _ ↦ mem_ker_bilinFormAt_mextDerivₗ_iff.2 fun w ↦ by
    simp [(isClosed_def α).1 hα]⟩

omit [FiniteDimensional ℝ E] in
/-- *Constant stable Hamiltonian structures.* On a normed space, a constant one-form {lean}`a` and a
constant two-form {lean}`b` form a stable Hamiltonian structure as soon as {lean}`a` does not vanish
and {lean}`b` is nondegenerate on $`\ker a`. -/
theorem isStableHamiltonian_const {a : E [⋀^Fin 1]→L[ℝ] ℝ} {b : E [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∃ v, a ![v] ≠ 0)
    (hb : ∀ v, a ![v] = 0 → (∀ w, a ![w] = 0 → b ![v, w] = 0) → v = 0) :
    (const a).IsStableHamiltonian (const b) := by
  have hvec : ∀ (x : E) {k : ℕ} (u : Fin k → TangentSpace 𝓘(ℝ, E) x),
      (fun i ↦ NormedSpace.fromTangentSpace x (u i)) = u := fun x _ u ↦
    funext fun i ↦ NormedSpace.fromTangentSpace_apply x (u i)
  refine isStableHamiltonian_iff.2 ⟨isClosed_const b, fun x ↦ ?_, fun x v _ w ↦ ?_⟩
  · simp only [const_apply, hvec]
    exact ⟨ha, hb⟩
  · simp [(isClosed_def _).1 (isClosed_const a)]

end SmoothForm

end TauCeti
