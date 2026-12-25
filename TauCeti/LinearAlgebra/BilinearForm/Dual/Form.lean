/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a bilinear form

A nondegenerate bilinear form $`Q` on a finite-dimensional vector space $`V` identifies $`V` with
its dual by $`Q^\flat : x \mapsto Q(x, \cdot)` (Mathlib's {name}`LinearMap.BilinForm.toDual`).
Transporting $`Q` along $`Q^\flat` gives the *dual form*
$`Q^\vee(\xi, \eta) = Q((Q^\flat)^{-1} \xi, (Q^\flat)^{-1} \eta)` on {name}`Module.Dual` $`K` $`V`
({forward}`LinearMap.BilinForm.dualForm`). It is nondegenerate, alternating when $`Q` is, and
$`(c Q)^\vee = c^{-1} Q^\vee`.

For a lattice the dual form need not be integral. Let $`Q` be a bilinear form on an $`R`-module
$`\Lambda` whose map $`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)` is injective, and let
$`a \in R` kill the cokernel of $`Q^\flat`, so that $`a \eta = Q^\flat y_{\eta}` for a unique
$`y_{\eta}`. Then $`(\xi, \eta) \mapsto \xi(y_{\eta})` is an integral form on
$`\operatorname{Hom}(\Lambda, R)` ({forward}`LinearMap.BilinForm.scaledDualForm`). For a base change
$`j : \Lambda \to V` to a field $`K`, it is $`a Q^\vee` on the image of
$`\operatorname{Hom}(\Lambda, R)` in {name}`Module.Dual` $`K` $`V`
({forward}`LinearMap.BilinForm.algebraMap_scaledDualForm`). For $`R = \mathbb{Z}` one may take for
$`a` the exponent $`e` of the finite group
$`\operatorname{Hom}(\Lambda, \mathbb{Z})/Q^\flat(\Lambda)`, so $`e Q^\vee` is integral on
$`\operatorname{Hom}(\Lambda, \mathbb{Z})`. When $`Q` is principal (a perfect pairing) one may take
$`a = 1`: $`Q^\vee` itself is integral, and it is perfect
({forward}`LinearMap.BilinForm.isPerfPair_scaledDualForm_one`).

For $`E = 2 E_0` with $`E_0` the standard principal alternating form on $`\mathbb{Z}^2`, the dual
form takes the value $`1/2`, so it is not integral; here $`e = 2`, and $`2 E^\vee = E_0^\vee` is
principal
({name (scope := "TauCeti.Examples.LinearAlgebra.BilinearForm.DualForm")}`TauCeti.DualFormExamples.dualForm_E_eq_half`,
{name (scope := "TauCeti.Examples.LinearAlgebra.BilinearForm.DualForm")}`TauCeti.DualFormExamples.scaledDualForm_E_eq`).

## Main definitions

* {forward}`LinearMap.BilinForm.dualForm`: the dual form $`Q^\vee` of a nondegenerate form on a
  vector space.
* {forward}`LinearMap.BilinForm.scaledDualForm`: the integral form $`a Q^\vee` on
  $`\operatorname{Hom}(\Lambda, R)`, for $`a` killing the cokernel of $`Q^\flat`.

## Main results

* {forward}`LinearMap.BilinForm.dualForm_toDual_toDual`: $`Q^\vee(Q^\flat x, Q^\flat y) = Q(x, y)`.
* {forward}`LinearMap.BilinForm.comp_scaledDualPreimage`: $`Q` pulls back along
  $`\eta \mapsto y_{\eta}` to $`a` times the integral form $`a Q^\vee`.
* {forward}`LinearMap.BilinForm.algebraMap_scaledDualForm`: $`a Q^\vee` restricts to the integral
  form.
* {forward}`LinearMap.BilinForm.isPerfPair_scaledDualForm_one`: the dual form of a principal form is
  integral and principal.

## References

* Stanford VIGRE notes, _Complex theory of abelian varieties_ (2004), Definitions 1.13–1.14 and
  Lemma 1.16, pp. 5–6, {url}`https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf`: the
  dual form $`Q^\vee` and the integral rescaling $`e Q^\vee`.
-/

public section

namespace LinearMap.BilinForm

open Module

/-! ### The dual form over a field -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The *dual form* $`Q^\vee(\xi, \eta) = Q((Q^\flat)^{-1} \xi, (Q^\flat)^{-1} \eta)` of a
nondegenerate bilinear form {lean}`Q` on a finite-dimensional vector space {lean}`V`: the transport
of {lean}`Q` to {lean}`Module.Dual K V` along $`Q^\flat : x \mapsto Q(x, \cdot)`. -/
noncomputable def dualForm (Q : LinearMap.BilinForm K V) (hQ : Q.Nondegenerate) :
    LinearMap.BilinForm K (Dual K V) :=
  congr (Q.toDual hQ) Q

variable {Q : LinearMap.BilinForm K V} (hQ : Q.Nondegenerate)

/-- The dual form evaluated through $`(Q^\flat)^{-1}`. -/
theorem dualForm_apply (ξ η : Dual K V) :
    Q.dualForm hQ ξ η = Q ((Q.toDual hQ).symm ξ) ((Q.toDual hQ).symm η) :=
  (rfl)

/-- $`Q^\vee(Q^\flat x, Q^\flat y) = Q(x, y)`: the dual form is the transport of {lean}`Q` along
$`Q^\flat`. -/
@[simp]
theorem dualForm_toDual_toDual (x y : V) :
    Q.dualForm hQ (Q.toDual hQ x) (Q.toDual hQ y) = Q x y := by
  simp [dualForm_apply]

/-- $`Q^\vee(\xi, \eta) = \xi((Q^\flat)^{-1} \eta)`. -/
theorem dualForm_apply_eq (ξ η : Dual K V) :
    Q.dualForm hQ ξ η = ξ ((Q.toDual hQ).symm η) := by
  rw [dualForm_apply]
  exact apply_toDual_symm_apply ξ _

/-- $`Q^\vee(\xi, Q^\flat y) = \xi(y)`. -/
theorem dualForm_apply_toDual_right (ξ : Dual K V) (y : V) :
    Q.dualForm hQ ξ (Q.toDual hQ y) = ξ y := by
  rw [dualForm_apply_eq, LinearEquiv.symm_apply_apply]

/-- The dual form of a nondegenerate form is nondegenerate. -/
theorem nondegenerate_dualForm : (Q.dualForm hQ).Nondegenerate :=
  hQ.congr (Q.toDual hQ)

/-- The dual form of an alternating form is alternating. -/
theorem IsAlt.dualForm (hQa : Q.IsAlt) : (Q.dualForm hQ).IsAlt :=
  fun ξ ↦ by rw [dualForm_apply]; exact hQa _

/-- The dual form of a symmetric form is symmetric. -/
theorem IsSymm.dualForm (hQs : Q.IsSymm) : (Q.dualForm hQ).IsSymm :=
  ⟨fun ξ η ↦ by rw [dualForm_apply, dualForm_apply, hQs.eq]⟩

/-- $`(c Q)^\vee = c^{-1} Q^\vee`. -/
theorem dualForm_smul {c : K} (hc : c ≠ 0) (hcQ : (c • Q).Nondegenerate) :
    (c • Q).dualForm hcQ = c⁻¹ • Q.dualForm hQ := by
  have h (y : V) : (c • Q).toDual hcQ (c⁻¹ • y) = Q.toDual hQ y := by
    ext z
    simp [toDual_def, hc]
  refine LinearMap.ext₂ fun ξ η ↦ ?_
  obtain ⟨y, rfl⟩ := (Q.toDual hQ).surjective η
  rw [LinearMap.smul_apply, LinearMap.smul_apply, dualForm_apply_toDual_right, ← h,
    dualForm_apply_toDual_right, map_smul]

end Field

/-! ### The integral dual form of a lattice -/

section Lattice

variable {R Λ : Type*} [CommRing R] [AddCommGroup Λ] [Module R Λ]

variable (Q : LinearMap.BilinForm R Λ) (hQ : Function.Injective Q) (a : R)
  (ha : ∀ η : Dual R Λ, a • η ∈ LinearMap.range Q)

/-- For {lean}`a` killing the cokernel of the injective map
$`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)`, the map $`\eta \mapsto y_{\eta}` with
$`Q^\flat y_{\eta} = a \eta`. -/
noncomputable def scaledDualPreimage : Dual R Λ →ₗ[R] Λ :=
  (LinearEquiv.ofInjective Q hQ).symm.toLinearMap ∘ₗ
    (a • LinearMap.id : Dual R Λ →ₗ[R] Dual R Λ).codRestrict (LinearMap.range Q) ha

/-- $`Q^\flat y_{\eta} = a \eta`. -/
@[simp]
theorem apply_scaledDualPreimage (η : Dual R Λ) : Q (Q.scaledDualPreimage hQ a ha η) = a • η := by
  simp [scaledDualPreimage]

/-- The *integral form $`a Q^\vee`* on $`\operatorname{Hom}(\Lambda, R)`: for {lean}`a` killing the
cokernel of the injective map $`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)`, it sends
$`(\xi, \eta)` to $`\xi(y_{\eta})`, where $`Q^\flat y_{\eta} = a \eta`. For $`R = \mathbb{Z}` and
{lean}`a` the exponent of the cokernel this is the integral polarizing form $`e Q^\vee` of the
Stanford VIGRE notes, Lemma 1.16 (see the module docstring); for {lean}`Q` principal and $`a = 1` it
is the dual form itself. -/
noncomputable def scaledDualForm : LinearMap.BilinForm R (Dual R Λ) :=
  (LinearMap.applyₗ (R := R) (M := Λ) (M₂ := R)).flip.compl₂ (Q.scaledDualPreimage hQ a ha)

/-- $`a Q^\vee(\xi, \eta) = \xi(y_{\eta})`. -/
theorem scaledDualForm_apply (ξ η : Dual R Λ) :
    Q.scaledDualForm hQ a ha ξ η = ξ (Q.scaledDualPreimage hQ a ha η) :=
  (rfl)

/-- $`y_{\eta}` is characterized by $`Q^\flat y_{\eta} = a \eta`. -/
theorem scaledDualPreimage_eq_iff (η : Dual R Λ) (y : Λ) :
    Q.scaledDualPreimage hQ a ha η = y ↔ Q y = a • η :=
  ⟨fun h ↦ h ▸ Q.apply_scaledDualPreimage hQ a ha η,
    fun h ↦ hQ (by rw [apply_scaledDualPreimage, h])⟩

/-- On $`\operatorname{Hom}(\Lambda, R)`, the integral form $`a Q^\vee` is
$`(\xi, Q^\flat y) \mapsto a \xi(y)`. -/
@[simp]
theorem scaledDualForm_apply_right (ξ : Dual R Λ) (y : Λ) :
    Q.scaledDualForm hQ a ha ξ (Q y) = a * ξ y := by
  have hpre : Q.scaledDualPreimage hQ a ha (Q y) = a • y :=
    (Q.scaledDualPreimage_eq_iff hQ a ha _ _).mpr (by rw [map_smul])
  rw [scaledDualForm_apply, hpre, map_smul, smul_eq_mul]

/-- {lean}`Q` pulled back along $`\eta \mapsto y_{\eta}` is {lean}`a` times the integral form
$`a Q^\vee`: $`Q(y_{\xi}, y_{\eta}) = a \xi(y_{\eta})`. -/
theorem comp_scaledDualPreimage :
    Q.comp (Q.scaledDualPreimage hQ a ha) (Q.scaledDualPreimage hQ a ha) =
      a • Q.scaledDualForm hQ a ha := by
  ext ξ η
  simp [scaledDualForm_apply]

/-- When $`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)` is a perfect pairing, $`1` kills
its cokernel. -/
theorem one_smul_mem_range_of_isPerfPair [Q.IsPerfPair] (η : Dual R Λ) :
    (1 : R) • η ∈ LinearMap.range Q :=
  LinearMap.mem_range.mpr ⟨Q.toPerfPair.symm ((1 : R) • η), by simp⟩

include ha in
/-- If {lean}`a` kills the cokernel of $`Q^\flat`, it kills the cokernel of $`(-Q)^\flat`. -/
theorem smul_mem_range_neg (η : Dual R Λ) : a • η ∈ LinearMap.range (-Q) := by
  simpa [LinearMap.range_neg] using ha η

/-- When $`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)` is a perfect pairing, $`1` kills
the cokernel of $`(-Q)^\flat`. -/
theorem one_smul_mem_range_neg_of_isPerfPair [Q.IsPerfPair] (η : Dual R Λ) :
    (1 : R) • η ∈ LinearMap.range (-Q) :=
  Q.smul_mem_range_neg 1 Q.one_smul_mem_range_of_isPerfPair η

/-- *The dual of a principal form is principal.* If
$`Q^\flat : \Lambda \to \operatorname{Hom}(\Lambda, R)` is bijective, the integral dual form
$`Q^\vee` (the case $`a = 1`) is the transport of {lean}`Q` along $`Q^\flat`, hence a perfect
pairing on $`\operatorname{Hom}(\Lambda, R)`. -/
theorem isPerfPair_scaledDualForm_one [Q.IsPerfPair] :
    (Q.scaledDualForm (IsPerfPair.bijective_left Q).injective 1
      Q.one_smul_mem_range_of_isPerfPair).IsPerfPair := by
  refine IsPerfPair.congr (p := Q) Q.toPerfPair.symm Q.toPerfPair.symm _
    (LinearMap.ext₂ fun x y ↦ ?_)
  simp only [compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
      toLinearMap_toPerfPair]
  rw [scaledDualForm_apply_right, one_mul]

/-! ### Comparison with the dual form over a field -/

variable {K V : Type*} [Field K] [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [FiniteDimensional K V] {j : Λ →ₗ[R] V} (hj : IsBaseChange K j)
  (hQK : (hj.bilinForm Q).Nondegenerate)

/-- $`Q^\flat` of the base change, on the image of {lean}`Λ`, is the base change of $`Q^\flat`. -/
@[simp]
theorem toDual_isBaseChange_bilinForm_apply (y : Λ) :
    (hj.bilinForm Q).toDual hQK (j y) = hj.toDual (Q y) := by
  refine hj.algHom_ext _ _ fun z ↦ ?_
  rw [toDual_def, IsBaseChange.bilinForm_apply, IsBaseChange.toDual_comp_apply]

/-- *$`a Q^\vee` is integral.* On the image of $`\operatorname{Hom}(\Lambda, R)` in
{lean}`Module.Dual K V`, the dual form of the base change of {lean}`Q`, multiplied by {lean}`a`, is
the integral form {name}`scaledDualForm`. -/
theorem algebraMap_scaledDualForm (ξ η : Dual R Λ) :
    algebraMap R K (Q.scaledDualForm hQ a ha ξ η) =
      algebraMap R K a * (hj.bilinForm Q).dualForm hQK (hj.toDual ξ) (hj.toDual η) := by
  set y := Q.scaledDualPreimage hQ a ha η
  have hy : (hj.bilinForm Q).toDual hQK (j y) = algebraMap R K a • hj.toDual η := by
    rw [toDual_isBaseChange_bilinForm_apply, apply_scaledDualPreimage, map_smul, algebraMap_smul]
  rw [scaledDualForm_apply, ← hj.toDual_comp_apply]
  by_cases ha0 : algebraMap R K a = 0
  · rw [ha0, zero_smul, ← map_zero ((hj.bilinForm Q).toDual hQK)] at hy
    rw [(hj.bilinForm Q).toDual hQK |>.injective hy, map_zero, ha0, zero_mul]
  · have : hj.toDual η = (hj.bilinForm Q).toDual hQK ((algebraMap R K a)⁻¹ • j y) := by
      rw [map_smul, hy, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [this, dualForm_apply_toDual_right, map_smul, smul_eq_mul, mul_inv_cancel_left₀ ha0]

end Lattice

end LinearMap.BilinForm
