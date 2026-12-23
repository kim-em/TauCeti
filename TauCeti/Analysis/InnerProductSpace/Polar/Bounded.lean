/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Modulus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar decomposition of a bounded operator

Every bounded operator $`T`, a continuous $`\Bbbk`-linear map from $`E` to $`F`, between Hilbert
spaces over {forward_lean}`RCLike 𝕜` factors as $`T = U |T|`, where $`|T|`, the
{name}`ContinuousLinearMap.modulus` of $`T`, is its modulus and $`U` is a partial isometry. The
canonical polar factor {forward}`ContinuousLinearMap.polarFactor` of $`T` is the continuous
extension of the isometric rule $`|T| x \mapsto T x` from the range of $`|T|` to its closure,
extended by zero on the orthogonal complement. It is the canonical factor
{name}`ContinuousLinearMap.factorThru` (applied to $`T` and its {name}`ContinuousLinearMap.modulus`)
of $`T` through its modulus. No finite dimension is assumed; for linear maps between
finite-dimensional spaces the corresponding factor is
{name (scope := "TauCeti.Analysis.InnerProductSpace.Polar.Finite")}`LinearMap.polarFactor`.

The initial space of $`U` is the closure of the range of $`|T|`, which is $`(\ker T)^\perp`, and its
final space is the closure of the range of $`T`; its initial and final projections $`U^\dagger U`
and $`U U^\dagger` are the orthogonal projections onto these spaces. The polar factor is the unique
bounded operator $`V` with $`V |T| = T` that vanishes on $`\ker T`.

The adjoint of the polar factor inverts it on the modulus, $`U^\dagger T = |T|`, and conjugates the
two moduli into each other, $`|T^\dagger| = T U^\dagger = U |T| U^\dagger`. Consequently the polar
factor of $`T^\dagger` is $`U^\dagger`, and $`T = |T^\dagger| U` is the left polar decomposition.
When $`T` is injective the polar factor is an isometry, and when $`|T|` is invertible it is
$`T |T|^{-1}`, so that it then depends continuously on $`T`.

## Main declarations

* {forward}`ContinuousLinearMap.polarFactor`: the canonical polar partial isometry of a bounded
  operator.
* {forward}`ContinuousLinearMap.polarFactor_comp_modulus`: the polar decomposition $`U |T| = T`.
* {forward}`ContinuousLinearMap.isPartialIsometry_polarFactor`: $`U` is a partial isometry.
* {forward}`ContinuousLinearMap.polarIsometry`: for injective $`T`, $`U` bundled as a linear
  isometry.
* {forward}`ContinuousLinearMap.ker_polarFactor`, {forward}`ContinuousLinearMap.range_polarFactor`:
  $`\ker U = \ker T` and the range of $`U` is the closure of the range of $`T`.
* {forward}`ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor`,
  {forward}`ContinuousLinearMap.polarFactor_comp_adjoint_polarFactor`: the initial and final
  projections.
* {forward}`ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor_of_injective`,
  {forward}`ContinuousLinearMap.polarFactor_comp_adjoint_polarFactor_of_denseRange`: $`U` is an
  isometry when $`T` is injective, and a coisometry when $`T` has dense range.
* {forward}`ContinuousLinearMap.eq_polarFactor_iff`: uniqueness of the polar factor.
* {forward}`ContinuousLinearMap.polarFactor_unitary_conj`,
  {forward}`ContinuousLinearMap.commute_polarFactor_of_mem_unitary`: unitary conjugation and
  commutation for the polar factor of an endomorphism.
* {forward}`ContinuousLinearMap.polarFactor_comp_eq_comp_polarFactor_of_mem_unitary`: unitaries
  carrying $`T` to $`T'` carry the polar factor of $`T` to that of $`T'`.
* {forward}`ContinuousLinearMap.polarFactor_smul`: the polar factor of $`c T` is $`(c / \|c\|) U`.
* {forward}`ContinuousLinearMap.modulus_adjoint`: $`|T^\dagger| = T U^\dagger`.
* {forward}`ContinuousLinearMap.polarFactor_adjoint`: the polar factor of $`T^\dagger` is
  $`U^\dagger`.
* {forward}`ContinuousLinearMap.modulus_adjoint_comp_polarFactor`: the left polar decomposition
  $`|T^\dagger| U = T`.
* {forward}`ContinuousLinearMap.polarFactor_eq_comp_inverse`: $`U = T |T|^{-1}` when $`|T|` is
  invertible.
* {forward}`ContinuousLinearMap.IsInvertible.isInvertible_smul_add_smul_polarFactor`: for invertible
  $`T` and $`c > 0`, the operators $`(1 - \tau) T + \tau c U`, $`0 \le \tau \le 1`, are invertible.
* {forward}`ContinuousLinearMap.norm_sub_polarFactor_le`: $`\|T - U\| \le \||T| - 1\|` for an
  endomorphism $`T`.
* {forward}`ContinuousLinearMap.continuousOn_polarFactor`: on real Hilbert spaces, $`U` depends
  continuously on $`T` where $`|T|` is invertible.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §VIII.3.
* M. Reed, B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  ed., Academic Press (1980), Theorem VI.10.
-/

public section

noncomputable section

open scoped InnerProduct

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The *polar factor* of a bounded operator {lean}`T`: the canonical polar partial isometry, which
sends $`|T| x` to $`T x` and vanishes on $`\ker T`. It is the canonical factor of {lean}`T` through
its modulus. -/
def polarFactor (T : E →L[𝕜] F) : E →L[𝕜] F :=
  T.factorThru T.modulus

variable (T : E →L[𝕜] F)

/-- The polar factor is the canonical factor of {lean}`T` through its modulus. -/
theorem polarFactor_eq_factorThru : T.polarFactor = T.factorThru T.modulus :=
  (rfl)

/-- The polar factor carries the modulus of a vector to its image under {lean}`T`:
$`U(|T| x) = T x`. -/
@[simp]
theorem polarFactor_modulus_apply (x : E) : T.polarFactor (T.modulus x) = T x :=
  factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul, norm_modulus_apply]⟩ x

/-- *Polar decomposition* of a bounded operator: $`U |T| = T`. -/
@[simp]
theorem polarFactor_comp_modulus : T.polarFactor ∘L T.modulus = T :=
  ext T.polarFactor_modulus_apply

/-- The polar factor vanishes on the kernel of {lean}`T`. -/
@[simp]
theorem polarFactor_apply_of_mem_ker {x : E} (hx : x ∈ T.ker) : T.polarFactor x = 0 :=
  factorThru_apply_of_mem_orthogonal (by rwa [orthogonal_range_modulus])

/-- The polar factor has the same kernel as {lean}`T`. -/
@[simp]
theorem ker_polarFactor : T.polarFactor.ker = T.ker :=
  ker_factorThru_of_isStarNormal (fun x ↦ (T.norm_modulus_apply x).symm)
    T.isSelfAdjoint_modulus.isStarNormal

/-- The polar factor preserves norms on its initial space $`(\ker T)^\perp`. -/
theorem norm_polarFactor_apply {x : E} (hx : x ∈ T.kerᗮ) : ‖T.polarFactor x‖ = ‖x‖ :=
  norm_factorThru_apply (fun x ↦ (T.norm_modulus_apply x).symm)
    (T.topologicalClosure_range_modulus ▸ hx)

/-- The polar factor of an injective operator is an isometry. -/
theorem norm_polarFactor_apply_of_injective (hT : Function.Injective T) (x : E) :
    ‖T.polarFactor x‖ = ‖x‖ :=
  T.norm_polarFactor_apply <| by
    rw [LinearMap.ker_eq_bot.2 (by exact hT), Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top

/-- The polar factor of an injective operator, bundled as a linear isometry. This is the
bounded-operator counterpart of
{name (scope := "TauCeti.Analysis.InnerProductSpace.Polar.Isometry")}`LinearMap.polarIsometry`. -/
def polarIsometry (hT : Function.Injective T) : E →ₗᵢ[𝕜] F where
  toLinearMap := T.polarFactor.toLinearMap
  norm_map' := T.norm_polarFactor_apply_of_injective hT

@[simp]
theorem polarIsometry_toLinearMap (hT : Function.Injective T) :
    (T.polarIsometry hT).toLinearMap = T.polarFactor.toLinearMap :=
  (rfl)

@[simp]
theorem coe_polarIsometry (hT : Function.Injective T) :
    ⇑(T.polarIsometry hT) = T.polarFactor :=
  (rfl)

/-- The polar factor is a partial isometry. -/
@[simp]
theorem isPartialIsometry_polarFactor : T.polarFactor.IsPartialIsometry :=
  isPartialIsometry_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The initial projection $`U^\dagger U` of the polar factor is the orthogonal projection onto
$`(\ker T)^\perp`. -/
theorem adjoint_polarFactor_comp_polarFactor :
    T.polarFactor† ∘L T.polarFactor = T.kerᗮ.starProjection :=
  adjoint_factorThru_comp_factorThru_of_isStarNormal (fun x ↦ (T.norm_modulus_apply x).symm)
    T.isSelfAdjoint_modulus.isStarNormal

/-- The range of the polar factor is the closure of the range of {lean}`T`. -/
@[simp]
theorem range_polarFactor : T.polarFactor.range = T.range.topologicalClosure :=
  range_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The final projection $`U U^\dagger` of the polar factor is the orthogonal projection onto the
closure of the range of {lean}`T`. -/
theorem polarFactor_comp_adjoint_polarFactor :
    T.polarFactor ∘L T.polarFactor† = T.range.topologicalClosure.starProjection :=
  factorThru_comp_adjoint_factorThru (fun x ↦ (T.norm_modulus_apply x).symm)

/-- The initial projection $`\operatorname{star}(U) \cdot U` of the polar factor of an endomorphism
is the orthogonal projection onto $`(\ker T)^\perp`. -/
theorem star_polarFactor_mul_polarFactor (T : E →L[𝕜] E) :
    star T.polarFactor * T.polarFactor = T.kerᗮ.starProjection := by
  rw [star_eq_adjoint, mul_def, adjoint_polarFactor_comp_polarFactor]

/-- The final projection $`U \cdot \operatorname{star}(U)` of the polar factor of an endomorphism is
the orthogonal projection onto the closure of the range of {lean}`T`. -/
theorem polarFactor_mul_star_polarFactor (T : E →L[𝕜] E) :
    T.polarFactor * star T.polarFactor = T.range.topologicalClosure.starProjection := by
  rw [star_eq_adjoint, mul_def, polarFactor_comp_adjoint_polarFactor]

variable {T} in
/-- The polar factor of an injective operator is an isometry: $`U^\dagger U = 1`. -/
theorem adjoint_polarFactor_comp_polarFactor_of_injective (hT : Function.Injective T) :
    T.polarFactor† ∘L T.polarFactor = 1 := by
  simp [adjoint_polarFactor_comp_polarFactor, LinearMap.ker_eq_bot.2 hT,
    Submodule.starProjection_top']

variable {T} in
/-- The polar factor of an operator with dense range is a coisometry: $`U U^\dagger = 1`. -/
theorem polarFactor_comp_adjoint_polarFactor_of_denseRange (hT : DenseRange T) :
    T.polarFactor ∘L T.polarFactor† = 1 := by
  have h : (T.range : Submodule 𝕜 F).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp (by rw [LinearMap.coe_range]; exact hT)
  simp [polarFactor_comp_adjoint_polarFactor, h, Submodule.starProjection_top']

variable {T} in
/-- *Uniqueness of the polar factor.* A bounded operator {lean}`V` with $`V |T| = T` that vanishes
on $`\ker T` is the polar factor of {lean}`T`. It is not assumed to be a partial isometry. -/
theorem eq_polarFactor {V : E →L[𝕜] F} (hV : V ∘L T.modulus = T) (hV₀ : ∀ x ∈ T.ker, V x = 0) :
    V = T.polarFactor :=
  eq_factorThru_of_isStarNormal T.isSelfAdjoint_modulus.isStarNormal hV hV₀

/-- A bounded operator is the polar factor of {lean}`T` exactly when it factors {lean}`T` through
its modulus and vanishes on $`\ker T`. -/
theorem eq_polarFactor_iff {V : E →L[𝕜] F} :
    V = T.polarFactor ↔ V ∘L T.modulus = T ∧ ∀ x ∈ T.ker, V x = 0 := by
  refine ⟨?_, fun ⟨hV, hV₀⟩ ↦ eq_polarFactor hV hV₀⟩
  rintro rfl
  exact ⟨T.polarFactor_comp_modulus, fun _ ↦ T.polarFactor_apply_of_mem_ker⟩

/-- The polar factor is natural under linear isometric equivalences of the source and target: the
polar factor of $`e_1 T e_2^{-1}` is $`e_1 U e_2^{-1}`. In particular the polar factor commutes with
conjugation by a linear isometric equivalence. -/
theorem polarFactor_conj {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    [CompleteSpace E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
    (e₁ : F ≃ₗᵢ[𝕜] F') (e₂ : E ≃ₗᵢ[𝕜] E') (T : E →L[𝕜] F) :
    ((e₁ : F →L[𝕜] F') ∘L T ∘L (e₂.symm : E' →L[𝕜] E)).polarFactor =
      (e₁ : F →L[𝕜] F') ∘L T.polarFactor ∘L (e₂.symm : E' →L[𝕜] E) := by
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [modulus_conj]
    ext x
    simp
  · simp only [LinearMap.mem_ker, coe_coe, comp_apply] at hx ⊢
    rw [T.polarFactor_apply_of_mem_ker (LinearMap.mem_ker.2 ((e₁ : F →L[𝕜] F').map_eq_zero_iff
      e₁.injective |>.1 hx)), map_zero]

/-- Precomposing with a linear isometric equivalence precomposes the polar factor: the polar
factor of $`T e` is $`U e`. -/
@[simp]
theorem polarFactor_comp_linearIsometryEquiv {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [CompleteSpace E'] (e : E' ≃ₗᵢ[𝕜] E) :
    (T ∘L (e : E' →L[𝕜] E)).polarFactor = T.polarFactor ∘L (e : E' →L[𝕜] E) := by
  simpa using polarFactor_conj (LinearIsometryEquiv.refl 𝕜 F) e.symm T

/-- Conjugating an endomorphism by a unitary conjugates its polar factor by the same unitary. -/
theorem polarFactor_unitary_conj {u : E →L[𝕜] E} (hu : u ∈ unitary (E →L[𝕜] E))
    (T : E →L[𝕜] E) :
    (u * T * star u).polarFactor = u * T.polarFactor * star u := by
  let e : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have he : (e : E →L[𝕜] E) = u := Unitary.coe_linearIsometryEquiv_apply ⟨u, hu⟩
  have he_symm : (e.symm : E →L[𝕜] E) = star u := by
    rw [← e.adjoint_eq_symm, he, star_eq_adjoint]
  simpa only [he, he_symm, mul_def, comp_assoc] using polarFactor_conj e e T

/-- A unitary endomorphism commuting with {lean}`T` also commutes with its polar factor. -/
theorem commute_polarFactor_of_mem_unitary {u T : E →L[𝕜] E} (hu : u ∈ unitary (E →L[𝕜] E))
    (h : Commute u T) : Commute u T.polarFactor := by
  rw [commute_unitary_iff_star_right_conjugate hu, ← polarFactor_unitary_conj hu T,
    (commute_unitary_iff_star_right_conjugate hu).1 h]

/-- *Polar factors of intertwined operators.* If unitaries {lean}`u` of {lean}`E` and {lean}`v` of
{lean}`F` carry {lean}`T` to {lean}`T'`, $`T' \circ u = v \circ T`, then they carry the polar factor
of {lean}`T` to that of {lean}`T'`. -/
theorem polarFactor_comp_eq_comp_polarFactor_of_mem_unitary {T T' : E →L[𝕜] F}
    {u : E →L[𝕜] E} {v : F →L[𝕜] F} (hu : u ∈ unitary (E →L[𝕜] E))
    (hv : v ∈ unitary (F →L[𝕜] F)) (h : T' ∘L u = v ∘L T) :
    T'.polarFactor ∘L u = v ∘L T.polarFactor := by
  let e₁ : F ≃ₗᵢ[𝕜] F := Unitary.linearIsometryEquiv ⟨v, hv⟩
  let e₂ : E ≃ₗᵢ[𝕜] E := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have he₁ : (e₁ : F →L[𝕜] F) = v := Unitary.coe_linearIsometryEquiv_apply ⟨v, hv⟩
  have he₂ : (e₂ : E →L[𝕜] E) = u := Unitary.coe_linearIsometryEquiv_apply ⟨u, hu⟩
  have hT' : T' = (e₁ : F →L[𝕜] F) ∘L T ∘L (e₂.symm : E →L[𝕜] E) := by
    ext x
    simpa [← he₁, ← he₂] using congr($h (e₂.symm x))
  rw [hT', polarFactor_conj, ← he₁, ← he₂]
  ext x
  simp

/-- The polar factor of the zero operator is zero. -/
@[simp]
theorem polarFactor_zero : (0 : E →L[𝕜] F).polarFactor = 0 :=
  (eq_polarFactor (by simp) fun _ _ ↦ rfl).symm

/-- Scaling an operator by {lean}`c` scales its polar factor by the phase $`c / \|c\|`, which is
$`0` when $`c = 0`. -/
@[simp]
theorem polarFactor_smul (c : 𝕜) (T : E →L[𝕜] F) :
    (c • T).polarFactor = (c / ‖c‖ : 𝕜) • T.polarFactor := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
  · rw [modulus_smul, smul_comp, comp_smul, polarFactor_comp_modulus, smul_smul,
      div_mul_cancel₀ _ (by simpa using hc)]
  · have hx' : x ∈ T.ker := by simpa [hc] using hx
    simp [polarFactor_apply_of_mem_ker _ hx']

/-! ### The adjoint of the polar factor -/

/-- The adjoint of the polar factor carries the image of a vector back to its modulus:
$`U^\dagger(T x) = |T| x`. -/
@[simp]
theorem adjoint_polarFactor_apply_apply (x : E) : (T.polarFactor†) (T x) = T.modulus x :=
  congr($(adjoint_factorThru_comp (fun x ↦ (T.norm_modulus_apply x).symm)) x)

/-- The adjoint of the polar factor carries {lean}`T` back to its modulus: $`U^\dagger T = |T|`. -/
@[simp]
theorem adjoint_polarFactor_comp : T.polarFactor† ∘L T = T.modulus :=
  ext T.adjoint_polarFactor_apply_apply

/-- The adjoint of the polar decomposition: $`|T| U^\dagger = T^\dagger`. -/
@[simp]
theorem modulus_comp_adjoint_polarFactor : T.modulus ∘L T.polarFactor† = T† := by
  conv_rhs => rw [← T.polarFactor_comp_modulus]
  rw [adjoint_comp, adjoint_modulus]

/-- The adjoint of the polar decomposition, applied to a vector: $`|T| (U^\dagger y) = T^\dagger y`.
-/
@[simp]
theorem modulus_apply_adjoint_polarFactor_apply (y : F) :
    T.modulus ((T.polarFactor†) y) = (T†) y :=
  congr($(T.modulus_comp_adjoint_polarFactor) y)

/-- The modulus of the adjoint is {lean}`T` composed with the adjoint of its polar factor:
$`|T^\dagger| = T U^\dagger`, equivalently $`|T^\dagger| = U |T| U^\dagger`. -/
theorem modulus_adjoint : (T†).modulus = T ∘L T.polarFactor† := by
  refine (eq_modulus_iff.2 ⟨?_, ?_⟩).symm
  · have h : T ∘L T.polarFactor† = T.polarFactor ∘L T.modulus ∘L T.polarFactor† := by
      rw [← comp_assoc, polarFactor_comp_modulus]
    rw [h]
    exact T.isPositive_modulus.conj_adjoint T.polarFactor
  · rw [adjoint_adjoint, comp_assoc, ← comp_assoc (T.polarFactor†), adjoint_polarFactor_comp,
      modulus_comp_adjoint_polarFactor]

/-- The polar factor of the adjoint is the adjoint of the polar factor. -/
@[simp]
theorem polarFactor_adjoint : (T†).polarFactor = T.polarFactor† := by
  refine (eq_polarFactor ?_ fun y hy ↦ ?_).symm
  · rw [modulus_adjoint, ← comp_assoc, adjoint_polarFactor_comp, modulus_comp_adjoint_polarFactor]
  · -- `ker U† = (range U)ᗮ = (closure (range T))ᗮ = (range T)ᗮ = ker T†`.
    have hy' : y ∈ (T.polarFactor†).ker := by
      rwa [← orthogonal_range, range_polarFactor, Submodule.orthogonal_closure, orthogonal_range]
    exact hy'

/-- *Left polar decomposition:* $`|T^\dagger| U = T`. -/
@[simp]
theorem modulus_adjoint_comp_polarFactor : (T†).modulus ∘L T.polarFactor = T := by
  have h := congrArg adjoint (T†).polarFactor_comp_modulus
  rwa [polarFactor_adjoint, adjoint_comp, adjoint_adjoint, adjoint_adjoint, adjoint_modulus] at h

/-- The left polar decomposition, applied to a vector: $`|T^\dagger| (U x) = T x`. -/
@[simp]
theorem modulus_adjoint_apply_polarFactor_apply (x : E) :
    (T†).modulus (T.polarFactor x) = T x :=
  congr($(T.modulus_adjoint_comp_polarFactor) x)

/-! ### Comparison with the modulus -/

/-- If the modulus of {lean}`T` is invertible, the polar factor is $`T |T|^{-1}`. -/
theorem polarFactor_eq_comp_inverse (hT : IsUnit T.modulus) :
    T.polarFactor = T ∘L Ring.inverse T.modulus :=
  factorThru_eq_comp_inverse hT

/-- The polar factor of an invertible operator is invertible. -/
@[simp]
theorem isUnit_polarFactor (T : E →L[𝕜] E) (hT : IsUnit T) : IsUnit T.polarFactor := by
  have hP := (isStrictlyPositive_modulus_of_isInvertible (isInvertible_iff_isUnit.mpr hT)).isUnit
  exact hP.mul_right_iff.mp (by simpa only [mul_def, polarFactor_comp_modulus] using hT)

/-- *The straight line from an invertible operator to a multiple of its polar factor.* For an
invertible operator {lean}`T : E →L[ℂ] F` with polar factor $`U` and $`c > 0`, every operator
$`(1 - \tau) T + \tau c U` with $`0 \le \tau \le 1` is invertible: it is
$`U ((1 - \tau) |T| + \tau c)`, where $`U` is unitary and the second factor is strictly positive. -/
theorem IsInvertible.isInvertible_smul_add_smul_polarFactor {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F} (hT : T.IsInvertible) {c : ℝ} (hc : 0 < c) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (((1 - τ : ℝ) : ℂ) • T + ((τ * c : ℝ) : ℂ) • T.polarFactor).IsInvertible := by
  have hU : T.polarFactor.IsInvertible := IsInvertible.of_inverse
    (polarFactor_comp_adjoint_polarFactor_of_denseRange hT.surjective.denseRange)
    (adjoint_polarFactor_comp_polarFactor_of_injective hT.injective)
  -- The positive factor `(1 - τ) |T| + τ c` is strictly positive.
  have hP : IsStrictlyPositive ((1 - τ) • T.modulus + (τ * c) • (1 : E →L[ℂ] E)) := by
    rcases hτ.2.lt_or_eq with hτ1 | rfl
    · exact _root_.IsStrictlyPositive.add_nonneg
        ((isStrictlyPositive_modulus_of_isInvertible hT).smul (sub_pos.mpr hτ1))
        (smul_nonneg (mul_nonneg hτ.1 hc.le) zero_le_one)
    · simpa using isStrictlyPositive_one.smul hc
  have hdecomp : ((1 - τ : ℝ) : ℂ) • T + ((τ * c : ℝ) : ℂ) • T.polarFactor =
      T.polarFactor ∘L ((1 - τ) • T.modulus + (τ * c) • (1 : E →L[ℂ] E)) := by
    ext x
    simp [← Complex.coe_smul]
  rw [hdecomp]
  exact hU.comp (isInvertible_iff_isUnit.mpr hP.isUnit)

/-- The polar factor $`U` of an endomorphism {lean}`T` satisfies $`\|T - U\| \le \||T| - 1\|`. -/
theorem norm_sub_polarFactor_le (T : E →L[𝕜] E) : ‖T - T.polarFactor‖ ≤ ‖T.modulus - 1‖ :=
  norm_sub_factorThru_le fun x ↦ (T.norm_modulus_apply x).ge

section Continuity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The polar factor of an operator between real Hilbert spaces depends continuously on the
operator, in operator norm, wherever the modulus is invertible: there it is $`T |T|^{-1}`. -/
theorem continuousOn_polarFactor :
    ContinuousOn (polarFactor : (E →L[ℝ] F) → E →L[ℝ] F) {T | IsUnit T.modulus} := by
  have hinv : ContinuousOn (fun T : E →L[ℝ] F ↦ Ring.inverse T.modulus) {T | IsUnit T.modulus} :=
    fun T hT ↦ by
      obtain ⟨u, hu⟩ := id hT
      exact ((hu ▸ NormedRing.inverse_continuousAt u).comp
        continuous_modulus.continuousAt).continuousWithinAt
  exact (continuousOn_id.clm_comp hinv).congr fun T hT ↦ polarFactor_eq_comp_inverse T hT

end Continuity

end ContinuousLinearMap
