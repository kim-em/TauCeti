/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero-extension star-algebra homomorphisms from closed subspaces

Let $`U` be a complete subspace of a Hilbert space $`E` over $`\mathbb{k}`. Every bounded operator
$`S`, a continuous $`\mathbb{k}`-linear map from $`U` to $`U`, extends by zero on $`U^\perp` to the
bounded operator obtained by composing {name}`Submodule.orthogonalProjectionOnto` of $`U`, then
$`S`, then {name}`Submodule.subtypeL` of $`U`, a continuous $`\mathbb{k}`-linear map from $`E` to
$`E`.

Because composing {name}`Submodule.subtypeL` of $`U`, then
{name}`Submodule.orthogonalProjectionOnto` of $`U`, gives the identity of $`U`, and the adjoint of
{name}`Submodule.subtypeL` of $`U` is {name}`Submodule.orthogonalProjectionOnto` of $`U`, this
extension is an isometric nonunital star-algebra homomorphism {forward}`Submodule.extendByZero` of
$`U`, from continuous $`\mathbb{k}`-linear maps $`U \to U` to continuous $`\mathbb{k}`-linear
maps $`E \to E`, sending the identity operator on $`U` to the orthogonal projection
{name}`Submodule.starProjection` of $`U`. Conversely, any bounded operator $`T`, a continuous
$`\mathbb{k}`-linear map from $`E` to $`E`, mapping $`E` into $`U` and vanishing on $`U^\perp`
is recovered from its compression obtained by composing {name}`Submodule.subtypeL` of $`U`, then
$`T`, then {name}`Submodule.orthogonalProjectionOnto` of $`U`, via
{forward}`Submodule.extendByZero` of $`U`.

## Main definitions and results

* {forward}`Submodule.extendByZero`: the isometric nonunital star-algebra homomorphism from
  continuous $`\mathbb{k}`-linear maps $`U \to U` to continuous $`\mathbb{k}`-linear maps $`E \to E`
  extending operators on $`U` by zero on $`U^\perp`.
* {forward}`Submodule.extendByZero_one`: {forward}`Submodule.extendByZero` of $`U` sends $`1` to
  {name}`Submodule.starProjection` of $`U`.
* {forward}`Submodule.norm_extendByZero` and {forward}`Submodule.isometry_extendByZero`:
  {forward}`Submodule.extendByZero` of $`U` preserves operator norms.
* {forward}`Submodule.extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL` and
  {forward}`Submodule.mem_range_extendByZero_iff`: operators with range in $`U` and kernel
  containing $`U^\perp` are recovered by compressing to $`U` and extending by zero.
* {forward}`Submodule.starProjection_mul_extendByZero`,
  {forward}`Submodule.extendByZero_mul_starProjection`,
  {forward}`Submodule.IsOrtho.extendByZero_mul_extendByZero`, and
  {forward}`Submodule.extendByZero_mul_extendByZero_orthogonal`: {name}`Submodule.starProjection` of
  $`U` acts as a two-sided identity on the range ({name}`Set.range`) of
  {forward}`Submodule.extendByZero` of $`U`, and extensions from orthogonal subspaces annihilate
  each other.
* {forward}`Submodule.starProjection_mul_mul_starProjection_eq_extendByZero`,
  {forward}`Submodule.extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection`,
  {forward}`Submodule.extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_starProjection_mul`,
  {forward}`Submodule.mul_extendByZero_of_mapsTo`,
  {forward}`Submodule.extendByZero_mul_of_mapsTo_orthogonal`,
  {forward}`Submodule.commute_extendByZero_iff_of_commute`, and
  {forward}`Submodule.eq_extendByZero_add_extendByZero_orthogonal_of_commute`: zero-extended
  compressions equal the product of {name}`Submodule.starProjection` of $`U`, then $`y`, then
  {name}`Submodule.starProjection` of $`U`, simplify under one-sided invariance of $`U` or
  $`U^\perp`, and split operators commuting with {name}`Submodule.starProjection` of $`U` across
  $`U` and $`U^\perp`.
* {forward}`Submodule.orthogonalProjectionOnto_comp_comp_subtypeL_mono`,
  {forward}`Submodule.extendByZero_le_extendByZero_iff`, and
  {forward}`Submodule.monotone_extendByZero`: compression to $`U` and extension by zero from $`U`
  are monotone for the Loewner order, and extension by zero also reflects it.
* {forward}`Submodule.extendByZero_lie_of_commute` and
  {forward}`Submodule.orthogonalProjectionOnto_comp_lie_comp_subtypeL_of_commute`: for $`y`
  commuting with {name}`Submodule.starProjection` of $`U`, commutators with $`y` commute with
  extension by zero and with compression, $`y` being replaced by its compression to $`U`.
-/

public section

noncomputable section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] (U : Submodule 𝕜 E) [CompleteSpace U]

/-- Extend bounded operators on a complete subspace {lean}`U` of a Hilbert space {lean}`E` by zero
on {lean}`Uᗮ`, bundled as a nonunital star-algebra homomorphism
{lean}`(U →L[𝕜] U) →⋆ₙₐ[𝕜] (E →L[𝕜] E)`. -/
def extendByZero : (U →L[𝕜] U) →⋆ₙₐ[𝕜] (E →L[𝕜] E) where
  toFun S := U.subtypeL ∘L S ∘L U.orthogonalProjectionOnto
  map_smul' c S := by
    ext x
    simp
  map_zero' := by
    ext x
    simp
  map_add' S T := by
    ext x
    simp
  map_mul' S T := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc U.orthogonalProjectionOnto U.subtypeL,
      U.orthogonalProjectionOnto_comp_subtypeL, ContinuousLinearMap.id_comp]
  map_star' S := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      U.adjoint_subtypeL, U.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]

/-- Operator-composition unfolding of {name}`Submodule.extendByZero`. -/
theorem extendByZero_def (S : U →L[𝕜] U) :
    U.extendByZero S = U.subtypeL ∘L S ∘L U.orthogonalProjectionOnto :=
  (rfl)

/-- Pointwise formula for {name}`Submodule.extendByZero`. -/
@[simp]
theorem extendByZero_apply (S : U →L[𝕜] U) (x : E) :
    U.extendByZero S x = S (U.orthogonalProjectionOnto x) :=
  (rfl)

variable {U}

/-- On elements of {lean}`U`, {lean}`U.extendByZero S` agrees with {lean}`S`. -/
theorem extendByZero_apply_coe (S : U →L[𝕜] U) (u : U) :
    U.extendByZero S u = S u := by
  simp

/-- On vectors belonging to {lean}`U`, {lean}`U.extendByZero S` agrees with {lean}`S`. -/
theorem extendByZero_apply_of_mem (S : U →L[𝕜] U) {x : E} (hx : x ∈ U) :
    U.extendByZero S x = S ⟨x, hx⟩ :=
  U.extendByZero_apply_coe S ⟨x, hx⟩

/-- {lean}`U.extendByZero S` vanishes on the orthogonal complement {lean}`Uᗮ`. -/
theorem extendByZero_apply_of_mem_orthogonal (S : U →L[𝕜] U) {x : E} (hx : x ∈ Uᗮ) :
    U.extendByZero S x = 0 := by
  simp [U.orthogonalProjectionOnto_eq_zero_iff.2 hx]

/-- Every image vector of {lean}`U.extendByZero S` lies in {lean}`U`. -/
theorem extendByZero_apply_mem (S : U →L[𝕜] U) (x : E) :
    U.extendByZero S x ∈ U :=
  (S (U.orthogonalProjectionOnto x)).property

/-- Compressing {lean}`U.extendByZero S` back to {lean}`U` recovers {lean}`S`. -/
@[simp]
theorem orthogonalProjectionOnto_comp_extendByZero_comp_subtypeL (S : U →L[𝕜] U) :
    U.orthogonalProjectionOnto ∘L U.extendByZero S ∘L U.subtypeL = S := by
  simp only [extendByZero_def, ContinuousLinearMap.comp_assoc,
    U.orthogonalProjectionOnto_comp_subtypeL, ContinuousLinearMap.comp_id]
  rw [← ContinuousLinearMap.comp_assoc, U.orthogonalProjectionOnto_comp_subtypeL,
    ContinuousLinearMap.id_comp]

/-- Extending the identity operator on {lean}`U` by zero on {lean}`Uᗮ` gives
{lean}`U.starProjection`. -/
@[simp]
theorem extendByZero_one : U.extendByZero 1 = U.starProjection := by
  ext x
  simp

/-- Extending a bounded operator on {lean}`U` by zero on {lean}`Uᗮ` preserves its operator norm. -/
@[simp]
theorem norm_extendByZero (S : U →L[𝕜] U) : ‖U.extendByZero S‖ = ‖S‖ := by
  rw [extendByZero_def, ← ContinuousLinearMap.comp_assoc, U.norm_comp_orthogonalProjectionOnto]
  rw [← U.subtypeₗᵢ_toContinuousLinearMap]
  exact U.subtypeₗᵢ.norm_toContinuousLinearMap_comp

variable (U) in
/-- {name}`Submodule.extendByZero` is an isometry for the operator norms. -/
theorem isometry_extendByZero : Isometry U.extendByZero :=
  AddMonoidHomClass.isometry_of_norm U.extendByZero norm_extendByZero

variable (U) in
/-- {name}`Submodule.extendByZero` is continuous for the operator-norm topologies. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous U.extendByZero :=
  U.isometry_extendByZero.continuous

variable (U) in
/-- {name}`Submodule.extendByZero` is injective. -/
theorem extendByZero_injective : Function.Injective U.extendByZero :=
  U.isometry_extendByZero.injective

/-- Any bounded operator {lean}`T : E →L[𝕜] E` mapping {lean}`E` into {lean}`U` and vanishing on
{lean}`Uᗮ` is the extension by zero of its compression to {lean}`U`. -/
theorem extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL {T : E →L[𝕜] E}
    (hrange : ∀ x, T x ∈ U) (hker : ∀ x ∈ Uᗮ, T x = 0) :
    U.extendByZero (U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL) = T := by
  ext x
  calc U.extendByZero (U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL) x
      = U.starProjection (T (U.starProjection x)) := by simp
    _ = T (U.starProjection x) := U.starProjection_eq_self_iff.2 (hrange _)
    _ = T x := U.apply_starProjection_eq_of_forall_mem_orthogonal hker x

/-- Left multiplication by {lean}`U.starProjection` fixes every operator extended from {lean}`U` by
zero. -/
@[simp]
theorem starProjection_mul_extendByZero (S : U →L[𝕜] U) :
    U.starProjection * U.extendByZero S = U.extendByZero S := by
  rw [← extendByZero_one, ← map_mul, one_mul]

/-- Right multiplication by {lean}`U.starProjection` fixes every operator extended from {lean}`U` by
zero. -/
@[simp]
theorem extendByZero_mul_starProjection (S : U →L[𝕜] U) :
    U.extendByZero S * U.starProjection = U.extendByZero S := by
  rw [← extendByZero_one, ← map_mul, mul_one]

/-- Operators extended by zero from orthogonal complete subspaces have zero product. -/
theorem IsOrtho.extendByZero_mul_extendByZero {V : Submodule 𝕜 E} [CompleteSpace V] (h : U ⟂ V)
    (S : U →L[𝕜] U) (T : V →L[𝕜] V) :
    U.extendByZero S * V.extendByZero T = 0 := by
  ext x
  exact U.extendByZero_apply_of_mem_orthogonal S (h.ge (V.extendByZero_apply_mem T x))

/-- Operators extended by zero from orthogonal complete subspaces commute. -/
theorem IsOrtho.commute_extendByZero {V : Submodule 𝕜 E} [CompleteSpace V] (h : U ⟂ V)
    (S : U →L[𝕜] U) (T : V →L[𝕜] V) :
    Commute (U.extendByZero S) (V.extendByZero T) :=
  (h.extendByZero_mul_extendByZero S T).trans (h.symm.extendByZero_mul_extendByZero T S).symm

/-- Operators extended by zero from {lean}`U` and from {lean}`Uᗮ` have zero product. -/
@[simp]
theorem extendByZero_mul_extendByZero_orthogonal (S : U →L[𝕜] U) (T : Uᗮ →L[𝕜] Uᗮ) :
    U.extendByZero S * Uᗮ.extendByZero T = 0 :=
  U.isOrtho_orthogonal_right.extendByZero_mul_extendByZero S T

/-- Operators extended by zero from {lean}`Uᗮ` and from {lean}`U` have zero product. -/
@[simp]
theorem extendByZero_orthogonal_mul_extendByZero (T : Uᗮ →L[𝕜] Uᗮ) (S : U →L[𝕜] U) :
    Uᗮ.extendByZero T * U.extendByZero S = 0 :=
  U.isOrtho_orthogonal_left.extendByZero_mul_extendByZero T S

/-- Every operator extended by zero from {lean}`U` commutes with every operator extended by zero
from {lean}`Uᗮ`. -/
theorem commute_extendByZero_extendByZero_orthogonal (S : U →L[𝕜] U) (T : Uᗮ →L[𝕜] Uᗮ) :
    Commute (U.extendByZero S) (Uᗮ.extendByZero T) :=
  U.isOrtho_orthogonal_right.commute_extendByZero S T

/-- A bounded operator on {lean}`E` belongs to {lean}`Set.range U.extendByZero` if and only if its
range lies in {lean}`U` and its kernel contains {lean}`Uᗮ`. -/
theorem mem_range_extendByZero_iff {T : E →L[𝕜] E} :
    T ∈ Set.range U.extendByZero ↔ (∀ x, T x ∈ U) ∧ (∀ x ∈ Uᗮ, T x = 0) :=
  ⟨by
      rintro ⟨S, rfl⟩
      exact ⟨U.extendByZero_apply_mem S, fun _ hx => U.extendByZero_apply_of_mem_orthogonal S hx⟩,
    fun ⟨hrange, hker⟩ => ⟨U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL,
      U.extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL hrange hker⟩⟩

/-- {lean}`U.starProjection * y * U.starProjection` is the zero extension of the compression
{lean}`U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL`. -/
theorem starProjection_mul_mul_starProjection_eq_extendByZero (y : E →L[𝕜] E) :
    U.starProjection * y * U.starProjection =
      U.extendByZero (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) := by
  simp only [extendByZero_def, Submodule.starProjection, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]

/-- If {lean}`y` leaves {lean}`U` invariant, extending its compression to {lean}`U` by zero on
{lean}`Uᗮ` gives {lean}`y * U.starProjection`. -/
theorem extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection
    {y : E →L[𝕜] E} (hy : ∀ x ∈ U, y x ∈ U) :
    U.extendByZero (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) = y * U.starProjection := by
  rw [← starProjection_mul_mul_starProjection_eq_extendByZero]
  ext x
  exact U.starProjection_eq_self_iff.2 (hy _ (U.starProjection_apply_mem x))

/-- If {lean}`y` leaves {lean}`Uᗮ` invariant, extending its compression to {lean}`U` by zero on
{lean}`Uᗮ` gives {lean}`U.starProjection * y`. -/
theorem extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_starProjection_mul
    {y : E →L[𝕜] E} (hy : ∀ x ∈ Uᗮ, y x ∈ Uᗮ) :
    U.extendByZero (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) = U.starProjection * y := by
  rw [← starProjection_mul_mul_starProjection_eq_extendByZero]
  exact U.mul_starProjection_eq_self fun x hx =>
    U.starProjection_apply_eq_zero_iff.2 (hy x hx)

/-- If {lean}`y` commutes with {lean}`U.starProjection`, extending its compression to {lean}`U` by
zero on {lean}`Uᗮ` gives {lean}`y * U.starProjection`. -/
theorem extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection_of_commute
    {y : E →L[𝕜] E} (hy : Commute U.starProjection y) :
    U.extendByZero (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) = y * U.starProjection :=
  extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection
    fun _ => apply_mem_of_commute_starProjection hy

/-- Left multiplication of {lean}`U.extendByZero S` by an operator {lean}`y` leaving {lean}`U`
invariant acts inside {lean}`U.extendByZero` by the compression of {lean}`y` to {lean}`U`. -/
theorem mul_extendByZero_of_mapsTo {y : E →L[𝕜] E} (hy : ∀ x ∈ U, y x ∈ U) (S : U →L[𝕜] U) :
    y * U.extendByZero S =
      U.extendByZero ((U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) * S) := by
  rw [map_mul, extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection hy,
    mul_assoc, starProjection_mul_extendByZero]

/-- Right multiplication of {lean}`U.extendByZero S` by an operator {lean}`y` leaving {lean}`Uᗮ`
invariant acts inside {lean}`U.extendByZero` by the compression of {lean}`y` to {lean}`U`. -/
theorem extendByZero_mul_of_mapsTo_orthogonal {y : E →L[𝕜] E} (hy : ∀ x ∈ Uᗮ, y x ∈ Uᗮ)
    (S : U →L[𝕜] U) :
    U.extendByZero S * y =
      U.extendByZero (S * (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL)) := by
  rw [map_mul, extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_starProjection_mul hy,
    ← mul_assoc, extendByZero_mul_starProjection]

/-- Left multiplication of {lean}`U.extendByZero S` by an operator {lean}`y` commuting with
{lean}`U.starProjection` acts inside {lean}`U.extendByZero` by the compression of {lean}`y` to
{lean}`U`. -/
theorem mul_extendByZero_of_commute {y : E →L[𝕜] E} (hy : Commute U.starProjection y)
    (S : U →L[𝕜] U) :
    y * U.extendByZero S =
      U.extendByZero ((U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) * S) :=
  mul_extendByZero_of_mapsTo (fun _ => apply_mem_of_commute_starProjection hy) S

/-- Right multiplication of {lean}`U.extendByZero S` by an operator {lean}`y` commuting with
{lean}`U.starProjection` acts inside {lean}`U.extendByZero` by the compression of {lean}`y` to
{lean}`U`. -/
theorem extendByZero_mul_of_commute {y : E →L[𝕜] E} (hy : Commute U.starProjection y)
    (S : U →L[𝕜] U) :
    U.extendByZero S * y =
      U.extendByZero (S * (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL)) :=
  extendByZero_mul_of_mapsTo_orthogonal
    (fun _ => apply_mem_of_commute_starProjection (commute_starProjection_orthogonal_iff.2 hy)) S

/-- When {lean}`y` commutes with {lean}`U.starProjection`, {lean}`U.extendByZero S` commutes with
{lean}`y` if and only if {lean}`S` commutes with the compression of {lean}`y` to {lean}`U`. -/
theorem commute_extendByZero_iff_of_commute {y : E →L[𝕜] E} (hy : Commute U.starProjection y)
    (S : U →L[𝕜] U) :
    Commute (U.extendByZero S) y ↔ Commute S (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) := by
  simp only [Commute, SemiconjBy, extendByZero_mul_of_commute hy, mul_extendByZero_of_commute hy,
    U.extendByZero_injective.eq_iff]

/-- Every bounded operator commuting with {lean}`U.starProjection` is the sum of the zero extensions
of its compressions to {lean}`U` and {lean}`Uᗮ`. -/
theorem eq_extendByZero_add_extendByZero_orthogonal_of_commute {y : E →L[𝕜] E}
    (hy : Commute U.starProjection y) :
    y = U.extendByZero (U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL) +
      Uᗮ.extendByZero (Uᗮ.orthogonalProjectionOnto ∘L y ∘L Uᗮ.subtypeL) := by
  rw [extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection_of_commute hy,
    extendByZero_comp_orthogonalProjectionOnto_comp_subtypeL_eq_mul_starProjection_of_commute
      (commute_starProjection_orthogonal_iff.2 hy), ← mul_add, U.starProjection_orthogonal',
    add_sub_cancel, mul_one]

/-! ### Loewner order and commutators -/

omit [CompleteSpace E] in
/-- Compression to a complete subspace is monotone for the Loewner order. -/
theorem orthogonalProjectionOnto_comp_comp_subtypeL_mono {S T : E →L[𝕜] E} (h : S ≤ T) :
    U.orthogonalProjectionOnto ∘L S ∘L U.subtypeL ≤
      U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at h ⊢
  simpa [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp] using
    h.orthogonalProjectionOnto_comp U

/-- Extending by zero preserves and reflects the Loewner order. -/
@[simp]
theorem extendByZero_le_extendByZero_iff {S T : U →L[𝕜] U} :
    U.extendByZero S ≤ U.extendByZero T ↔ S ≤ T := by
  refine ⟨fun h ↦ by simpa using orthogonalProjectionOnto_comp_comp_subtypeL_mono (U := U) h,
    fun h ↦ ?_⟩
  rw [← sub_nonneg] at h ⊢
  rw [← map_sub, ContinuousLinearMap.nonneg_iff_isPositive, extendByZero_def,
    ← U.adjoint_subtypeL]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.1 h).conj_adjoint _

/-- Extending by zero is monotone for the Loewner order. -/
theorem monotone_extendByZero : Monotone U.extendByZero :=
  fun _ _ ↦ extendByZero_le_extendByZero_iff.2

/-- When {lean}`y` commutes with {lean}`U.starProjection`, the commutator of {lean}`y` with an
operator extended by zero from {lean}`U` is the extension by zero of the commutator with the
compression of {lean}`y`. -/
theorem extendByZero_lie_of_commute {y : E →L[𝕜] E} (hy : Commute U.starProjection y)
    (S : U →L[𝕜] U) :
    ⁅U.extendByZero S, y⁆ = U.extendByZero ⁅S, U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, extendByZero_mul_of_commute hy,
    mul_extendByZero_of_commute hy]

/-- When {lean}`y` commutes with {lean}`U.starProjection`, compression to {lean}`U` turns
commutators with {lean}`y` into commutators with the compression of {lean}`y`. -/
theorem orthogonalProjectionOnto_comp_lie_comp_subtypeL_of_commute {y : E →L[𝕜] E}
    (hy : Commute U.starProjection y) (T : E →L[𝕜] E) :
    U.orthogonalProjectionOnto ∘L ⁅T, y⁆ ∘L U.subtypeL =
      ⁅U.orthogonalProjectionOnto ∘L T ∘L U.subtypeL,
        U.orthogonalProjectionOnto ∘L y ∘L U.subtypeL⁆ := by
  apply U.extendByZero_injective
  rw [← extendByZero_lie_of_commute hy]
  simp only [← starProjection_mul_mul_starProjection_eq_extendByZero, Ring.lie_def, mul_sub,
    sub_mul, mul_assoc, hy.eq]
  rw [← mul_assoc U.starProjection y, hy.eq, mul_assoc]

end Submodule
