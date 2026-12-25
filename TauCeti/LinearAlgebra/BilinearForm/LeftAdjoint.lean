/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The left adjoint of a linear map between bilinear spaces

Let $`t : W \to V` be a linear map from a finite-dimensional bilinear space $`(W, B')` to a bilinear
space $`(V, B)`, and suppose that $`B'` is nondegenerate. The linear map $`\pi : V \to W`, given by
{forward}`LinearMap.BilinForm.leftAdjoint` applied to $`B`, $`t` and $`hB'` is the left adjoint of
$`t`: the vector $`\pi v` is characterized by $`B'(\pi(v), w) = B(v, t(w))` for every $`w`. It
vanishes exactly on the vectors $`v` with $`B(v, t(w)) = 0` for every $`w`.

When $`t` pulls $`B` back to $`B'`, for instance for an isometric embedding
$`\iota : (W, B') \to (V, B)`, $`\pi` is a left inverse of $`t`. Then $`V` is the orthogonal sum of
the image of $`t` and its orthogonal complement, and $`\pi` is the orthogonal projection onto the
first summand, read in $`W`.

For an endomorphism $`g` of $`W`, the linear map $`v \mapsto v + t(g(\pi(v)) - \pi(v))`
({forward}`LinearMap.BilinForm.adjointExtension`) is the identity on the vectors killed by $`\pi`.
When $`t` pulls $`B` back to $`B'`, it also acts as $`g` on the image of $`t`, read through $`\pi`,
and it is multiplicative in $`g`.

## Main definitions

* {forward}`LinearMap.BilinForm.leftAdjoint`: the left adjoint $`\pi : V \to W` of $`t`.
* {forward}`LinearMap.BilinForm.adjointExtension`: the linear map
  $`v \mapsto v + t(g(\pi(v)) - \pi(v))`.

## Main results

* {forward}`LinearMap.BilinForm.apply_leftAdjoint`: $`B'(\pi(v), w) = B(v, t(w))`.
* {forward}`LinearMap.BilinForm.leftAdjoint_apply_left`: $`\pi(t(w)) = w` when $`t` pulls $`B` back
  to $`B'`.
* {forward}`LinearMap.BilinForm.leftAdjoint_adjointExtension`: $`\pi(v + t(g(\pi(v)) - \pi(v)))` is
  $`g(\pi(v))` when $`t` pulls $`B` back to $`B'`.
* {forward}`LinearMap.BilinForm.adjointExtension_apply_left` and
  {forward}`LinearMap.BilinForm.adjointExtension_apply_of_leftAdjoint_eq_zero`: the extension of
  $`g` acts as $`g` on the image of $`t` when $`t` pulls $`B` back to $`B'`, and fixes the vectors
  killed by $`\pi`.
* {forward}`LinearMap.BilinForm.adjointExtension_comp` and
  {forward}`LinearMap.BilinForm.adjointExtension_id`: the extension is multiplicative when $`t`
  pulls $`B` back to $`B'`, and sends the identity to the identity.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {B : BilinForm K V} {B' : BilinForm K W} {t : W →ₗ[K] V}

/-! ## The left adjoint -/

variable (B t) in
/-- The left adjoint $`\pi : V \to W` of a linear map $`t : W \to V`, for a nondegenerate form
{lean}`B'` on the finite-dimensional space {lean}`W`: $`\pi v` is the unique vector such that
$`B'(\pi(v), w) = B(v, t(w))` for every $`w`. When {lean}`t` is an isometric embedding, $`\pi` is a
left inverse of {lean}`t` and $`t \circ \pi` is the orthogonal projection onto the image of
{lean}`t`. -/
noncomputable def leftAdjoint (hB' : B'.Nondegenerate) : V →ₗ[K] W :=
  (B'.toDual hB').symm.toLinearMap ∘ₗ t.dualMap ∘ₗ B

/-- The defining property of the left adjoint. -/
@[simp]
theorem apply_leftAdjoint (hB' : B'.Nondegenerate) (v : V) (w : W) :
    B' (B.leftAdjoint t hB' v) w = B v (t w) := by
  simp [leftAdjoint]

/-- The left adjoint and {lean}`t` form an adjoint pair for the forms {lean}`B` on {lean}`V` and
{lean}`B'` on {lean}`W`. -/
theorem isAdjointPair_leftAdjoint (hB' : B'.Nondegenerate) :
    IsAdjointPair B B' (B.leftAdjoint t hB') t :=
  apply_leftAdjoint hB'

/-- The left adjoint is the unique map with its defining property. -/
theorem eq_leftAdjoint_iff (hB' : B'.Nondegenerate) (v : V) (x : W) :
    x = B.leftAdjoint t hB' v ↔ ∀ w, B' x w = B v (t w) := by
  refine ⟨fun h w ↦ h ▸ apply_leftAdjoint hB' v w, fun h ↦ ?_⟩
  rw [← sub_eq_zero]
  exact hB'.1 _ fun w ↦ by simp [h]

/-- When {lean}`t` pulls {lean}`B` back to {lean}`B'`, for instance for an isometric embedding, the
left adjoint is a left inverse of {lean}`t`. -/
@[simp]
theorem leftAdjoint_apply_left (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (w : W) :
    B.leftAdjoint t hB' (t w) = w :=
  ((eq_leftAdjoint_iff hB' (t w) w).mpr fun w' ↦ (htt w w').symm).symm

/-- The left adjoint vanishes exactly on the orthogonal complement of the image. -/
theorem leftAdjoint_eq_zero_iff (hB' : B'.Nondegenerate) (v : V) :
    B.leftAdjoint t hB' v = 0 ↔ ∀ w, B v (t w) = 0 := by
  rw [eq_comm, eq_leftAdjoint_iff]
  exact ⟨fun h w ↦ by simpa using (h w).symm, fun h w ↦ by simp [h w]⟩

/-! ## The extension -/

variable (B t) in
/-- The linear map $`v \mapsto v + t(g(\pi(v)) - \pi(v))` for an endomorphism {lean}`g` of {lean}`W`
and the left adjoint $`\pi` of {lean}`t`. It is the identity on the orthogonal complement of the
image of {lean}`t`, and when {lean}`t` pulls {lean}`B` back to {lean}`B'` it extends {lean}`g`
({forward}`LinearMap.BilinForm.leftAdjoint_adjointExtension`). -/
noncomputable def adjointExtension (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) : V →ₗ[K] V :=
  LinearMap.id + t ∘ₗ (g - LinearMap.id) ∘ₗ B.leftAdjoint t hB'

/-- The extension of {lean}`g` acts by $`v \mapsto v + t(g(\pi(v)) - \pi(v))`. -/
theorem adjointExtension_apply (hB' : B'.Nondegenerate) (g : W →ₗ[K] W) (v : V) :
    B.adjointExtension t hB' g v =
      v + t (g (B.leftAdjoint t hB' v) - B.leftAdjoint t hB' v) := by
  simp [adjointExtension]

/-- When {lean}`t` pulls {lean}`B` back to {lean}`B'`, the extension of {lean}`g` acts as {lean}`g`
on the image of {lean}`t`. -/
@[simp]
theorem adjointExtension_apply_left (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (w : W) :
    B.adjointExtension t hB' g (t w) = t (g w) := by
  rw [adjointExtension_apply, leftAdjoint_apply_left hB' htt, map_sub, add_sub_cancel]

/-- The extension of {lean}`g` fixes every vector killed by the left adjoint. -/
theorem adjointExtension_apply_of_leftAdjoint_eq_zero (hB' : B'.Nondegenerate) (g : W →ₗ[K] W)
    {v : V} (hv : B.leftAdjoint t hB' v = 0) :
    B.adjointExtension t hB' g v = v := by
  rw [adjointExtension_apply, hv, map_zero, sub_zero, map_zero, add_zero]

/-- When {lean}`t` pulls {lean}`B` back to {lean}`B'`, the left adjoint intertwines the extension of
{lean}`g` with {lean}`g`. -/
theorem leftAdjoint_adjointExtension (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (g : W →ₗ[K] W) (v : V) :
    B.leftAdjoint t hB' (B.adjointExtension t hB' g v) =
      g (B.leftAdjoint t hB' v) := by
  rw [adjointExtension_apply, map_add, leftAdjoint_apply_left hB' htt, add_sub_cancel]

/-- When {lean}`t` pulls {lean}`B` back to {lean}`B'`, the extension of a composite is the composite
of the extensions. -/
theorem adjointExtension_comp (hB' : B'.Nondegenerate)
    (htt : ∀ w w', B (t w) (t w') = B' w w') (f g : W →ₗ[K] W) :
    B.adjointExtension t hB' f ∘ₗ B.adjointExtension t hB' g =
      B.adjointExtension t hB' (f ∘ₗ g) := by
  ext v
  simp only [LinearMap.comp_apply, adjointExtension_apply _ _ (B.adjointExtension t hB' g v),
    leftAdjoint_adjointExtension hB' htt]
  rw [adjointExtension_apply, adjointExtension_apply, add_assoc, ← map_add]
  congr 2
  abel

/-- The extension of the identity is the identity. -/
@[simp]
theorem adjointExtension_id (hB' : B'.Nondegenerate) :
    B.adjointExtension t hB' LinearMap.id = LinearMap.id := by
  ext v
  simp [adjointExtension_apply]

end LinearMap.BilinForm
