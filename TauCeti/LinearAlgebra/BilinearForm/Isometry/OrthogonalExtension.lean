/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.LeftAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending isometries of a nondegenerate subspace by the identity

Let $`\iota : W \to V` be an isometric embedding of a finite-dimensional bilinear space $`(W, B')`
into a bilinear space $`(V, B)`, and suppose that $`B'` is nondegenerate. Then $`V` is the
orthogonal sum of the image of $`\iota` and its orthogonal complement. The projection onto the first
summand, read in $`W`, is the left adjoint $`\pi = \operatorname{leftAdjoint}(B, \iota, hB')` of
$`\iota` ({name}`LinearMap.BilinForm.leftAdjoint`): the vector $`\pi v` is characterized by
$`B'(\pi(v), w) = B(v, \iota(w))` for every $`w`.

If moreover $`B` is symmetric, every isometry $`g` of $`B'` extends to the isometry
$`v \mapsto v + \iota(g(\pi(v)) - \pi(v))` of $`B` ({name}`LinearMap.BilinForm.adjointExtension`),
which acts as $`g` on the image of $`\iota` and as the identity on its orthogonal complement. The
extensions form an injective group homomorphism from $`\operatorname{Aut}(W, B')` to
$`\operatorname{Aut}(V, B)`, the isometry group extension along $`\iota`.

For an integral lattice this is how isometries of a sublattice spanning a nondegenerate rational
subspace become rational isometries of the whole lattice; a congruence condition then makes them
preserve the lattice itself.

## Main definitions

* {forward}`LinearMap.BilinForm.Isometry.isometryGroupExtend`: the extension homomorphism.

## Main results

* {forward}`LinearMap.BilinForm.Isometry.isometryGroupExtend_apply`: the formula for the extension.
* {forward}`LinearMap.BilinForm.Isometry.isometryGroupExtend_apply_left` and
  {forward}`LinearMap.BilinForm.Isometry.isometryGroupExtend_apply_of_forall_eq_zero`: the extension
  acts as $`g` on the image of $`\iota` and fixes its orthogonal complement.
* {forward}`LinearMap.BilinForm.Isometry.isometryGroupExtend_injective`: the extension is injective.
-/

public section

open Module TauCeti.BilinForm
open LinearMap (BilinForm)

namespace LinearMap.BilinForm.Isometry

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {B : BilinForm K V} {B' : BilinForm K W}

/-- If {lean}`B` is symmetric, the extension of an isometry of {lean}`B'` along an isometric
embedding is an isometry of {lean}`B`. -/
private theorem isIsometry_adjointExtension (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) {g : W →ₗ[K] W} (hg : IsIsometry B' g) :
    IsIsometry B (B.adjointExtension ι.toLinearMap hB' g) := by
  have hB's : ∀ x y, B' x y = B' y x := fun x y ↦ by
    rw [← ι.map_app, ← ι.map_app, hB.eq]
  refine isIsometry_iff.mpr fun v u ↦ ?_
  have hv (z : W) : B v (ι z) = B' (B.leftAdjoint ι.toLinearMap hB' v) z :=
    (apply_leftAdjoint hB' v z).symm
  have hu (z : W) : B (ι z) u = B' z (B.leftAdjoint ι.toLinearMap hB' u) := by
    rw [hB.eq, hB's]
    exact (apply_leftAdjoint hB' u z).symm
  rw [adjointExtension_apply, adjointExtension_apply]
  simp only [coe_toLinearMap, map_add, LinearMap.add_apply, hv, hu, ι.map_app, map_sub,
    LinearMap.sub_apply, hg.apply]
  ring

private theorem adjointExtension_mul (ι : B' →bᵢ B) (hB' : B'.Nondegenerate)
    (g h : isometryGroup B') :
    B.adjointExtension ι.toLinearMap hB' ((g * h : isometryGroup B') : W ≃ₗ[K] W) =
      B.adjointExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W) ∘ₗ
        B.adjointExtension ι.toLinearMap hB' (h : W ≃ₗ[K] W) := by
  rw [adjointExtension_comp hB' ι.map_app, Subgroup.coe_mul, LinearEquiv.mul_eq_trans,
    LinearEquiv.coe_trans]

private theorem adjointExtension_one (ι : B' →bᵢ B) (hB' : B'.Nondegenerate) :
    B.adjointExtension ι.toLinearMap hB' ((1 : isometryGroup B') : W ≃ₗ[K] W) =
      LinearMap.id :=
  adjointExtension_id hB'

/-- *Extension of isometries by the identity.* For an isometric embedding {lean}`ι` of a
nondegenerate finite-dimensional bilinear space $`(W, B')` into a symmetric bilinear space
$`(V, B)`, the isometry $`g` of {lean}`B'` extends to the isometry of {lean}`B` acting as $`g` on
the image of {lean}`ι` and as the identity on its orthogonal complement. -/
noncomputable def isometryGroupExtend (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    isometryGroup B' →* isometryGroup B where
  toFun g := ⟨LinearEquiv.ofLinearMap
      (B.adjointExtension ι.toLinearMap hB' (g : W ≃ₗ[K] W))
      (B.adjointExtension ι.toLinearMap hB' ((g⁻¹ : isometryGroup B') : W ≃ₗ[K] W))
      (by rw [← adjointExtension_mul, mul_inv_cancel, adjointExtension_one])
      (by rw [← adjointExtension_mul, inv_mul_cancel, adjointExtension_one]),
    mem_isometryGroup_iff.mpr (isIsometry_adjointExtension ι hB hB'
        (mem_isometryGroup.mp g.property)).apply⟩
  map_one' := by
    ext v
    exact LinearMap.congr_fun (adjointExtension_one ι hB') v
  map_mul' g h := by
    ext v
    exact LinearMap.congr_fun (adjointExtension_mul ι hB' g h) v

/-- The extension acts by $`v \mapsto v + \iota(g(\pi(v)) - \pi(v))`. -/
theorem isometryGroupExtend_apply (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (v : V) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v =
      v + ι ((g : W ≃ₗ[K] W) (B.leftAdjoint ι.toLinearMap hB' v) -
        B.leftAdjoint ι.toLinearMap hB' v) :=
  adjointExtension_apply hB' _ v

/-- On the image of {lean}`ι`, the extension of {lean}`g` acts as {lean}`g`. -/
@[simp]
theorem isometryGroupExtend_apply_left (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate)
    (g : isometryGroup B') (w : W) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) (ι w) = ι ((g : W ≃ₗ[K] W) w) := by
  rw [← coe_toLinearMap ι]
  exact adjointExtension_apply_left hB' ι.map_app _ w

/-- On the orthogonal complement of the image of {lean}`ι`, the extension of {lean}`g` is the
identity. -/
theorem isometryGroupExtend_apply_of_forall_eq_zero (ι : B' →bᵢ B) (hB : B.IsSymm)
    (hB' : B'.Nondegenerate) (g : isometryGroup B') {v : V} (hv : ∀ w, B v (ι w) = 0) :
    (ι.isometryGroupExtend hB hB' g : V ≃ₗ[K] V) v = v :=
  adjointExtension_apply_of_leftAdjoint_eq_zero hB' _ ((leftAdjoint_eq_zero_iff hB' v).mpr hv)

/-- Distinct isometries of {lean}`B'` have distinct extensions. -/
theorem isometryGroupExtend_injective (ι : B' →bᵢ B) (hB : B.IsSymm) (hB' : B'.Nondegenerate) :
    Function.Injective (ι.isometryGroupExtend hB hB') := by
  intro g h hgh
  ext w
  apply ι.injective hB'.1
  rw [← isometryGroupExtend_apply_left ι hB hB', hgh, isometryGroupExtend_apply_left]

end LinearMap.BilinForm.Isometry
