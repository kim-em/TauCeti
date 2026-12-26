/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Coproducts of continuous linear maps and their surjectivity

For continuous linear maps $`f_1`, a continuous $`R`-linear map from $`M_1` to $`M` and $`f_2`, a
continuous $`R`-linear map from $`M_2` to $`M`, the coproduct $`\operatorname{coprod}(f_1, f_2)`, a
continuous $`R`-linear map from $`M_1 \times M_2` to $`M`, $`(x, y) \mapsto f_1 x + f_2 y`, is
surjective if and only if the ranges of $`f_1` and $`f_2` span $`M`
($`\operatorname{range}(f_1) \sqcup \operatorname{range}(f_2) = \top`). Over a ring, when $`M_2` is
an additive commutative group and $`M` is a topological additive group, the same subspace-sum
condition characterizes surjectivity of $`\operatorname{coprod}(f_1, -f_2)`,
$`(x, y) \mapsto f_1 x - f_2 y`, which is the linear transversality condition for two maps with a
common target. Extending a map by the zero map on a second factor only sees the first component
({forward}`ContinuousLinearMap.coprod_zero_right`), so a right inverse $`g` of $`f` pads to the
right inverse $`x \mapsto (g x, 0)` of the extended map
({forward}`ContinuousLinearMap.coprod_zero_comp_prod_zero`), and conversely the first component of a
right inverse of the extended map is a right inverse of $`f`
({forward}`ContinuousLinearMap.coprod_zero_comp`). Since the first projection is surjective, the
extended map vanishes only when $`f` does ({forward}`ContinuousLinearMap.comp_fst_eq_zero_iff`).
Like addition (Mathlib's {name}`ContinuousLinearMap.coprod_add`), subtraction of coproducts is
componentwise ({forward}`ContinuousLinearMap.coprod_sub`).

## Main results

* {forward}`ContinuousLinearMap.surjective_coprod_iff`: surjectivity of
  $`\operatorname{coprod}(f_1, f_2)` is equivalent to
  $`\operatorname{range}(f_1) \sqcup \operatorname{range}(f_2) = \top`.
* {forward}`ContinuousLinearMap.surjective_coprod_neg_iff`: surjectivity of
  $`\operatorname{coprod}(f_1, -f_2)` is equivalent to
  $`\operatorname{range}(f_1) \sqcup \operatorname{range}(f_2) = \top`.
* {forward}`ContinuousLinearMap.coprod_zero_right`:
  $`\operatorname{coprod}(f, 0) = f \circ \operatorname{fst}(R, M_1, M_2)`.
* {forward}`ContinuousLinearMap.coprod_zero_comp`:
  $`\operatorname{coprod}(f, 0) \circ Q = f \circ (\operatorname{fst}(R, M_1, M_2) \circ Q)`.
* {forward}`ContinuousLinearMap.coprod_zero_comp_prod_zero`:
  $`\operatorname{coprod}(f, 0) \circ \operatorname{prod}(g, 0) = f \circ g`.
* {forward}`ContinuousLinearMap.mem_ker_coprod_zero_iff`: $`(x, y)` lies in the kernel of
  $`\operatorname{coprod}(f, 0)` exactly when $`x` lies in the kernel of $`f`.
* {forward}`ContinuousLinearMap.comp_fst_eq_zero_iff`: a map vanishes once its pullback along the
  first projection does, $`f \circ \operatorname{fst}(R, M_1, M_2) = 0 \iff f = 0`.
* {forward}`ContinuousLinearMap.coprod_sub`:
  $`\operatorname{coprod}(f_1 - g_1, f_2 - g_2) = \operatorname{coprod}(f_1, f_2) - \operatorname{coprod}(g_1, g_2)`.
-/

public section

namespace ContinuousLinearMap

section Semiring

variable {R M M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommMonoid M] [Module R M] [ContinuousAdd M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The coproduct $`(x, y) \mapsto f_1 x + f_2 y` of two continuous linear maps is surjective if and
only if their ranges together span the codomain. -/
theorem surjective_coprod_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Surjective (f₁.coprod f₂) ↔ f₁.range ⊔ f₂.range = ⊤ := by
  rw [← coe_coe, coe_coprod]
  exact LinearMap.surjective_coprod_iff _ _

/-- The coproduct of {lean}`f` with the zero map on a second factor is {lean}`f` composed with the
first projection. -/
theorem coprod_zero_right (f : M₁ →L[R] M) :
    f.coprod (0 : M₂ →L[R] M) = f.comp (fst R M₁ M₂) := by
  ext <;> simp

/-- Precomposing the coproduct of {lean}`f` with the zero map by {lean}`Q` gives {lean}`f`
precomposed by the first component of {lean}`Q`. In particular a right inverse {lean}`Q` of
$`\operatorname{coprod}(f, 0)` gives the right inverse {lean}`fun x => (Q x).1` of {lean}`f`. -/
theorem coprod_zero_comp {N : Type*} [TopologicalSpace N] [AddCommMonoid N] [Module R N]
    (f : M₁ →L[R] M) (Q : N →L[R] M₁ × M₂) :
    (f.coprod (0 : M₂ →L[R] M)).comp Q = f.comp ((fst R M₁ M₂).comp Q) := by
  rw [coprod_zero_right, comp_assoc]

/-- Precomposing the coproduct of {lean}`f` with the zero map by $`x \mapsto (g x, 0)` gives
$`f \circ g`. In particular a right inverse {lean}`g` of {lean}`f` gives the right inverse
$`x \mapsto (g x, 0)` of $`\operatorname{coprod}(f, 0)`. -/
theorem coprod_zero_comp_prod_zero {N : Type*} [TopologicalSpace N] [AddCommMonoid N]
    [Module R N] (f : M₁ →L[R] M) (g : N →L[R] M₁) :
    (f.coprod (0 : M₂ →L[R] M)).comp (g.prod 0) = f.comp g := by
  rw [coprod_zero_comp, fst_comp_prod]

/-- A pair $`(x, y)` lies in the kernel of the coproduct of {lean}`f` with the zero map on a second
factor exactly when {lean}`x` lies in the kernel of {lean}`f`. -/
theorem mem_ker_coprod_zero_iff {f : M₁ →L[R] M} {x : M₁} {y : M₂} :
    (x, y) ∈ (f.coprod (0 : M₂ →L[R] M)).ker ↔ x ∈ f.ker := by
  simp [coprod_zero_right]

/-- The kernel of the composite stabilized by {lean}`(g ∘L D₁).coprod D₂` consists of triples
$`(x, (l_1, l_2))` for which {lean}`(f x + D₁ l₁, l₂)` lies in the kernel of {lean}`g.coprod D₂`. -/
theorem mem_ker_coprod_comp_iff {F Λ : Type*}
    [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    [TopologicalSpace Λ] [AddCommMonoid Λ] [Module R Λ]
    {f : M₁ →L[R] F} {g : F →L[R] M} {D₁ : Λ →L[R] F} {D₂ : M₂ →L[R] M}
    {x : M₁} {l₁ : Λ} {l₂ : M₂} :
    (x, (l₁, l₂)) ∈ ((g ∘L f).coprod ((g ∘L D₁).coprod D₂)).ker ↔
      g (f x + D₁ l₁) + D₂ l₂ = 0 := by
  simp [map_add, add_assoc]

end Semiring

section Fst

variable {R M M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- A continuous linear map vanishes exactly when its pullback along the first projection
$`M_1 \times M_2 \to M_1` does. -/
@[simp]
theorem comp_fst_eq_zero_iff {f : M₁ →L[R] M} : f.comp (fst R M₁ M₂) = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [hf, zero_comp]⟩
  rw [← f.comp_id, ← fst_comp_inl (R := R) (M₂ := M₂), ← comp_assoc, hf, zero_comp]

end Fst

section Ring

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The difference coproduct $`(x, y) \mapsto f_1 x - f_2 y` of two continuous linear maps is
surjective if and only if their ranges together span the codomain. -/
theorem surjective_coprod_neg_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Surjective (f₁.coprod (-f₂)) ↔ f₁.range ⊔ f₂.range = ⊤ := by
  rw [← coe_coe, coe_coprod, toLinearMap_neg]
  exact LinearMap.surjective_coprod_neg_iff _ _

end Ring

section Sub

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The coproduct of differences is the difference of the coproducts. -/
@[simp]
theorem coprod_sub (f₁ g₁ : M₁ →L[R] M) (f₂ g₂ : M₂ →L[R] M) :
    (f₁ - g₁).coprod (f₂ - g₂) = f₁.coprod f₂ - g₁.coprod g₂ := by
  ext <;> simp

end Sub

end ContinuousLinearMap
