/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Crossed cocycles on a free group

For an action $`\alpha` of $`G` on $`H`, a monoid homomorphism from $`G` to
$`\operatorname{MulAut}(H)`, a crossed cocycle is a function $`c` satisfying
$`c(g \cdot h) = c(g) \cdot \alpha(g, c(h))`. For a free group, arbitrary generator values extend
uniquely to a crossed cocycle through the semidirect product $`H \rtimes[\alpha] G`. This extension
lets callers evaluate the cocycle on a word from its generator values. The generator values also
describe the pullback along a homomorphism from a free group, the gauge action and the change of
coefficients.

## Main results

* {forward}`TauCeti.CrossedCocycle.ofFreeGroup`: extends a family of generator values to a crossed
  cocycle.
* {forward}`TauCeti.CrossedCocycle.ext_freeGroup`: generator values determine a free-group crossed
  cocycle.
* {forward}`TauCeti.CrossedCocycle.freeGroupEquiv`: evaluation at the generators gives an
  equivalence.
* {forward}`TauCeti.CrossedCocycle.comap_eq_ofFreeGroup`: the pullback along a homomorphism from a
  free group is the extension of its generator values.
* {forward}`TauCeti.CrossedCocycle.smul_ofFreeGroup`: gauge acts on the extension by acting on the
  generator values.
* {forward}`TauCeti.CrossedCocycle.ofFreeGroup_comp`: the extension commutes with a change of
  coefficients.

## References

* {name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.PresentedGroup")}`Representation.freeCocycleEquiv`
  is the linear model for this construction.
* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open SemidirectProduct

namespace TauCeti.CrossedCocycle

variable {H : Type*} [Group H] {I : Type*} {α : FreeGroup I →* MulAut H}

/-- The crossed cocycle for {lean}`α` with value $`x(i)` on the generator indexed by $`i`. -/
def ofFreeGroup (x : I → H) : CrossedCocycle α :=
  ofSemidirectHom (β := α) (η := MonoidHom.id _)
    (FreeGroup.lift fun i ↦ ⟨x i, FreeGroup.of i⟩)
    (FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        SemidirectProduct.rightHom_eq_right, MonoidHom.coe_id]
      rfl)

/-- The extension takes the prescribed value on each generator. -/
@[simp]
theorem ofFreeGroup_of (x : I → H) (i : I) :
    ofFreeGroup (α := α) x (FreeGroup.of i) = x i := by
  rw [ofFreeGroup, ofSemidirectHom_apply (β := α) (η := MonoidHom.id (FreeGroup I)),
    FreeGroup.lift_apply_of]

/-- Two crossed cocycles on a free group are equal if they agree on the generators. -/
theorem ext_freeGroup {c c' : CrossedCocycle α}
    (h : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) : c = c' := by
  refine ext_of_closure_eq_top (FreeGroup.closure_range_of I) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- Evaluation at the generators identifies crossed cocycles for {lean}`α` with families $`I \to H`.
-/
def freeGroupEquiv : CrossedCocycle α ≃ (I → H) where
  toFun c i := c (FreeGroup.of i)
  invFun := ofFreeGroup
  left_inv c := ext_freeGroup (ofFreeGroup_of (α := α) fun i ↦ c (FreeGroup.of i))
  right_inv x := funext (ofFreeGroup_of (α := α) x)

/-- The forward equivalence evaluates the cocycle on a generator. -/
@[simp]
theorem freeGroupEquiv_apply (c : CrossedCocycle α) (i : I) :
    freeGroupEquiv c i = c (FreeGroup.of i) :=
  (rfl)

/-- The inverse equivalence extends the prescribed generator values. -/
@[simp]
theorem freeGroupEquiv_symm_apply (x : I → H) :
    (freeGroupEquiv (α := α)).symm x = ofFreeGroup x :=
  (rfl)

/-- Evaluating the extension on the generators recovers the original family. -/
@[simp]
theorem freeGroupEquiv_ofFreeGroup (x : I → H) :
    freeGroupEquiv (ofFreeGroup (α := α) x) = x := by
  rw [← freeGroupEquiv_symm_apply]
  exact Equiv.apply_symm_apply (freeGroupEquiv (α := α)) x

/-- Extending the generator values of a crossed cocycle recovers that cocycle. -/
@[simp]
theorem ofFreeGroup_freeGroupEquiv (c : CrossedCocycle α) :
    ofFreeGroup (freeGroupEquiv c) = c := by
  rw [← freeGroupEquiv_symm_apply]
  exact Equiv.symm_apply_apply freeGroupEquiv c

/-! ### Pullback along a homomorphism from a free group -/

section Comap

variable {G J : Type*} [Group G] {β : G →* MulAut H}

/-- The pullback of a crossed cocycle along a homomorphism {lean}`v` from a free group is the
extension of the values of the cocycle on the images of the generators. -/
theorem comap_eq_ofFreeGroup (c : CrossedCocycle β) (v : FreeGroup J →* G) :
    c.comap v = ofFreeGroup fun j ↦ c (v (FreeGroup.of j)) :=
  ext_freeGroup fun j ↦ by simp

end Comap

/-! ### Gauge -/

/-- Gauge by {lean}`h` sends the extension of the generator values {lean}`x` to the extension of the
generator values {lean}`fun i ↦ h * x i * (α (FreeGroup.of i) h)⁻¹`. -/
theorem smul_ofFreeGroup (h : H) (x : I → H) :
    h • ofFreeGroup (α := α) x = ofFreeGroup fun i ↦ h * x i * (α (FreeGroup.of i) h)⁻¹ :=
  ext_freeGroup fun i ↦ by simp

/-! ### Change of coefficients -/

section Map

variable {H' : Type*} [Group H'] {α' : FreeGroup I →* MulAut H'}
  (f : H →* H') (hf : ∀ g x, f (α g x) = α' g (f x))

/-- Extending the images under {lean}`f` of generator values is the change of coefficients of the
extension. -/
theorem ofFreeGroup_comp (x : I → H) :
    ofFreeGroup (α := α') (f ∘ x) = (ofFreeGroup (α := α) x).map f hf :=
  ext_freeGroup fun i ↦ by simp

end Map

end TauCeti.CrossedCocycle
