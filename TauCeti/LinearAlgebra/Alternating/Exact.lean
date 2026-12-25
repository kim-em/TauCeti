/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of composition with alternating maps

Composing with a linear map $`g` from $`N` to $`N'` (over $`R`) sends alternating maps on $`M` with
index type $`\iota` and values in $`N` to alternating maps on $`M` with index type $`\iota` and
values in $`N'` ({name}`LinearMap.compAlternatingMap`). This file shows that the functor sending
$`N` to the module of $`R`-linear alternating maps on $`M` with index type $`\iota` and values in
$`N` is left exact: it preserves injective maps and exactness at the middle of a sequence
$`0 \to N_1 \to N_2 \to N_3`. When $`M` is projective, so that every exterior power
$`\bigwedge_R^n M` is projective ({name}`exteriorPower.instProjective`), the functor sending $`N` to
the module of $`R`-linear alternating maps on $`M` with index type $`\operatorname{Fin}(n)` and
values in $`N` also preserves surjections, and so is exact. These are the facts that turn a short
exact sequence of coefficient modules into a short exact sequence of cochain complexes built from
alternating maps, such as the Chevalley–Eilenberg complex of a Lie algebra.

## Main results

* {forward}`LinearMap.compAlternatingMap_injective`: composition with an injective linear map is
  injective.
* {forward}`LinearMap.exact_compAlternatingMap`: composition preserves exactness of
  $`0 \to N_1 \to N_2 \to N_3`.
* {forward}`LinearMap.compAlternatingMap_surjective`: when $`M` is projective, composition with a
  surjective linear map is surjective on alternating maps indexed by {forward_lean}`Fin n`.
-/

public section

namespace LinearMap

variable {R M N₁ N₂ N₃ ι : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N₁] [Module R N₁]
  [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid N₃] [Module R N₃]

/-- Composition with an injective linear map is injective on alternating maps. -/
theorem compAlternatingMap_injective {f : N₁ →ₗ[R] N₂} (hf : Function.Injective f) :
    Function.Injective (f.compAlternatingMap : (M [⋀^ι]→ₗ[R] N₁) → M [⋀^ι]→ₗ[R] N₂) :=
  fun _ _ h ↦ AlternatingMap.ext fun v ↦ hf (AlternatingMap.congr_fun h v)

/-- Composition with alternating maps preserves exactness of a sequence
$`0 \to N_1 \to N_2 \to N_3`: an alternating map with values in {lean}`N₂` that {lean}`g` sends to
zero takes values in the image of {lean}`f`, and so factors through {lean}`f`. -/
theorem exact_compAlternatingMap {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (f.compAlternatingMap : (M [⋀^ι]→ₗ[R] N₁) → M [⋀^ι]→ₗ[R] N₂)
      g.compAlternatingMap := by
  intro ω
  refine ⟨fun hω ↦ ?_, ?_⟩
  · have hmem (v : ι → M) : ω v ∈ range f :=
      (hfg (ω v)).1 (by simpa using AlternatingMap.congr_fun hω v)
    refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.compAlternatingMap
      (ω.codRestrict (range f) hmem), AlternatingMap.ext fun v ↦ ?_⟩
    simp
  · rintro ⟨ω₁, rfl⟩
    ext v
    simp [hfg.apply_apply_eq_zero]

end Semiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃]

/-- When {lean}`M` is projective, composition with a surjective linear map is surjective on
alternating maps indexed by {lean}`Fin n`: such a map is a linear map out of the projective module
{lean}`⋀[R]^n M`, which lifts along {lean}`g`. -/
theorem compAlternatingMap_surjective [Module.Projective R M] {g : N₂ →ₗ[R] N₃}
    (hg : Function.Surjective g) (n : ℕ) :
    Function.Surjective (g.compAlternatingMap : (M [⋀^Fin n]→ₗ[R] N₂) → M [⋀^Fin n]→ₗ[R] N₃) := by
  intro ω
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g (exteriorPower.alternatingMapLinearEquiv ω)
    hg
  refine ⟨exteriorPower.alternatingMapLinearEquiv.symm h, AlternatingMap.ext fun v ↦ ?_⟩
  simpa [exteriorPower.alternatingMapLinearEquiv_symm_apply] using
    LinearMap.congr_fun hh (exteriorPower.ιMulti R n v)

end CommRing

end LinearMap
