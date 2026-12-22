/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Algebra.Module.SnakeLemma
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Exact.Sequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel–cokernel sequence of a map of short exact sequences

Consider a commutative diagram of modules with exact rows
```
M₁ -f₁→ M₂ -f₂→ M₃
|       |       |
i₁      i₂      i₃
↓       ↓       ↓
N₁ -g₁→ N₂ -g₂→ N₃
```
in which $`f_1` and $`g_1` are injective and $`f_2` and $`g_2` are surjective. The snake lemma gives
the six-term exact sequence
$$`0 \to \ker i_1 \to \ker i_2 \to \ker i_3 \to \operatorname{coker} i_1
  \to \operatorname{coker} i_2 \to \operatorname{coker} i_3 \to 0.`
Its outer maps are the restrictions of $`f_1, f_2` to the kernels and the maps $`g_1, g_2` induce on
the cokernels; the connecting map {forward}`Function.Exact.snakeδ` is Mathlib's
{name}`SnakeLemma.δ'` applied to the kernel inclusion of $`i_3` and the cokernel projection of
$`i_1`. This file records the exactness of the kernel row, of the cokernel row and at both ends of
the connecting map, and derives the two-out-of-three property for vertical maps with
finite-dimensional kernel and cokernel together with the additivity of the index,
$`\operatorname{index}(i_2) = \operatorname{index}(i_1) + \operatorname{index}(i_3)`. These are the
algebraic inputs for the corresponding statements about Fredholm operators.

The sequence is built from Mathlib's module form of the snake lemma rather than from the categorical
{name (scope := "Mathlib.Algebra.Homology.ShortComplex.SnakeLemma")}`CategoryTheory.ShortComplex.SnakeInput`,
so that the six modules may live in different universes.

## Main declarations

* {forward}`Function.Exact.restrict_ker`: the kernel row $`\ker i_1 \to \ker i_2 \to \ker i_3` is
  exact.
* {forward}`Function.Exact.mapQ_range`: the cokernel row
  $`\operatorname{coker}(i_1) \to \operatorname{coker}(i_2) \to \operatorname{coker}(i_3)` is exact.
* {forward}`Function.Exact.snakeδ`: the connecting map $`\ker i_3 \to \operatorname{coker}(i_1)`,
  with exactness {forward}`Function.Exact.restrict_ker_snakeδ` at $`\ker i_3` and
  {forward}`Function.Exact.snakeδ_mapQ_range` at $`\operatorname{coker}(i_1)`.
* {forward}`LinearMap.snakeδ_prodMap_eq_zero`: the connecting map of a direct sum, with split rows,
  vanishes.
* {forward}`LinearMap.finiteDimensional_ker₂_of_finiteDimensional_ker₁₃` and
  {forward}`LinearMap.finiteDimensional_coker₂_of_finiteDimensional_coker₁₃`: finiteness in the
  middle.
* {forward}`LinearMap.finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁` and
  {forward}`LinearMap.finiteDimensional_coker₁_of_finiteDimensional_ker₃_coker₂`: finiteness across
  the connecting map.
* {forward}`LinearMap.index_eq_add_of_exact`: the index of $`i_2` is the sum of the indices of
  $`i_1` and $`i_3`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §1.
-/

public section

open Function Module Submodule LinearMap

variable {R M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]

section Ring

variable [Ring R] [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂]
  [Module R N₃]
  {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃}
  {i₁ : M₁ →ₗ[R] N₁} {i₂ : M₂ →ₗ[R] N₂} {i₃ : M₃ →ₗ[R] N₃}

/-- *Exactness of the kernel row.* For a commutative diagram with exact top row $`f_1, f_2` and
injective {lean}`g₁`, the restrictions of {lean}`f₁` and {lean}`f₂` to the kernels of the vertical
maps form an exact sequence {lean}`ker i₁ → ker i₂ → ker i₃`. -/
theorem Function.Exact.restrict_ker (hf : Exact f₁ f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    Exact (f₁.restrict (fun _ ↦ map_mem_ker_of_comp_eq f₁ h₁))
      (f₂.restrict (fun _ ↦ map_mem_ker_of_comp_eq f₂ h₂)) := by
  rintro ⟨y, hy⟩
  constructor
  · intro h0
    obtain ⟨x, rfl⟩ := (hf y).1 (congrArg Subtype.val h0)
    refine ⟨⟨x, hg₁ ?_⟩, rfl⟩
    rw [map_zero, ← LinearMap.comp_apply, h₁, LinearMap.comp_apply]
    exact hy
  · rintro ⟨⟨x, _⟩, hxy⟩
    ext
    rw [← hxy, coe_restrict_apply, coe_restrict_apply, hf.apply_apply_eq_zero,
      ZeroMemClass.coe_zero]

/-- *Exactness of the cokernel row.* For a commutative diagram with exact bottom row $`g_1, g_2` and
surjective {lean}`f₂`, the maps induced by {lean}`g₁` and {lean}`g₂` on the cokernels of the
vertical maps form an exact sequence
$`\operatorname{coker}(i_1) \to \operatorname{coker}(i_2) \to \operatorname{coker}(i_3)`. -/
theorem Function.Exact.mapQ_range (hg : Exact g₁ g₂) (hf₂ : Surjective f₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    Exact ((range i₁).mapQ (range i₂) g₁ (range_le_comap_range_of_comp_eq h₁))
      ((range i₂).mapQ (range i₃) g₂ (range_le_comap_range_of_comp_eq h₂)) := by
  rw [hg.exact_mapQ_iff]
  rintro _ ⟨-, z, rfl⟩
  obtain ⟨w, rfl⟩ := hf₂ z
  exact ⟨i₂ w, ⟨w, rfl⟩, LinearMap.congr_fun h₂ w⟩

end Ring

section CommRing

variable [CommRing R] [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂]
  [Module R N₃]
  {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {g₁ : N₁ →ₗ[R] N₂} {g₂ : N₂ →ₗ[R] N₃}
  {i₁ : M₁ →ₗ[R] N₁} {i₂ : M₂ →ₗ[R] N₂} {i₃ : M₃ →ₗ[R] N₃}

/-- The connecting map $`\ker i_3 \to \operatorname{coker}(i_1)` of the snake lemma, for a
commutative diagram with exact rows, {lean}`f₂` surjective and {lean}`g₁` injective. It is Mathlib's
{name}`SnakeLemma.δ'` for the kernel inclusion of {lean}`i₃` and the cokernel projection of
{lean}`i₁`. -/
noncomputable def Function.Exact.snakeδ (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) : ker i₃ →ₗ[R] N₁ ⧸ range i₁ :=
  SnakeLemma.δ' i₁ i₂ i₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂ (ker i₃).subtype (exact_subtype_ker_map i₃)
    (range i₁).mkQ (exact_map_mkQ_range i₁) hf₂ hg₁

/-- The connecting map {name}`Function.Exact.snakeδ` is Mathlib's {name}`SnakeLemma.δ'`. -/
theorem Function.Exact.snakeδ_eq_δ' (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    hf.snakeδ hg hf₂ hg₁ h₁ h₂ = SnakeLemma.δ' i₁ i₂ i₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂ (ker i₃).subtype
      (exact_subtype_ker_map i₃) (range i₁).mkQ (exact_map_mkQ_range i₁) hf₂ hg₁ :=
  (rfl)

/-- The connecting map sends $`x \in \ker i_3` to the class of {lean}`z`, where {lean}`f₂ y = x` and
{lean}`g₁ z = i₂ y`. -/
theorem Function.Exact.snakeδ_apply (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) (x : ker i₃) (y : M₂)
    (hy : f₂ y = x) (z : N₁) (hz : g₁ z = i₂ y) :
    hf.snakeδ hg hf₂ hg₁ h₁ h₂ x = Submodule.Quotient.mk z :=
  SnakeLemma.δ'_eq i₁ i₂ i₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂ _ _ _ _ hf₂ hg₁ x y hy z hz

/-- *Exactness at {lean}`ker i₃`.* The snake sequence
$`\ker i_2 \to \ker i_3 \to \operatorname{coker}(i_1)` is exact. -/
theorem Function.Exact.restrict_ker_snakeδ (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    Exact (f₂.restrict fun _ ↦ map_mem_ker_of_comp_eq f₂ h₂) (hf.snakeδ hg hf₂ hg₁ h₁ h₂) :=
  SnakeLemma.exact_δ'_right i₁ i₂ i₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂ (ker i₂).subtype
    (exact_subtype_ker_map i₂) (ker i₃).subtype (exact_subtype_ker_map i₃) (range i₁).mkQ
    (exact_map_mkQ_range i₁) hf₂ hg₁ _ (by ext; simp) (ker i₃).injective_subtype

/-- *Exactness at $`\operatorname{coker}(i_1)`.* The snake sequence
$`\ker i_3 \to \operatorname{coker}(i_1) \to \operatorname{coker}(i_2)` is exact. -/
theorem Function.Exact.snakeδ_mapQ_range (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    Exact (hf.snakeδ hg hf₂ hg₁ h₁ h₂)
      ((range i₁).mapQ (range i₂) g₁ (range_le_comap_range_of_comp_eq h₁)) :=
  SnakeLemma.exact_δ'_left i₁ i₂ i₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂ (ker i₃).subtype
    (exact_subtype_ker_map i₃) (range i₁).mkQ (exact_map_mkQ_range i₁) (range i₂).mkQ
    (exact_map_mkQ_range i₂) hf₂ hg₁ _ (mapQ_mkQ ..) (range i₁).mkQ_surjective

/-- *The connecting map of a direct sum vanishes.* For the split rows
$`0 \to M_1 \to M_1 \times M_3 \to M_3 \to 0` and $`0 \to N_1 \to N_1 \times N_3 \to N_3 \to 0` and
the vertical maps {lean}`j₁`, {lean}`j₁.prodMap j₃` and {lean}`j₃`, the connecting map
$`\ker j_3 \to \operatorname{coker}(j_1)` is zero: $`x \in \ker j_3` lifts to
$`(0, x)`, an element of the kernel of {lean}`j₁.prodMap j₃`. -/
theorem LinearMap.snakeδ_prodMap_eq_zero (j₁ : M₁ →ₗ[R] N₁) (j₃ : M₃ →ₗ[R] N₃) :
    Exact.inl_snd.snakeδ Exact.inl_snd (snd_surjective (R := R)) (inl_injective (R := R))
      (prodMap_comp_inl j₁ j₃).symm (snd_comp_prodMap j₁ j₃) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [Exact.inl_snd.snakeδ_apply Exact.inl_snd (snd_surjective (R := R)) (inl_injective (R := R))
    (prodMap_comp_inl j₁ j₃).symm (snd_comp_prodMap j₁ j₃) x (0, x) rfl 0
    (by simp [mem_ker.1 x.property])]
  simp

end CommRing

namespace LinearMap

section DivisionRing

variable {k : Type*} [DivisionRing k] [Module k M₁] [Module k M₂] [Module k M₃] [Module k N₁]
  [Module k N₂] [Module k N₃]
  {f₁ : M₁ →ₗ[k] M₂} {f₂ : M₂ →ₗ[k] M₃} {g₁ : N₁ →ₗ[k] N₂} {g₂ : N₂ →ₗ[k] N₃}
  {i₁ : M₁ →ₗ[k] N₁} {i₂ : M₂ →ₗ[k] N₂} {i₃ : M₃ →ₗ[k] N₃}

/-- In a commutative diagram with exact top row and injective {lean}`g₁`, if the outer vertical maps
have finite-dimensional kernels, so does the middle one. -/
theorem finiteDimensional_ker₂_of_finiteDimensional_ker₁₃ [FiniteDimensional k (ker i₁)]
    [FiniteDimensional k (ker i₃)] (hf : Exact f₁ f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional k (ker i₂) :=
  (hf.restrict_ker hg₁ h₁ h₂).moduleFinite

/-- In a commutative diagram with exact bottom row and surjective {lean}`f₂`, if the outer vertical
maps have finite-dimensional cokernels, so does the middle one. -/
theorem finiteDimensional_coker₂_of_finiteDimensional_coker₁₃
    [FiniteDimensional k (N₁ ⧸ range i₁)] [FiniteDimensional k (N₃ ⧸ range i₃)]
    (hg : Exact g₁ g₂) (hf₂ : Surjective f₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional k (N₂ ⧸ range i₂) :=
  (hg.mapQ_range hf₂ h₁ h₂).moduleFinite

/-- In a commutative square $`g_1 \circ i_1 = i_2 \circ f_1` with {lean}`f₁` injective, a
finite-dimensional kernel of {lean}`i₂` forces a finite-dimensional kernel of {lean}`i₁`. -/
theorem finiteDimensional_ker₁_of_finiteDimensional_ker₂ [FiniteDimensional k (ker i₂)]
    (hf₁ : Injective f₁) (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) :
    FiniteDimensional k (ker i₁) :=
  .of_injective _ (injective_restrict hf₁ fun _ ↦ map_mem_ker_of_comp_eq f₁ h₁)

/-- In a commutative square $`g_2 \circ i_2 = i_3 \circ f_2` with {lean}`g₂` surjective, a
finite-dimensional cokernel of {lean}`i₂` forces a finite-dimensional cokernel of {lean}`i₃`. -/
theorem finiteDimensional_coker₃_of_finiteDimensional_coker₂
    [FiniteDimensional k (N₂ ⧸ range i₂)] (hg₂ : Surjective g₂) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional k (N₃ ⧸ range i₃) :=
  .of_surjective _ (mapQ_surjective _ _ g₂ (range_le_comap_range_of_comp_eq h₂) hg₂)

end DivisionRing

section Field

variable {k : Type*} [Field k] [Module k M₁] [Module k M₂] [Module k M₃] [Module k N₁]
  [Module k N₂] [Module k N₃]
  {f₁ : M₁ →ₗ[k] M₂} {f₂ : M₂ →ₗ[k] M₃} {g₁ : N₁ →ₗ[k] N₂} {g₂ : N₂ →ₗ[k] N₃}
  {i₁ : M₁ →ₗ[k] N₁} {i₂ : M₂ →ₗ[k] N₂} {i₃ : M₃ →ₗ[k] N₃}

/-- In a commutative diagram with exact rows, {lean}`f₂` surjective and {lean}`g₁` injective, if the
kernel of {lean}`i₂` and the cokernel of {lean}`i₁` are finite dimensional, so is the kernel of
{lean}`i₃`: the snake sequence $`\ker i_2 \to \ker i_3 \to \operatorname{coker}(i_1)` is exact. -/
theorem finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁ [FiniteDimensional k (ker i₂)]
    [FiniteDimensional k (N₁ ⧸ range i₁)] (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional k (ker i₃) :=
  (hf.restrict_ker_snakeδ hg hf₂ hg₁ h₁ h₂).moduleFinite

/-- In a commutative diagram with exact rows, {lean}`f₂` surjective and {lean}`g₁` injective, if the
kernel of {lean}`i₃` and the cokernel of {lean}`i₂` are finite dimensional, so is the cokernel of
{lean}`i₁`: the snake sequence
$`\ker i_3 \to \operatorname{coker}(i_1) \to \operatorname{coker}(i_2)` is exact. -/
theorem finiteDimensional_coker₁_of_finiteDimensional_ker₃_coker₂ [FiniteDimensional k (ker i₃)]
    [FiniteDimensional k (N₂ ⧸ range i₂)] (hf : Exact f₁ f₂) (hg : Exact g₁ g₂)
    (hf₂ : Surjective f₂) (hg₁ : Injective g₁)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional k (N₁ ⧸ range i₁) :=
  (hf.snakeδ_mapQ_range hg hf₂ hg₁ h₁ h₂).moduleFinite

/-- *Additivity of the index along a map of short exact sequences.* For a commutative diagram whose
rows $`0 \to M_1 \to M_2 \to M_3 \to 0` and $`0 \to N_1 \to N_2 \to N_3 \to 0` are short exact, if
the outer vertical maps have finite-dimensional kernels and cokernels, then
{lean}`index i₂ = index i₁ + index i₃`. The middle map then has finite-dimensional kernel and
cokernel as well, by {name}`finiteDimensional_ker₂_of_finiteDimensional_ker₁₃` and
{name}`finiteDimensional_coker₂_of_finiteDimensional_coker₁₃`. -/
theorem index_eq_add_of_exact [FiniteDimensional k (ker i₁)] [FiniteDimensional k (ker i₃)]
    [FiniteDimensional k (N₁ ⧸ range i₁)] [FiniteDimensional k (N₃ ⧸ range i₃)]
    (hf : Exact f₁ f₂) (hg : Exact g₁ g₂) (hf₁ : Injective f₁) (hf₂ : Surjective f₂)
    (hg₁ : Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    i₂.index = i₁.index + i₃.index := by
  -- `0 → ker i₁ → ker i₂ → ker i₃ → coker i₁ → coker i₂ → coker i₃ → 0`
  have := finiteDimensional_ker₂_of_finiteDimensional_ker₁₃ hf hg₁ h₁ h₂
  have := finiteDimensional_coker₂_of_finiteDimensional_coker₁₃ hg hf₂ h₁ h₂
  have := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six _ _ _ _ _
    (injective_restrict hf₁ fun _ ↦ map_mem_ker_of_comp_eq f₁ h₁) (hf.restrict_ker hg₁ h₁ h₂)
    (hf.restrict_ker_snakeδ hg hf₂ hg₁ h₁ h₂) (hf.snakeδ_mapQ_range hg hf₂ hg₁ h₁ h₂)
    (hg.mapQ_range hf₂ h₁ h₂) (mapQ_surjective _ _ g₂ (range_le_comap_range_of_comp_eq h₂) hg₂)
  simp only [index_eq_finrank_sub]
  linarith

end Field

end LinearMap
