/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Span.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites of intertwining linear maps

A linear map $`f : M \to N` intertwines endomorphisms $`\mathit{dM}` and $`\mathit{dN}` when
$`\mathit{dN} \circ f = f \circ \mathit{dM}`. This file records that intertwining is stable under
composition, the step behind the composition law of cochain maps assembled from maps commuting with
differentials. It also records that precomposition with a retraction of a section is a section of
precomposition ({forward}`LinearMap.lcomp_comp_lcomp_eq_id`), that the powers of precomposition by
an endomorphism are the precompositions by its powers ({forward}`LinearMap.lcomp_pow`), that
precomposition by the inclusion of a submodule $`P` kills exactly the maps vanishing on $`P`
({forward}`LinearMap.mem_ker_lcomp_subtype`), so that it kills precomposition by every map with
range in $`P` ({forward}`LinearMap.ker_lcomp_subtype_le_ker_lcomp`) and the kernels for
complementary submodules are complementary ({forward}`LinearMap.isCompl_ker_lcomp_subtype`), that
commuting squares $`f' \circ e_1 = e_2 \circ f` and $`g' \circ e_1' = e_2' \circ g` give the
commuting square of products ({forward}`LinearMap.prodMap_comp_prodCongr_eq_of_comp_eq`), that
negation commutes with every linear map ({forward}`LinearMap.comp_neg_eq_neg_comp`), that
multiplication by a scalar commutes with every linear endomorphism
({forward}`LinearMap.lsmul_comp_comm`), and that a composite $`P \circ L` is bijective exactly when
$`L` is injective, $`P` is onto, and the kernel of $`P` is complementary to the range of $`L`
({forward}`LinearMap.bijective_comp_iff`); in particular the range of a linear map and the kernel of
a linear left inverse of it are complementary
({forward}`LinearMap.isCompl_range_ker_of_leftInverse`). It also defines
{forward}`LinearMap.compUpTo`, the composite $`L(j - 1) \circ \cdots \circ L(0)`, an $`R`-linear map
from $`M(0)` to $`M(j)` of an initial segment of a chain of linear maps.

## Provenance

{forward}`LinearMap.compUpTo` and its lemmas are adapted from the source's definition New.compUpTo
in the source file grh/src/Lib/General/LinearAlgebra/TensorChains.lean of the grh-lean repository
([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026 Anthropic PBC),
generalized from $`\mathbb{C}`-vector spaces to modules over an arbitrary semiring $`R`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- If {lean}`f` intertwines {lean}`dM` with {lean}`dN` and {lean}`g` intertwines {lean}`dN` with
{lean}`dP`, then $`g \circ f` intertwines {lean}`dM` with {lean}`dP`. -/
theorem comp_comm_comp {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dP : P →ₗ[R] P} {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (hg : dP ∘ₗ g = g ∘ₗ dN) (hf : dN ∘ₗ f = f ∘ₗ dM) :
    dP ∘ₗ (g ∘ₗ f) = (g ∘ₗ f) ∘ₗ dM := by
  rw [← comp_assoc, hg, comp_assoc, hf, comp_assoc]

/-- Precomposition with a retraction {lean}`p` of a section {lean}`i` is a section of precomposition
with {lean}`i`: {lean}`lcomp R N i ∘ₗ lcomp R N p = id`. -/
theorem lcomp_comp_lcomp_eq_id {R M N F : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid F] [Module R F] {i : M →ₗ[R] F}
    {p : F →ₗ[R] M} (hpi : p ∘ₗ i = .id) : lcomp R N i ∘ₗ lcomp R N p = .id := by
  ext x : 1
  simp [lcomp_apply', comp_assoc, hpi]

/-- The powers of precomposition by an endomorphism {lean}`T` are the precompositions by the powers
of {lean}`T`. -/
theorem lcomp_pow {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (S D : Type*)
    [Semiring S] [AddCommMonoid D] [Module R D] [Module S D] [SMulCommClass R S D]
    (T : Module.End R M) (n : ℕ) : lcomp S D T ^ n = lcomp S D (T ^ n) := by
  induction n with
  | zero => ext; simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ']
    ext
    simp

section Subtype

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (S D : Type*) [Semiring S] [AddCommMonoid D] [Module R D] [Module S D]
  [SMulCommClass R S D]

/-- A linear map lies in the kernel of precomposition by the inclusion of a submodule {lean}`P`
exactly when it vanishes on {lean}`P`. -/
theorem mem_ker_lcomp_subtype {P : Submodule R M} {g : M →ₗ[R] D} :
    g ∈ ker (lcomp S D P.subtype) ↔ ∀ x ∈ P, g x = 0 := by
  simp only [mem_ker, lcomp_apply', LinearMap.ext_iff, comp_apply, Submodule.subtype_apply,
    LinearMap.zero_apply, Subtype.forall]

/-- A linear map vanishing on a submodule {lean}`P` containing the range of {lean}`f` is killed by
precomposition by {lean}`f`. -/
theorem ker_lcomp_subtype_le_ker_lcomp {P : Submodule R M} {f : N →ₗ[R] M} (hf : range f ≤ P) :
    ker (lcomp S D P.subtype) ≤ ker (lcomp S D f) := by
  intro g hg
  rw [mem_ker, lcomp_apply']
  ext x
  rw [comp_apply, LinearMap.zero_apply]
  exact (mem_ker_lcomp_subtype S D).1 hg _ (hf (mem_range_self _ x))

end Subtype

/-- Commuting squares $`f' \circ e_1 = e_2 \circ f` and $`g' \circ e_1' = e_2' \circ g` of linear
maps give the commuting square
$`(f' \times g') \circ (e_1 \times e_1') = (e_2 \times e_2') \circ (f \times g)` of their products.
-/
theorem prodMap_comp_prodCongr_eq_of_comp_eq {M' N' P P' Q Q' : Type*} [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N'] [Module R N'] [AddCommMonoid P] [Module R P]
    [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q] [Module R Q] [AddCommMonoid Q']
    [Module R Q'] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {f' : P →ₗ[R] Q} {g' : P' →ₗ[R] Q'}
    {e₁ : M ≃ₗ[R] P} {e₂ : N ≃ₗ[R] Q} {e₁' : M' ≃ₗ[R] P'} {e₂' : N' ≃ₗ[R] Q'}
    (hf : f' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (hg : g' ∘ₗ e₁'.toLinearMap = e₂'.toLinearMap ∘ₗ g) :
    f'.prodMap g' ∘ₗ (e₁.prodCongr e₁').toLinearMap =
      (e₂.prodCongr e₂').toLinearMap ∘ₗ f.prodMap g := by
  rw [LinearEquiv.coe_prodCongr, LinearEquiv.coe_prodCongr, prodMap_comp, prodMap_comp, hf, hg]

/-- Negation of source and target commutes with a linear map: $`f \circ (-1) = (-1) \circ f`. -/
theorem comp_neg_eq_neg_comp {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    f ∘ₗ (LinearEquiv.neg R).toLinearMap = (LinearEquiv.neg R).toLinearMap ∘ₗ f := by
  ext
  simp

/-- Multiplication by a scalar commutes with every linear endomorphism:
$`r \cdot d m = d (r \cdot m)`. -/
theorem lsmul_comp_comm {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (d : M →ₗ[R] M) (r : R) : lsmul R M r ∘ₗ d = d ∘ₗ lsmul R M r :=
  ext fun m ↦ by simp

section Ring

variable {R E F Y : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup Y] [Module R Y]

/-- A composite $`P \circ L` is bijective exactly when {lean}`L` is injective, {lean}`P` is onto,
and the kernel of {lean}`P` is complementary to the range of {lean}`L`. -/
theorem bijective_comp_iff {L : E →ₗ[R] F} {P : F →ₗ[R] Y} :
    Function.Bijective (P ∘ₗ L) ↔
      Function.Injective L ∧ IsCompl (range L) (ker P) ∧ Function.Surjective P := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ hinj (by simp [hxy]), ⟨?_, ?_⟩, fun y ↦ ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨x, rfl⟩ hx
      rw [mem_ker] at hx
      rw [hinj (show (P ∘ₗ L) x = (P ∘ₗ L) 0 by simpa using hx), map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro f _
      obtain ⟨x, hx⟩ := hsurj (P f)
      refine Submodule.mem_sup.mpr ⟨L x, ⟨x, rfl⟩, f - L x, ?_, add_sub_cancel _ _⟩
      simpa [sub_eq_zero] using hx.symm
    · obtain ⟨x, hx⟩ := hsurj y
      exact ⟨L x, hx⟩
  · rintro ⟨hL, hc, hP⟩
    refine ⟨fun x y hxy ↦ hL ?_, fun y ↦ ?_⟩
    · have hmem : L (x - y) ∈ range L ⊓ ker P :=
        ⟨⟨x - y, rfl⟩, by simpa [mem_ker, sub_eq_zero] using hxy⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot, map_sub, sub_eq_zero] at hmem
      exact hmem
    · obtain ⟨f, rfl⟩ := hP y
      have hf : f ∈ range L ⊔ ker P := hc.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hf
      exact ⟨x, by simp [mem_ker.mp hw]⟩

/-- A linear map {lean}`f` with a linear left inverse {lean}`g` splits its codomain: the range of
{lean}`f` and the kernel of {lean}`g` are complementary. -/
theorem isCompl_range_ker_of_leftInverse {f : E →ₗ[R] F} {g : F →ₗ[R] E}
    (h : Function.LeftInverse g f) : IsCompl (range f) (ker g) :=
  (bijective_comp_iff.1 (by rw [coe_comp, h.id]; exact Function.bijective_id)).2.1

/-- For complementary submodules {lean}`K` and {lean}`I` of {lean}`E`, the linear maps out of
{lean}`E` vanishing on {lean}`I` and those vanishing on {lean}`K` are complementary: every linear
map out of {lean}`E` is uniquely the sum of one of each. -/
theorem isCompl_ker_lcomp_subtype (S D : Type*) [Semiring S] [AddCommMonoid D] [Module R D]
    [Module S D] [SMulCommClass R S D] {K I : Submodule R E} (hKI : IsCompl K I) :
    IsCompl (ker (lcomp S D I.subtype)) (ker (lcomp S D K.subtype)) := by
  refine ⟨Submodule.disjoint_def.2 fun g hgI hgK ↦ ext fun x ↦ ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun g ↦
      ⟨g ∘ₗ K.projection I hKI, g ∘ₗ I.projection K hKI.symm, ?_, ?_, ?_⟩⟩
  · obtain ⟨k, i, hk, hi, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hKI.codisjoint x
    rw [map_add, (mem_ker_lcomp_subtype S D).1 hgK k hk, (mem_ker_lcomp_subtype S D).1 hgI i hi,
      add_zero, LinearMap.zero_apply]
  · refine (mem_ker_lcomp_subtype S D).2 fun x hx ↦ ?_
    rw [comp_apply, Submodule.projection_apply_of_mem_right hKI hx, map_zero]
  · refine (mem_ker_lcomp_subtype S D).2 fun x hx ↦ ?_
    rw [comp_apply, Submodule.projection_apply_of_mem_right hKI.symm hx, map_zero]
  · ext x
    rw [LinearMap.add_apply, comp_apply, comp_apply, ← map_add,
      Submodule.projection_add_projection_eq_self]

end Ring

end LinearMap

/-! ### Composites of initial segments of chains of linear maps -/

namespace LinearMap

variable {R : Type*} [Semiring R] {M : ℕ → Type*}
  [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]

/-- For a chain of linear maps {lean}`L j : M j →ₗ[R] M (j + 1)`, the composite
$`L(j - 1) \circ \cdots \circ L(0)`, an $`R`-linear map from $`M(0)` to $`M(j)`; the identity for
$`j = 0`. -/
def compUpTo (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => id
  | j + 1 => L j ∘ₗ compUpTo L j

/-- The $`0`-step composite of a chain of linear maps is the identity. -/
@[simp]
theorem compUpTo_zero (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) :
    compUpTo L 0 = id := by
  rw [compUpTo]

/-- Extending a chain composite by one step composes on the left with {lean}`L j`. -/
@[simp]
theorem compUpTo_succ (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (j : ℕ) :
    compUpTo L (j + 1) = L j ∘ₗ compUpTo L j := by
  rw [compUpTo]

/-- Applying {lean}`compUpTo L 0` to {lean}`x` returns {lean}`x`. -/
theorem compUpTo_zero_apply (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (x : M 0) :
    compUpTo L 0 x = x := by
  rw [compUpTo_zero, id_apply]

/-- Applying {lean}`compUpTo L (j + 1)` to {lean}`x` applies {lean}`L j` to {lean}`compUpTo L j x`.
-/
theorem compUpTo_succ_apply (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) (j : ℕ) (x : M 0) :
    compUpTo L (j + 1) x = L j (compUpTo L j x) := by
  rw [compUpTo_succ, comp_apply]

/-- The composite through stage {lean}`n` depends only on the maps at stages $`j < n`. -/
theorem compUpTo_congr {L L' : ∀ j, M j →ₗ[R] M (j + 1)} {n : ℕ}
    (h : ∀ j < n, L j = L' j) : compUpTo L n = compUpTo L' n := by
  induction n with
  | zero => simp only [compUpTo_zero]
  | succ n ih =>
    rw [compUpTo_succ, compUpTo_succ, h n n.lt_succ_self,
      ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

end LinearMap
