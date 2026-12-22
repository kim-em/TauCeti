/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Equalizer

import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Index of linear maps

This file extends Mathlib's algebraic {name}`LinearMap.index` API with its invariance under
composing with a linear equivalence or transporting along linear equivalences
({forward}`LinearMap.index_arrowCongr`), its additivity under binary products and finite
coordinatewise maps ({forward}`LinearMap.index_prodMap`, {forward}`LinearMap.index_piMap`) with
finite free kernels and cokernels, and its behaviour under restriction of scalars along a tower of
division rings $`K \to L`: the index gets multiplied by $`\operatorname{finrank}(K, L)`. For
instance, the realification of a complex-linear map has twice its complex index.

Transporting $`f` along linear equivalences $`e_1` and $`e_2` also maps its range by $`e_2` and
keeps the dimension of its cokernel ({name}`LinearEquiv.range_arrowCongr`,
{forward}`LinearMap.finrank_quotient_range_arrowCongr`), so solvability statements transfer between
operators conjugate through isomorphisms of their domains and codomains.

It also compares the kernels, cokernels and indices of two linear maps $`f : M \to N` and
$`f' : M' \to N'` related by injective maps $`i : M' \to M` and $`j : N' \to N` with
$`f(i(x)) = j(f'(x))`, when every $`x` with $`f(x)` in the image of $`j` lies in the image of $`i`
(and, for the cokernels and indices, $`\operatorname{range} f \sqcup \operatorname{range} j = \top`)
({forward}`LinearMap.kerEquivOfRegularity`, {forward}`LinearMap.cokerEquivOfRegularity`,
{forward}`LinearMap.index_eq_of_regularity`), and such squares compose: stacking a second one under
$`f'` gives a square with the regularity property for $`f`
({forward}`LinearMap.exists_comp_apply_eq_of_regularity`). This is the algebra behind the
independence of the kernel, cokernel and index of an elliptic operator $`H^{s+m} \to H^s` from the
Sobolev order $`s`, where $`f'` is the same operator $`H^{t+m} \to H^t` at a higher order $`t` and
the hypothesis is elliptic regularity.

Over a division ring, a linear map with finite-dimensional cokernel whose index is the dimension of
its kernel is surjective ({forward}`LinearMap.surjective_of_index_eq_finrank_ker`), the converse of
Mathlib's {name}`LinearMap.index_of_surjective`.

Finally, extending scalars from a field $`K` to a nontrivial commutative $`K`-algebra $`A` preserves
the dimensions of the kernel and the cokernel, and hence the index
({forward}`LinearMap.finrank_ker_baseChange`,
{forward}`LinearMap.finrank_quotient_range_baseChange`, {forward}`LinearMap.index_baseChange`). The
kernel of the base change of $`f` to $`A` ({name}`LinearMap.baseChange`) is $`A \otimes_{K} \ker f`
because $`A` is flat over the field $`K` ({name}`LinearMap.tensorKerEquiv`), and its cokernel is
$`A \otimes_{K} (N / \operatorname{range} f)` by right exactness
({name}`LinearMap.cokernelBaseChangeEquiv`). For $`K = \mathbb{R}` and $`A = \mathbb{C}` this says
that a real linear map and its complexification have the same index.

These lemmas are absent from {module}`Mathlib.Algebra.Module.LinearMap.Index` and support the
continuous-linear-map results in
{module -checked}`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index`.
-/

public section

namespace LinearMap

variable {R M N P : Type*} [Ring R]
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- Postcomposition with a linear equivalence leaves the index unchanged. -/
@[simp]
lemma index_equiv_comp (f : M →ₗ[R] N) (e : N ≃ₗ[R] P) :
    ((e : N →ₗ[R] P).comp f).index = f.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub]
  congr 1
  · rw [ker_comp_of_ker_eq_bot _ (ker_eq_bot.2 e.injective)]
  · rw [range_comp]
    exact_mod_cast (LinearEquiv.finrank_eq
      (Submodule.Quotient.equiv f.range (f.range.map (e : N →ₗ[R] P)) e rfl)).symm

/-- Precomposition with a linear equivalence leaves the index unchanged. -/
@[simp]
lemma index_comp_equiv (f : M →ₗ[R] N) (e : P ≃ₗ[R] M) :
    (f.comp (e : P →ₗ[R] M)).index = f.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub]
  congr 1
  · rw [ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  · rw [range_comp_of_range_eq_top _ (range_eq_top.2 e.surjective)]

/-- Transporting a linear map along linear equivalences of its domain and codomain leaves the
index unchanged. -/
@[simp]
lemma index_arrowCongr {S M₁ M₂ N₁ N₂ : Type*} [CommRing S] [AddCommGroup M₁] [Module S M₁]
    [AddCommGroup M₂] [Module S M₂] [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂]
    [Module S N₂] (e₁ : M₁ ≃ₗ[S] M₂) (e₂ : N₁ ≃ₗ[S] N₂) (f : M₁ →ₗ[S] N₁) :
    (e₁.arrowCongr e₂ f).index = f.index := by
  have h : e₁.arrowCongr e₂ f = (e₂ : N₁ →ₗ[S] N₂) ∘ₗ f ∘ₗ (e₁.symm : M₂ →ₗ[S] M₁) := by
    ext x
    simp
  rw [h, index_equiv_comp, index_comp_equiv]

/-- Transporting a linear map along linear equivalences of its domain and codomain leaves the
dimension of its cokernel unchanged. -/
theorem finrank_quotient_range_arrowCongr {S M₁ M₂ N₁ N₂ : Type*} [CommRing S]
    [AddCommGroup M₁] [Module S M₁] [AddCommGroup M₂] [Module S M₂] [AddCommGroup N₁]
    [Module S N₁] [AddCommGroup N₂] [Module S N₂] (e₁ : M₁ ≃ₗ[S] M₂) (e₂ : N₁ ≃ₗ[S] N₂)
    (f : M₁ →ₗ[S] N₁) :
    Module.finrank S (N₂ ⧸ range (e₁.arrowCongr e₂ f)) = Module.finrank S (N₁ ⧸ range f) :=
  (Submodule.Quotient.equiv _ _ e₂ (LinearEquiv.range_arrowCongr e₁ e₂ f).symm).finrank_eq.symm

/-- The index is additive under Cartesian products when the kernels and cokernels are finite
free modules. -/
@[simp]
lemma index_prodMap {Q : Type*} [AddCommGroup Q] [Module R Q] [StrongRankCondition R]
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q)
    [Module.Free R f.ker] [Module.Free R g.ker]
    [Module.Finite R f.ker] [Module.Finite R g.ker]
    [Module.Free R (N ⧸ f.range)] [Module.Free R (Q ⧸ g.range)]
    [Module.Finite R (N ⧸ f.range)] [Module.Finite R (Q ⧸ g.range)] :
    (f.prodMap g).index = f.index + g.index := by
  simp only [index_eq_finrank_sub, finrank_ker_prodMap, finrank_quotient_range_prodMap]
  omega

/-- The index is additive under finite coordinatewise maps when the kernels and cokernels are
finite free modules. -/
@[simp]
lemma index_piMap {ι : Type*} [Fintype ι] {φ ψ : ι → Type*} [∀ i, AddCommGroup (φ i)]
    [∀ i, Module R (φ i)] [∀ i, AddCommGroup (ψ i)] [∀ i, Module R (ψ i)] [StrongRankCondition R]
    (f : ∀ i, φ i →ₗ[R] ψ i) [∀ i, Module.Free R (f i).ker] [∀ i, Module.Finite R (f i).ker]
    [∀ i, Module.Free R (ψ i ⧸ (f i).range)] [∀ i, Module.Finite R (ψ i ⧸ (f i).range)] :
    (piMap f).index = ∑ i, (f i).index := by
  simp only [index_eq_finrank_sub, finrank_ker_piMap, finrank_quotient_range_piMap, Nat.cast_sum,
    Finset.sum_sub_distrib]

section Regularity

/-! ## Commutative squares with a regularity property

Let $`f : M \to N` and $`f' : M' \to N'` be linear maps intertwined by injective linear maps
$`i : M' \to M` and $`j : N' \to N`, so that $`f(i(x)) = j(f'(x))`. Think of $`f'` as the
restriction of $`f` to subspaces of more regular elements. The square has the _regularity property_
when every $`x` with $`f(x)` in the image of $`j` is itself in the image of $`i`. Then $`i`
identifies the kernels of $`f'` and $`f`, and $`j` embeds the cokernel of $`f'` into that of $`f`,
onto it as soon as $`\operatorname{range} f \sqcup \operatorname{range} j = \top`. -/

variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {f' : M' →ₗ[R] N'} {i : M' →ₗ[R] M} {j : N' →ₗ[R] N}

/-- If {lean}`f (i x) = j (f' x)` for all {lean}`x`, then {lean}`i` maps the kernel of {lean}`f'`
into the kernel of {lean}`f`. -/
theorem ker_le_comap_ker_of_apply_eq (hcomm : ∀ x, f (i x) = j (f' x)) :
    ker f' ≤ (ker f).comap i := fun x hx ↦ by
  simp_all [hcomm x]

/-- If $`f(i(x)) = j(f'(x))` for all {lean}`x`, then {lean}`j` maps the range of {lean}`f'` into the
range of {lean}`f`. -/
theorem range_le_comap_range_of_apply_eq (hcomm : ∀ x, f (i x) = j (f' x)) :
    range f' ≤ (range f).comap j := by
  rintro _ ⟨x, rfl⟩
  exact ⟨i x, hcomm x⟩

/-- In a commutative square with the regularity property and {lean}`j` injective, every element of
the kernel of {lean}`f` comes from the kernel of {lean}`f'`. -/
theorem map_ker_eq_ker_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) :
    (ker f').map i = ker f := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ker_le_comap_ker_of_apply_eq hcomm)) ?_
  intro x hx
  obtain ⟨x', rfl⟩ := hreg x 0 (by rw [map_zero, mem_ker.1 hx])
  exact ⟨x', hj (by rw [← hcomm, mem_ker.1 hx, map_zero]), rfl⟩

/-- In a commutative square with the regularity property and {lean}`j` injective, an element $`y`
lies in the range of {lean}`f'` exactly when $`j(y)` lies in the range of {lean}`f`. -/
theorem comap_range_eq_range_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) :
    (range f).comap j = range f' := by
  refine le_antisymm ?_ (range_le_comap_range_of_apply_eq hcomm)
  rintro y ⟨x, hx⟩
  obtain ⟨x', rfl⟩ := hreg x y hx
  exact ⟨x', hj (by rw [← hcomm, hx])⟩

/-- The linear equivalence between the kernels of {lean}`f'` and {lean}`f` induced by {lean}`i`, in
a commutative square with the regularity property and {lean}`i`, {lean}`j` injective. -/
noncomputable def kerEquivOfRegularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) : ker f' ≃ₗ[R] ker f :=
  (Submodule.equivMapOfInjective i hi (ker f')).trans
    (LinearEquiv.ofEq _ _ (map_ker_eq_ker_of_regularity hcomm hj hreg))

/-- The equivalence {name}`kerEquivOfRegularity` is given by {lean}`i`. -/
@[simp]
theorem coe_kerEquivOfRegularity_apply (hcomm : ∀ x, f (i x) = j (f' x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) (x : ker f') :
    (kerEquivOfRegularity hcomm hi hj hreg x : M) = i x :=
  (rfl)

/-- The linear equivalence between the cokernels of {lean}`f'` and {lean}`f` induced by {lean}`j`,
in a commutative square with the regularity property, {lean}`j` injective and
{lean}`range f ⊔ range j = ⊤`. -/
noncomputable def cokerEquivOfRegularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x)
    (hsup : range f ⊔ range j = ⊤) : (N' ⧸ range f') ≃ₗ[R] N ⧸ range f :=
  LinearEquiv.ofBijective ((range f').mapQ (range f) j (range_le_comap_range_of_apply_eq hcomm))
    ⟨by
      rw [← ker_eq_bot, Submodule.ker_mapQ, comap_range_eq_range_of_regularity hcomm hj hreg,
        Submodule.mkQ_map_self],
    range_eq_top.1 (by rw [Submodule.range_mapQ, Submodule.map_mkQ_eq_top, hsup])⟩

/-- The equivalence {name}`cokerEquivOfRegularity` is induced by {lean}`j`. -/
@[simp]
theorem cokerEquivOfRegularity_mk (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x)
    (hsup : range f ⊔ range j = ⊤) (y : N') :
    cokerEquivOfRegularity hcomm hj hreg hsup (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (j y) :=
  (rfl)

/-- *Invariance of the index under regularity.* In a commutative square $`f(i(x)) = j(f'(x))` with
{lean}`i`, {lean}`j` injective, the regularity property and {lean}`range f ⊔ range j = ⊤`, the maps
{lean}`f'` and {lean}`f` have the same index. -/
theorem index_eq_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hreg : ∀ x y, f x = j y → ∃ x', i x' = x) (hsup : range f ⊔ range j = ⊤) :
    f'.index = f.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    (kerEquivOfRegularity hcomm hi hj hreg).finrank_eq,
    (cokerEquivOfRegularity hcomm hj hreg hsup).finrank_eq]

end Regularity

section RegularityComp

variable {S M₁ N₁ M₂ N₂ M₃ N₃ : Type*} [Semiring S] [AddCommMonoid M₁] [Module S M₁]
  [AddCommMonoid N₁] [Module S N₁] [AddCommMonoid M₂] [Module S M₂] [AddCommMonoid N₂]
  [Module S N₂] [AddCommMonoid M₃] [Module S M₃] [AddCommMonoid N₃] [Module S N₃]
  {f : M₁ →ₗ[S] N₁} {f' : M₂ →ₗ[S] N₂} {i : M₂ →ₗ[S] M₁} {j : N₂ →ₗ[S] N₁}
  {i' : M₃ →ₗ[S] M₂} {j' : N₃ →ₗ[S] N₂}

/-- *Regularity squares compose.* If the squares $`f(i(x)) = j(f'(x))` and $`f'(i'(x)) = j'(f''(x))`
have the regularity property and {lean}`j` is injective, then the composite square
$`f ((i \circ i') x) = (j \circ j') (f'' x)` has the regularity property. Only the square of
{lean}`f` and {lean}`f'` needs to commute, so $`f''` does not appear. -/
theorem exists_comp_apply_eq_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x)
    (hreg' : ∀ x y, f' x = j' y → ∃ x', i' x' = x) :
    ∀ x y, f x = (j ∘ₗ j') y → ∃ x', (i ∘ₗ i') x' = x := by
  intro x y h
  obtain ⟨x₁, rfl⟩ := hreg x (j' y) h
  obtain ⟨x', rfl⟩ := hreg' x₁ y (hj ((hcomm x₁).symm.trans h))
  exact ⟨x', rfl⟩

end RegularityComp

section DivisionRing

open Module

variable {K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

/-- A linear map with finite-dimensional cokernel whose index is the dimension of its kernel is
surjective: the dimension of the cokernel is then $`0`. This is the converse of
{name}`LinearMap.index_of_surjective`. -/
lemma surjective_of_index_eq_finrank_ker (f : M →ₗ[K] N) [FiniteDimensional K (N ⧸ range f)]
    (hindex : f.index = finrank K (ker f)) : Function.Surjective f := by
  have hcoker : finrank K (N ⧸ range f) = 0 := by
    rw [index_eq_finrank_sub] at hindex
    omega
  exact range_eq_top.1 (Submodule.Quotient.subsingleton_iff.mp (finrank_zero_iff.mp hcoker))

end DivisionRing

section RestrictScalars

open Module

variable (K : Type*) {L M N : Type*} [DivisionRing K] [DivisionRing L] [Module K L]
  [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M]
  [AddCommGroup N] [Module K N] [Module L N] [IsScalarTower K L N]

/-- Restricting scalars along a tower of division rings $`K \to L` multiplies the index by
{lean}`finrank K L`. No finiteness hypothesis is needed: an infinite-dimensional kernel or cokernel
has {name}`finrank` zero over both {lean}`K` and {lean}`L`. -/
@[simp]
lemma index_restrictScalars (f : M →ₗ[L] N) :
    (f.restrictScalars K).index = finrank K L * f.index := by
  -- `(ker f).restrictScalars K` carries the `K`-module structure that `ker f` inherits from `M`.
  have hker : finrank K ((ker f).restrictScalars K) = finrank K L * finrank L (ker f) :=
    (finrank_mul_finrank K L (ker f)).symm
  rw [index_eq_finrank_sub, index_eq_finrank_sub, ker_restrictScalars, range_restrictScalars,
    (Submodule.Quotient.restrictScalarsEquiv K (range f)).finrank_eq, hker,
    ← finrank_mul_finrank K L (N ⧸ range f)]
  push_cast
  ring

end RestrictScalars

section BaseChange

open Module
open scoped TensorProduct

variable {K : Type*} (A : Type*) {M N : Type*} [Field K] [CommRing A] [Nontrivial A]
  [Algebra K A] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Extending scalars from a field preserves the dimension of the kernel: the kernel of
{lean}`f.baseChange A` is {lean}`A ⊗[K] ker f`. No finiteness hypothesis is needed: an
infinite-dimensional kernel has {name}`finrank` zero on both sides. -/
theorem finrank_ker_baseChange (f : M →ₗ[K] N) :
    finrank A (ker (f.baseChange A)) = finrank K (ker f) :=
  (tensorKerEquiv A A f).finrank_eq.symm.trans finrank_baseChange

/-- Extending scalars from a field preserves the dimension of the cokernel: the cokernel of
{lean}`f.baseChange A` is {lean}`A ⊗[K] (N ⧸ range f)`. No finiteness hypothesis is needed: an
infinite-dimensional cokernel has {name}`finrank` zero on both sides. -/
theorem finrank_quotient_range_baseChange (f : M →ₗ[K] N) :
    finrank A ((A ⊗[K] N) ⧸ range (f.baseChange A)) = finrank K (N ⧸ range f) :=
  (f.cokernelBaseChangeEquiv (S := A)).finrank_eq.symm.trans finrank_baseChange

/-- Extending scalars from a field to a nontrivial commutative algebra preserves the index. For
instance a real linear map and its complexification have the same index. -/
@[simp]
theorem index_baseChange (f : M →ₗ[K] N) : (f.baseChange A).index = f.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, finrank_ker_baseChange,
    finrank_quotient_range_baseChange]

end BaseChange

end LinearMap
