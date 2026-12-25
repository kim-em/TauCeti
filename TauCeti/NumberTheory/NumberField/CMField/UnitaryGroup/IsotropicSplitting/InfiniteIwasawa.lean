/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Iwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact.Witt
import TauCeti.Order.Preorder.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa decomposition of the infinite adelic unitary group

Let $`E` be a CM field, $`E_{\infty}` its infinite adeles, $`s` a sign vector and
$`G_{\infty}(s) = U(\operatorname{diag}(s))(E_{\infty})` the infinite adelic unitary group
({name}`TauCeti.infiniteAdelicUnitaryGroup`), with infinite compact factor
$`K_{\infty}(s) = U(n) \cap U(\operatorname{diag}(s))`
({name}`TauCeti.infiniteAdelicUnitaryGroup.maxCompact`). Let $`S` be an isotropic splitting
({name}`TauCeti.IsotropicSplitting`) of $`\operatorname{diag}(s)` over $`E_{\infty}` along $`p`,
with isotropic frame $`k` and core Gram matrix $`A_0`. This file proves the archimedean component of
the Iwasawa decomposition $`G = P K_{\max}`: for every ranking $`\operatorname{wt}` of the frame by
a preorder and every $`g \in G_{\infty}(s)` there is $`\kappa \in K_{\infty}(s)` such that
$`g \kappa k = k b` with $`b \in \operatorname{GL}_p(E_{\infty})` block upper triangular for
$`\operatorname{wt}`. Given moreover a unit $`j` of $`E_{\infty}` with {forward_lean}`star j = -j`,
$`g \kappa = n(c, z) m(b, g_0)` is a unipotent element times the Levi element $`m(b, g_0)`, whose
components are the same $`b` and some $`g_0` in the unitary group of the core form $`A_0`. The
finite component is
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FiniteIwasawa")}`TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`.

## Main results

* {forward (full := TauCeti.IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul)}`IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`:
  the Iwasawa decomposition at the infinite places, $`g \kappa k = k b` with
  $`\kappa \in K_{\infty}(s)` and $`b` block triangular.
* {forward (full := TauCeti.IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi)}`IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi`:
  for a unit $`j` with {forward_lean}`star j = -j`, the same with $`g \kappa = n(c, z) m(b, g_0)`,
  where $`b` is block triangular for $`\operatorname{wt}` and $`g_0` lies in the unitary group of
  $`A_0`.

## Method

The first statement is the abstract Witt-to-Iwasawa factorization
{name}`TauCeti.IsotropicSplitting.exists_mul_mul_k_eq_k_mul_of_witt`, with the orthonormal frames as
distinguished class and the block triangular group of a ranking $`r : p \to \mathbb{N}` that
strictly increases along $`\operatorname{wt}` ({name}`TauCeti.exists_injective_nat_lt_of_apply_lt`);
triangularity for $`r` implies it for $`\operatorname{wt}`. A left invertible frame over
$`E_{\infty}` is made orthonormal by a block triangular change of basis
({name}`TauCeti.exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one`, block
triangular Gram–Schmidt at each infinite place), and two orthonormal isotropic frames have the same
Gram matrices for $`1` and for $`\operatorname{diag}(s)`, so $`K_{\infty}(s)` carries one to the
other by Witt's theorem ({name}`TauCeti.infiniteAdelicUnitaryGroup.exists_mem_maxCompact_mul_eq`).
The second is then the Levi decomposition
{name}`TauCeti.IsotropicSplitting.exists_eq_unipotent_mul_levi`.

## Provenance

The infinite component of the source's lemma that the maximal compact subgroup acts transitively on
frames and the source's Iwasawa decomposition theorem for splittings in
[src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), where it is applied at each infinite place with the source's lemma making a
frame orthonormal by a triangular change of basis. Here the infinite places are treated together
over $`E_{\infty}`, for any isotropic splitting of $`\operatorname{diag}(s)`.

## References

* J. Tits, _Reductive groups over local fields_, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.

[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix NumberField

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  {ι n₀ p α : Type*} [Fintype ι] [DecidableEq ι] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] [Preorder α] {s : ι → ℤˣ} {A₀ : Matrix n₀ n₀ (InfiniteAdeleRing E)}

/-- *The Iwasawa decomposition at the infinite places.* Let {lean}`S` be an isotropic splitting of
{forward_lean}`diag s` over $`E_{\infty}` with isotropic frame {name}`k`. For every ranking
{lean}`wt` of the frame by a preorder and every $`g \in G_{\infty}(s)` there is
$`\kappa \in K_{\infty}(s)` such that $`g \kappa k = k b` for some
$`b \in \operatorname{GL}_p(E_{\infty})` block upper triangular for {lean}`wt`. -/
theorem exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul
    (S : IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) A₀ p)
    (wt : p → α) (g : infiniteAdelicUnitaryGroup E s) :
    ∃ κ ∈ infiniteAdelicUnitaryGroup.maxCompact E s,
      ∃ b : GL p (InfiniteAdeleRing E), (b : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
        (((g * κ : infiniteAdelicUnitaryGroup E s) : GL ι (InfiniteAdeleRing E)) :
          Matrix ι ι (InfiniteAdeleRing E)) * S.k =
            S.k * (b : Matrix p p (InfiniteAdeleRing E)) := by
  -- The distinguished frames are the orthonormal ones, the compact set is `K_∞(s)`, and `b` is
  -- block triangular for a refinement `r : p → ℕ` of `wt`.
  obtain ⟨r, -, hr⟩ := exists_injective_nat_lt_of_apply_lt wt
  obtain ⟨κ, hκ, b, hb, h⟩ := S.exists_mul_mul_k_eq_k_mul_of_witt (P := fun X ↦ Xᴴ * X = 1)
    (C := (infiniteAdelicUnitaryGroup.maxCompact E s : Set (infiniteAdelicUnitaryGroup E s)))
    (B := blockTriangularGroup (InfiniteAdeleRing E) r) g
    (fun ⟨_, hL⟩ ↦
      let ⟨b, hb, hX⟩ := exists_blockTriangular_infiniteAdeleRing_conjTranspose_mul_self_eq_one r hL
      ⟨b, mem_blockTriangularGroup_iff.mpr hb, hX⟩)
    (fun hX hY hX₀ hY₀ ↦ infiniteAdelicUnitaryGroup.exists_mem_maxCompact_mul_eq
      (hX.trans hY.symm) (hX₀.trans hY₀.symm))
  exact ⟨κ, hκ, b, fun _ _ hij ↦ mem_blockTriangularGroup_iff.mp hb (hr _ _ hij), h⟩

/-- *The Iwasawa decomposition at the infinite places, with the Levi decomposition.* Under the
hypotheses of {name}`exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`, for a
unit {lean}`j` of $`E_{\infty}` with {lean}`star j = -j`, every $`g \in G_{\infty}(s)` has a right
translate $`g \kappa`, $`\kappa \in K_{\infty}(s)`, that is the product $`n(c, z) m(b, g_0)` of a
unipotent element and the Levi element of some $`b \in \operatorname{GL}_p(E_{\infty})` block upper
triangular for {lean}`wt` and some $`g_0` in the unitary group of the core. -/
theorem exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi
    (S : IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) A₀ p)
    {j : (InfiniteAdeleRing E)ˣ} (hj : star (j : InfiniteAdeleRing E) = -j) (wt : p → α)
    (g : infiniteAdelicUnitaryGroup E s) :
    ∃ κ ∈ infiniteAdelicUnitaryGroup.maxCompact E s,
      ∃ b : GL p (InfiniteAdeleRing E), (b : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
        ∃ (c : Matrix n₀ p (InfiniteAdeleRing E)) (z : Matrix p p (InfiniteAdeleRing E))
          (g₀ : unitaryGroupOf A₀),
          g * κ = S.unipotent hj c z * S.levi (b, g₀) := by
  obtain ⟨κ, hκ, b, hb, h⟩ :=
    S.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul wt g
  obtain ⟨c, z, ⟨b', g₀⟩, hx, hb', -⟩ := S.exists_eq_unipotent_mul_levi hj (g * κ) h
  obtain rfl : b' = b := Units.ext hb'
  exact ⟨κ, hκ, b', hb, c, z, g₀, hx⟩

end TauCeti.IsotropicSplitting
