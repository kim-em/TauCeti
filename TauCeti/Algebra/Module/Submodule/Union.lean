/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.CosetCover
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Nakayama
import scripts.DocRoles

set_option doc.verso true

/-!
# Avoiding finite families of submodules

A vector space over an infinite field is not a finite union of proper subspaces
({name}`Submodule.exists_forall_notMem_of_forall_ne_top`). This file proves the same for any module
over a local ring whose residue field is infinite, and, over any commutative ring, for proper
submodules each containing $`\mathfrak{m} M` for a maximal ideal $`\mathfrak{m}` with infinite
residue field. This is the general-position input for choosing elements of a module that avoid
finitely many proper submodules at once, for instance elements whose images form bases of finitely
many fibres simultaneously.

The file also shows that the range of a spanning additive map into a characteristic-zero vector
space contains a vector outside finitely many proper subspaces, by B. H. Neumann's coset-cover
lemma. This supplies directions in an integral lattice transverse to finitely many cells.

Over an infinite field $`k`, finitely many families $`a : \sigma \to M` in a $`k`-module, with
$`\sigma` finite, are separated by one linear combination $`a \mapsto \sum_{i} c(i) \cdot a(i)` of
their coordinates: for each pair $`a \ne b` the coefficient vectors $`c` with
$`\sum_{i} c(i) \cdot (a(i) - b(i)) = 0` form a proper subspace of $`\sigma \to k`. For points of
$`K^{\sigma}`, with $`K` a field extension of $`k`, this is the linear form in the coordinates that
separates finitely many points.

Over any commutative ring, one element avoids finitely many proper submodules $`p_i` each containing
$`\mathfrak{m}_i M` for a maximal ideal $`\mathfrak{m}_i` with infinite residue field. The $`p_i`
with a given $`\mathfrak{m}_i = \mathfrak{m}` become proper subspaces of the vector space
$`M / \mathfrak{m} M` over $`R / \mathfrak{m}`, which some element avoids, and the Chinese remainder
theorem glues elements chosen for the finitely many $`\mathfrak{m}` into one, congruent to each
modulo $`\mathfrak{m} M`.

The local-ring proof reduces to the field case. Pick $`y_i \notin p_i` and let $`L` be the finitely
generated submodule they span. By Nakayama's lemma, each $`p_i \cap L + \mathfrak{m} L` is still a
proper submodule of $`L`, so its image in the vector space $`L / \mathfrak{m} L` over the residue
field is a proper subspace. An element of $`L` whose image avoids these finitely many subspaces
avoids every $`p_i`.

## Main results

* {forward}`Submodule.exists_forall_notMem_of_forall_ne_top_of_isLocalRing`: over a local ring with
  infinite residue field, a module is not the union of finitely many proper submodules.
* {forward}`Submodule.exists_forall_notMem_of_smul_top_le`: an element avoids finitely many proper
  submodules $`p_i` as soon as each $`p_i` contains $`\mathfrak{m}_i M` for a maximal ideal
  $`\mathfrak{m}_i` with infinite residue field.
* {forward}`AddMonoidHom.exists_forall_apply_notMem_of_span_eq_top`: an additive subgroup spanning a
  vector space in characteristic zero contains one vector outside a finite family of proper
  subspaces. This supplies a transverse direction in an integral lattice.
* {forward}`Set.Finite.exists_injOn_sum_smul`: over an infinite field, a linear combination of the
  coordinates is injective on a given finite set of families $`\sigma \to M`.

The specialization {forward}`AddMonoidHom.exists_forall_apply_notMem_of_span_eq_top` of B. H.
Neumann's coset-cover lemma is adapted from [Mei/Algebra/Module/Submodule/Union.lean][Union] in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
[9cf969cdee9748087aae45dbf4888a130890655c][Mei-9cf969c] (Apache 2.0). Original author and copyright:
Codex and Mei contributors, respectively.

[Union]: https://github.com/yuma-mizuno-lean/Mei/blob/9cf969cdee9748087aae45dbf4888a130890655c/Mei/Algebra/Module/Submodule/Union.lean
[Mei-9cf969c]: https://github.com/yuma-mizuno-lean/Mei/tree/9cf969cdee9748087aae45dbf4888a130890655c
-/

public section

open IsLocalRing

namespace Submodule

variable {ι R M : Type*} [CommRing R] [IsLocalRing R] [Infinite (ResidueField R)]
  [AddCommGroup M] [Module R M] [Finite ι]

/-- *A module over a local ring with infinite residue field is not a finite union of proper
submodules.* If $`p_i` are finitely many proper submodules of {lean}`M`, some element of {lean}`M`
lies in none of them. -/
theorem exists_forall_notMem_of_forall_ne_top_of_isLocalRing (p : ι → Submodule R M)
    (h : ∀ i, p i ≠ ⊤) : ∃ x, ∀ i, x ∉ p i := by
  -- the finitely generated submodule `L` spanned by chosen elements `yᵢ ∉ pᵢ`
  choose y hy using fun i ↦ (exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (h i)))
  set L := span R (Set.range y)
  have hL : (⊤ : Submodule R L).FG := by
    have : Module.Finite R L := Module.Finite.span_of_finite R (Set.finite_range y)
    exact Module.finite_def.mp this
  -- the image of `pᵢ ∩ L` in the vector space `L / 𝔪 L` over the residue field
  set I := maximalIdeal R
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  set N := I • (⊤ : Submodule R L)
  have : Infinite (R ⧸ I) := ‹Infinite (ResidueField R)›
  let q (i : ι) : Submodule (R ⧸ I) (L ⧸ N) := span (R ⧸ I) (N.mkQ '' (p i).comap L.subtype)
  have hq (i : ι) : q i ≠ ⊤ := by
    intro hqi
    -- otherwise `pᵢ ∩ L + 𝔪 L = L`, so `yᵢ ∈ pᵢ` by Nakayama's lemma
    have hspan : (q i).restrictScalars R = span R (N.mkQ '' (p i).comap L.subtype) :=
      restrictScalars_span R (R ⧸ I) Ideal.Quotient.mk_surjective _
    rw [hqi, restrictScalars_top, span_image, span_eq] at hspan
    have hle : ⊤ ≤ (p i).comap L.subtype ⊔ I • ⊤ := by
      rw [sup_comm, ← comap_map_mkQ, ← hspan, comap_top]
    have hjac : I ≤ Ring.jacobson R := (ringJacobson_eq_maximalIdeal R).ge
    exact (hy i).2 (Submodule.le_of_le_smul_of_le_jacobson hL hjac hle
      (mem_top : (⟨y i, subset_span ⟨i, rfl⟩⟩ : L) ∈ ⊤))
  obtain ⟨x, hx⟩ := exists_forall_notMem_of_forall_ne_top q hq
  obtain ⟨x, rfl⟩ := N.mkQ_surjective x
  exact ⟨x, fun i hxi ↦ hx i (subset_span ⟨x, hxi, rfl⟩)⟩

end Submodule

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

/-- *Avoiding finitely many submodules containing $`\mathfrak{m} M`.* Let $`p_i` be finitely many
proper submodules of {lean}`M`, each containing $`I_i \cdot M` for a maximal ideal $`I_i` with
infinite residue field. Then some element of {lean}`M` lies in none of them. No finiteness is asked
of {lean}`M`, nor of the set of maximal ideals of {lean}`R`. -/
theorem exists_forall_notMem_of_smul_top_le (p : ι → Submodule R M) (I : ι → Ideal R)
    [∀ i, (I i).IsMaximal] [∀ i, Infinite (R ⧸ I i)] (hI : ∀ i, I i • (⊤ : Submodule R M) ≤ p i)
    (hp : ∀ i, p i ≠ ⊤) : ∃ x, ∀ i, x ∉ p i := by
  classical
  -- for each `j`, an element avoiding the `pᵢ` with `Iᵢ = Iⱼ`, from the vector space `M / Iⱼ M`
  have hy (j : ι) : ∃ y : M, ∀ i, I i = I j → y ∉ p i := by
    let _ : Field (R ⧸ I j) := Ideal.Quotient.field (I j)
    set N := I j • (⊤ : Submodule R M)
    let q (i : {i // I i = I j}) : Submodule (R ⧸ I j) (M ⧸ N) := span (R ⧸ I j) (N.mkQ '' p i)
    have hq (i : {i // I i = I j}) : q i ≠ ⊤ := by
      intro hqi
      -- otherwise the image of `pᵢ` in `M / Iⱼ M` is everything, and `pᵢ` contains `Iⱼ M`
      have hspan : (q i).restrictScalars R = span R (N.mkQ '' p i) :=
        restrictScalars_span R (R ⧸ I j) Ideal.Quotient.mk_surjective _
      rw [hqi, restrictScalars_top, span_image, span_eq] at hspan
      have hN : N ≤ p i := by
        have := hI i
        rwa [i.property] at this
      refine hp i (eq_top_iff.2 fun x _ ↦ ?_)
      obtain ⟨y, hy, hyx⟩ := mem_map.1 (hspan ▸ mem_top : N.mkQ x ∈ (p i).map N.mkQ)
      have hxy : y - x ∈ N := (Submodule.Quotient.eq N).1 hyx
      simpa using sub_mem hy (hN hxy)
    obtain ⟨y, hy⟩ := exists_forall_notMem_of_forall_ne_top q hq
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    exact ⟨y, fun i hi hyi ↦ hy ⟨i, hi⟩ (subset_span ⟨y, hyi, rfl⟩)⟩
  choose y hy using hy
  -- glue the `y j` along the distinct ideals of the family by the Chinese remainder theorem
  have hcop : Pairwise (Function.onFun IsCoprime fun J : Set.range I ↦ (J : Ideal R)) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hij
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hij (Subtype.ext h)
  have : Fintype (Set.range I) := Fintype.ofFinite _
  choose e he using fun J : Set.range I ↦ Ideal.exists_forall_sub_mem_ideal hcop (Pi.single J 1)
  refine ⟨∑ J : Set.range I, e J • y J.property.choose, fun i hi ↦ ?_⟩
  set J : Set.range I := ⟨I i, i, rfl⟩
  -- the glued element is congruent to `y` of a representative of `Iᵢ` modulo `Iᵢ M`
  have hsub : ∑ J' : Set.range I, e J' • y J'.property.choose - y J.property.choose ∈
      I i • (⊤ : Submodule R M) := by
    have hsum : ∑ J' : Set.range I, e J' • y J'.property.choose - y J.property.choose =
        ∑ J' : Set.range I, (e J' - Pi.single (M := fun _ ↦ R) J' 1 J) • y J'.property.choose := by
      simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]
    rw [hsum]
    exact sum_mem fun J' _ ↦ smul_mem_smul (he J' J) mem_top
  refine hy J.property.choose i J.property.choose_spec.symm ?_
  simpa using sub_mem hi (hI i hsub)

end Submodule

noncomputable section

namespace AddMonoidHom

variable {N K V ι : Type*} [AddCommGroup N] [DivisionRing K] [CharZero K]
  [AddCommGroup V] [Module K V]

/-- A spanning additive subgroup of a vector space in characteristic zero contains
a vector outside any finite family of proper subspaces. The additive homomorphism
need not be injective, and the vector space need not be finite-dimensional. -/
theorem exists_forall_apply_notMem_of_span_eq_top (i : N →+ V)
    (hi : Submodule.span K (Set.range i) = ⊤) [Finite ι]
    (p : ι → Submodule K V) (hp : ∀ j, p j ≠ ⊤) :
    ∃ n : N, ∀ j, i n ∉ p j := by
  classical
  let := Fintype.ofFinite ι
  let q (j : ι) : Submodule ℤ N :=
    ((p j).restrictScalars ℤ).comap i.toIntLinearMap
  by_contra! hcover
  have hq : ⋃ j ∈ Finset.univ, (q j : Set N) = Set.univ := by
    ext n
    simpa [q] using hcover n
  obtain ⟨j, _, hj⟩ := Submodule.exists_finiteIndex_of_cover hq
  apply hp j
  apply top_unique
  rw [← hi, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  obtain ⟨a, ha, _, han⟩ :=
    (q j).toAddSubgroup.exists_nsmul_mem_of_index_ne_zero hj.index_ne_zero n
  have ham : (a : K) • i n ∈ p j := by
    simpa only [q, AddSubgroup.mem_carrier, Submodule.mem_toAddSubgroup,
      Submodule.mem_comap, Submodule.restrictScalars_mem,
      AddMonoidHom.coe_toIntLinearMap, map_nsmul, Nat.cast_smul_eq_nsmul] using han
  exact ((p j).smul_mem_iff (Nat.cast_ne_zero.mpr ha.ne')).mp ham

end AddMonoidHom

end

namespace Set.Finite

variable {σ k M : Type*} [Fintype σ] [Field k] [Infinite k] [AddCommGroup M] [Module k M]

/-- Over an infinite field {lean}`k`, finitely many families $`a : \sigma \to M` in a
{lean}`k`-module, with {lean}`σ` finite, are separated by a single linear combination
$`a \mapsto \sum_{i} c(i) \cdot a(i)` of their coordinates. -/
theorem exists_injOn_sum_smul {S : Set (σ → M)} (hS : S.Finite) :
    ∃ c : σ → k, S.InjOn fun a ↦ ∑ i, c i • a i := by
  classical
  have : Finite S := hS.to_subtype
  -- The coefficient vectors that fail to separate the pair `p`.
  let L : {p : S × S // p.1 ≠ p.2} → (σ → k) →ₗ[k] M := fun p ↦
    Fintype.linearCombination k (p.val.1 : σ → M) - Fintype.linearCombination k (p.val.2 : σ → M)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p ↦ LinearMap.ker (L p)) fun ⟨⟨a, b⟩, hab⟩ htop ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hab)
      have hmem : Pi.single i 1 ∈ LinearMap.ker (L ⟨⟨a, b⟩, hab⟩) := htop ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, L, LinearMap.sub_apply, sub_eq_zero,
        Fintype.linearCombination_apply_single, one_smul] at hmem
      exact hi hmem
  refine ⟨c, fun a ha b hb hab ↦ by_contra fun hne ↦ hc ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, by simpa⟩ ?_⟩
  simpa only [LinearMap.mem_ker, L, LinearMap.sub_apply, sub_eq_zero,
    Fintype.linearCombination_apply] using hab

end Set.Finite
