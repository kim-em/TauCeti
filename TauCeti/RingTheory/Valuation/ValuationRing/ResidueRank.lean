/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Flat.ResidueBasis

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue dimension of torsion-free modules over a valuation ring

Let $`V` be a valuation ring with residue field $`k` and fraction field $`K`, and let $`D` be a
torsion-free $`V`-module, for instance a $`V`-submodule of a $`K`-vector space. No finiteness is
assumed on $`D` and no noetherian or discreteness hypothesis on $`V`: the motivating example is the
tilt $`O_{C^\flat}` of the ring of integers of a complete algebraically closed nonarchimedean field,
whose maximal ideal is not finitely generated.

Torsion-free modules over a valuation ring are flat, so the residue dimension
$`\dim_k (k \otimes D)` is at most the rank of $`D`
({name}`Module.Flat.rank_baseChange_residueField_le`). For a $`V`-submodule $`E` of a $`K`-vector
space $`W` this says $`\dim_k (k \otimes E) \le \dim_K W`
({forward}`TauCeti.ValuationRing.rank_baseChange_residueField_le_rank`).

When $`D` has finite rank $`d` and the bound is attained, $`D` is free of rank $`d`, although it was
not assumed finitely generated
({forward}`TauCeti.ValuationRing.nonempty_basis_of_rank_le_of_le_rank_baseChange`). More precisely,
if $`x_1, \ldots, x_d \in D` have linearly independent residues in $`k \otimes D` and $`D` has rank
at most $`d`, then the $`x_i` form a basis of $`D`
({forward}`TauCeti.ValuationRing.basisOfLinearIndependentResidue`). Their independence holds over
any local ring for flat modules. To see that they span, let $`y \in D`. The submodule $`F` spanned
by $`y` and the $`x_i` is finitely generated and torsion-free, hence free, of rank at most $`d`. The
$`d` residues of the $`x_i` are linearly independent in $`k \otimes F`, which has dimension at most
$`d`, so they form a basis of it, and Nakayama's lemma shows that the $`x_i` span $`F`.

Finite rank is necessary: over a valuation ring $`V` that is not a field, $`K = \mathfrak{m} K` has
residue dimension $`0`, so the free module $`V^{\mathbb{N}}` and the non-free module
$`V^{\mathbb{N}} \times K` both have rank and residue dimension {forward_lean}`ℵ₀`. A torsion-free
module of rank $`d` with smaller residue dimension need not be finitely generated either: in rank
one, the ideal $`I = \{x \mid v(x) > \sqrt{2}\}` of a valuation ring with value group $`\mathbb{Q}`
satisfies $`\mathfrak{m} I = I`, so its residue dimension is $`0`.

These two facts are the lattice criteria behind Kedlaya's theorem that vector bundles on the
punctured spectrum of $`A_{\inf}` extend to finite free $`A_{\inf}`-modules.

## Main results

* {forward}`TauCeti.ValuationRing.basisOfLinearIndependentResidue`: elements of a torsion-free
  module of rank at most $`d` whose $`d` residues are linearly independent form a basis.
* {forward}`TauCeti.ValuationRing.nonempty_basis_of_rank_le_of_le_rank_baseChange`: a torsion-free
  module of rank at most $`d` and residue dimension at least $`d` is free of rank $`d`.
* {forward}`TauCeti.ValuationRing.rank_baseChange_residueField_le_rank`: a $`V`-submodule $`E` of a
  $`K`-vector space $`W` has $`\dim_k (k \otimes E) \le \dim_K W`.
* {forward}`TauCeti.ValuationRing.nonempty_basis_of_finrank_le_finrank_baseChange`: if moreover $`W`
  is finite-dimensional and $`\dim_k (k \otimes E) \ge \dim_K W`, then $`E` is free of rank
  $`\dim_K W`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  Lemmas 4.7 and 4.8.
-/

public section

open IsLocalRing Module TensorProduct

namespace TauCeti.ValuationRing

section TorsionFree

variable {V D : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [AddCommGroup D] [Module V D]
  [Module.IsTorsionFree V D]

/-- Over a valuation ring, finitely many elements $`x_i` of a torsion-free module {lean}`D` whose
residues in $`k \otimes D` are linearly independent span {lean}`D`, provided their number bounds the
rank of {lean}`D`. -/
theorem span_range_eq_top_of_linearIndependent_residue {ι : Type*} [Fintype ι] (x : ι → D)
    (hx : LinearIndependent (ResidueField V) (TensorProduct.mk V (ResidueField V) D 1 ∘ x))
    (hD : Module.rank V D ≤ Fintype.card ι) : Submodule.span V (Set.range x) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  -- The submodule `F` spanned by `y` and the `xᵢ` is finitely generated and torsion-free, hence
  -- free, and its rank is at most `#ι`.
  set F := Submodule.span V (insert y (Set.range x))
  have hFfg : F.FG := Submodule.fg_span ((Set.finite_range x).insert y)
  have : Module.Free V F := Submodule.free_of_fg_of_valuationRing hFfg
  have : Module.Finite V F := Module.Finite.iff_fg.2 hFfg
  have hrank : finrank V F ≤ Fintype.card ι := by
    have h := (Submodule.rank_le F).trans hD
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at h
  let x' : ι → F := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  -- The residues of the `xᵢ` in `k ⊗ F` are linearly independent, hence a basis by dimension.
  have hx' : LinearIndependent (ResidueField V) (TensorProduct.mk V (ResidueField V) F 1 ∘ x') := by
    refine LinearIndependent.of_comp (F.subtype.baseChange (ResidueField V)) ?_
    convert hx using 1
    ext i
    simp [x']
  have hcard : Fintype.card ι = finrank (ResidueField V) (ResidueField V ⊗[V] F) :=
    le_antisymm hx'.fintype_card_le_finrank (Module.finrank_baseChange.trans_le hrank)
  -- By Nakayama's lemma the `xᵢ` span `F`, which contains `y`.
  have hspan : Submodule.span V (Set.range x') = ⊤ :=
    span_eq_top_of_tmul_eq_basis x' (basisOfLinearIndependentOfCardEqFinrank' _ hx' hcard)
      fun i ↦ by simp
  have hy : (⟨y, Submodule.subset_span (Set.mem_insert y _)⟩ : F) ∈
      Submodule.span V (Set.range x') := hspan ▸ Submodule.mem_top
  simpa [Submodule.map_span, ← Set.range_comp, Function.comp_def, x'] using
    Submodule.mem_map_of_mem (f := F.subtype) hy

/-- *Residue-dimension criterion for a basis.* Over a valuation ring, finitely many elements
$`x : \iota \to D` of a torsion-free module {lean}`D` whose residues in $`k \otimes D` are linearly
independent form a basis of {lean}`D`, provided {lean}`D` has rank at most {lean}`Cardinal.mk ι`.
The module {lean}`D` is not assumed finitely generated. -/
noncomputable def basisOfLinearIndependentResidue {ι : Type*} [Fintype ι] (x : ι → D)
    (hx : LinearIndependent (ResidueField V) (TensorProduct.mk V (ResidueField V) D 1 ∘ x))
    (hD : Module.rank V D ≤ Fintype.card ι) : Basis ι V D :=
  .mk (IsLocalRing.linearIndependent_of_flat x hx)
    (span_range_eq_top_of_linearIndependent_residue x hx hD).ge

@[simp]
theorem coe_basisOfLinearIndependentResidue {ι : Type*} [Fintype ι] (x : ι → D)
    (hx : LinearIndependent (ResidueField V) (TensorProduct.mk V (ResidueField V) D 1 ∘ x))
    (hD : Module.rank V D ≤ Fintype.card ι) : ⇑(basisOfLinearIndependentResidue x hx hD) = x :=
  Basis.coe_mk _ _

/-- *Residue-dimension criterion for freeness* (Bhatt–Morrow–Scholze, Lemma 4.8). Over a valuation
ring, a torsion-free module of rank at most {lean}`d` whose residue dimension is at least {lean}`d`
is free of rank {lean}`d`. It is not assumed finitely generated. The residue dimension is always at
most the rank ({name}`Module.Flat.rank_baseChange_residueField_le`), so both are then equal to
{lean}`d`. -/
theorem nonempty_basis_of_rank_le_of_le_rank_baseChange {d : ℕ} (hD : Module.rank V D ≤ d)
    (hk : d ≤ Module.rank (ResidueField V) (ResidueField V ⊗[V] D)) :
    Nonempty (Basis (Fin d) V D) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hk
  obtain ⟨x, rfl⟩ := (TensorProduct.mk_surjective V D (ResidueField V)
    residue_surjective).comp_left v
  exact ⟨basisOfLinearIndependentResidue x hv (by simpa using hD)⟩

end TorsionFree

section VectorSpace

universe u w

variable {V : Type u} {K : Type*} {W : Type w} [CommRing V] [IsDomain V] [ValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] [AddCommGroup W] [Module K W] [Module V W]
  [IsScalarTower V K W]

/-- *Residue dimension bound* (Bhatt–Morrow–Scholze, Lemma 4.7). Let {lean}`V` be a valuation ring
with fraction field {lean}`K` and residue field $`k`. Every {lean}`V`-submodule {lean}`E` of a
{lean}`K`-vector space {lean}`W` satisfies $`\dim_k (k \otimes E) \le \dim_K W`. The submodule
{lean}`E` is not assumed finitely generated. -/
theorem rank_baseChange_residueField_le_rank (E : Submodule V W) :
    Module.rank (ResidueField V) (ResidueField V ⊗[V] E) ≤ Cardinal.lift.{u} (Module.rank K W) := by
  have : Module.IsTorsionFree V W := .trans_faithfulSMul V K W
  exact Module.Flat.rank_baseChange_residueField_le.trans <| Cardinal.lift_le.2 <|
    (Submodule.rank_le E).trans_eq (IsFractionRing.rank_right_eq V K W).symm

/-- *Residue-dimension criterion for a lattice* (Bhatt–Morrow–Scholze, Lemma 4.8). Let {lean}`V` be
a valuation ring with fraction field {lean}`K` and residue field $`k`, and let {lean}`W` be a
{lean}`K`-vector space of finite dimension $`d`. A {lean}`V`-submodule {lean}`E` of {lean}`W` with
$`\dim_k (k \otimes E) \ge d` is free of rank $`d`. The submodule {lean}`E` is not assumed finitely
generated, and the residue dimension is then exactly $`d`
({name}`TauCeti.ValuationRing.rank_baseChange_residueField_le_rank`). -/
theorem nonempty_basis_of_finrank_le_finrank_baseChange [FiniteDimensional K W] (E : Submodule V W)
    (h : finrank K W ≤ finrank (ResidueField V) (ResidueField V ⊗[V] E)) :
    Nonempty (Basis (Fin (finrank K W)) V E) := by
  have : Module.IsTorsionFree V W := .trans_faithfulSMul V K W
  refine nonempty_basis_of_rank_le_of_le_rank_baseChange ?_ ?_
  · rw [Module.finrank_eq_rank, IsFractionRing.rank_right_eq V K W]
    exact Submodule.rank_le E
  · -- `finrank` is `Cardinal.toNat` of the rank, so it is at most the rank.
    exact (Nat.cast_le.2 h).trans (by rw [Module.finrank.eq_1]; exact Cardinal.natCast_toNat_le _)

end VectorSpace

end TauCeti.ValuationRing
