/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence and rank bounds via extended coordinates

For a tower of commutative rings $`S \to A \to B` with an intermediate $`S`-subalgebra
$`SB \subseteq B`, suppose an $`S`-submodule $`P \le d \to A` admits a map $`y : P \to d \to SB`
having the same $`A`-linear relations as $`P`. If a separating family of $`S`-linear coordinates
$`\operatorname{coord}(i)`, an $`S`-linear map from $`A` to $`S` extends to $`SB`-linear maps
$`\operatorname{extCoord}(i)`, an $`S`-linear map from $`B` to $`B`, then every finite $`S`-linearly
independent subset of $`P` remains $`A`-linearly independent in $`d \to A`, and consequently
{name}`Module.rank` of $`P` over $`S` is at most {name}`Fintype.card` of $`d`.

## Main results

* {forward}`TauCeti.linearIndependent_of_extended_coordinates`: upgrades finite $`S`-linear
  independence in $`P` to $`A`-linear independence in $`d \to A`.
* {forward}`TauCeti.rank_le_card_of_extended_coordinates`: deduces the $`S`-rank bound
  {name}`Module.rank` of $`P` over $`S` is at most {name}`Fintype.card` of $`d` when $`d` is finite
  and $`S` is nontrivial.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis] (the source's lemma
rank_le_card_of_sum_smul_eq_zero_iff), generalized from $`A_{\inf}`, $`B^+`, and the source's base
subring of $`A_{\inf}` to arbitrary commutative rings and subalgebras.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
-/

public section

namespace TauCeti

open Finset

variable {d S A B ι : Type*} [CommRing S] [CommRing A] [CommRing B]
  [Algebra S A] [Algebra A B] [Algebra S B] [IsScalarTower S A B]

/-- If $`P \le d \to A` admits a map {lean}`y : P → d → SB` having the same {lean}`A`-linear
relations on a finite subset {lean}`b : Finset P` as {lean}`P`, and {lean}`coord : ι → (A →ₗ[S] S)`
separate {lean}`A` and extend to {lean}`SB`-linear maps {lean}`extCoord : ι → (B →ₗ[S] B)`, then
{lean}`S`-linear independence of {lean}`b` in {lean}`P` implies {lean}`A`-linear independence of
{lean}`b` in $`d \to A`. -/
theorem linearIndependent_of_extended_coordinates {SB : Subalgebra S B} {P : Submodule S (d → A)}
    (coord : ι → (A →ₗ[S] S)) (extCoord : ι → (B →ₗ[S] B))
    (hsep : ∀ a : A, (∀ i : ι, coord i a = 0) → a = 0)
    (hext_map : ∀ (i : ι) (a : A), extCoord i (algebraMap A B a) = algebraMap S B (coord i a))
    (hext_mul : ∀ (i : ι), ∀ b ∈ SB, ∀ x : B, extCoord i (b * x) = b * extCoord i x)
    (y : P → d → SB) {b : Finset P}
    (hrel : ∀ {a : b → A},
      ∑ j : b, a j • (fun k ↦ (y j k : B)) = 0 ↔ ∑ j : b, a j • (j.val : d → A) = 0)
    (hb : LinearIndependent S fun j : b ↦ j.val) :
    LinearIndependent A fun j : b ↦ (j.val : d → A) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha j ↦ hsep (a j) fun i ↦ ?_
  refine Fintype.linearIndependent_iff.mp hb (fun j ↦ coord i (a j)) ?_ j
  apply Subtype.ext
  have hB : ∑ j : b, algebraMap S A (coord i (a j)) • (fun k ↦ (y j k : B)) = 0 := by
    funext k
    have h0 := congrArg (extCoord i) (congrFun (hrel.mpr ha) k)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum, map_zero] at h0 ⊢
    have hterm (j : b) :
        extCoord i (a j • (y j k : B)) = algebraMap S A (coord i (a j)) • (y j k : B) := by
      rw [Algebra.smul_def, mul_comm, hext_mul i (y j k) (y j k).property, hext_map]
      simp [Algebra.smul_def, IsScalarTower.algebraMap_apply S A B, mul_comm]
    simpa only [hterm] using h0
  have hA := hrel.mp hB
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, IsScalarTower.algebraMap_smul,
    ZeroMemClass.coe_zero] using hA

/-- Under the hypotheses of {name}`linearIndependent_of_extended_coordinates` for all finite subsets
of {lean}`P`, {lean}`Module.rank S P ≤ Fintype.card d`. -/
theorem rank_le_card_of_extended_coordinates [Fintype d] [Nontrivial S] {SB : Subalgebra S B}
    {P : Submodule S (d → A)} (coord : ι → (A →ₗ[S] S)) (extCoord : ι → (B →ₗ[S] B))
    (hsep : ∀ a : A, (∀ i : ι, coord i a = 0) → a = 0)
    (hext_map : ∀ (i : ι) (a : A), extCoord i (algebraMap A B a) = algebraMap S B (coord i a))
    (hext_mul : ∀ (i : ι), ∀ b ∈ SB, ∀ x : B, extCoord i (b * x) = b * extCoord i x)
    (y : P → d → SB)
    (hrel : ∀ {b : Finset P} {a : b → A},
      ∑ j : b, a j • (fun k ↦ (y j k : B)) = 0 ↔ ∑ j : b, a j • (j.val : d → A) = 0) :
    Module.rank S P ≤ Fintype.card d := by
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [rank_subsingleton']
    exact bot_le
  · refine rank_le fun b hb ↦ ?_
    have hb' := linearIndependent_of_extended_coordinates coord extCoord hsep hext_map hext_mul y
      (b := b) (fun {a} ↦ hrel) hb
    have hcard : Fintype.card b ≤ Module.finrank A (d → A) := hb'.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hcard
    exact_mod_cast hcard

end TauCeti
