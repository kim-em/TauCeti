/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.Weights.Basic
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
import Mathlib.Algebra.Lie.Weights.Cartan
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Weights.Rank
import TauCeti.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan subalgebras under extension of scalars

For a Lie subalgebra $`H` of a Lie algebra $`L` over $`R` and an $`R`-algebra $`A`, the extension of
scalars {name}`LieSubalgebra.baseChange` of $`H` to $`A`
({module}`TauCeti.Algebra.Lie.BaseChange.Subalgebra`) is the Lie subalgebra of $`A \otimes_{R} L`
over $`A` spanned by the tensors $`1 \otimes h`, $`h \in H`.

When $`A` is free over $`R`, a Cartan subalgebra stays a Cartan subalgebra after extending scalars
({forward}`LieSubalgebra.isCartanSubalgebra_baseChange`). It stays nilpotent because
$`A \otimes_{R} H` is. For self-normalization, use Mathlib's criterion that a nilpotent $`H` is a
Cartan subalgebra exactly when it is its own zero root space
({name}`LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan`). Expand an element $`z` of the zero root
space of the base change $`\operatorname{baseChange}(H, A)` in a basis of $`A` over $`R`. Since
$`ad (1 \otimes h)` is the extension of scalars of $`\operatorname{ad}(h)`, each coordinate of $`z`
is killed by a power of every $`\operatorname{ad}(h)`, so lies in the zero root space $`H` of $`H`,
and $`z` lies in {name}`LieSubalgebra.baseChange` of $`H` to $`A`.

Over fields the dimension is unchanged ({name}`LieSubalgebra.finrank_baseChange`). With the theorem
that the rank of a Lie algebra with nondegenerate Killing form over an algebraically closed field of
characteristic zero is the dimension of each of its Cartan subalgebras
({name}`LieSubalgebra.rank_eq_finrank_cartan`), this shows that every Cartan subalgebra $`H` of a
Lie algebra $`L` with nondegenerate Killing form over a field $`K` of characteristic zero has
dimension the rank of $`A \otimes_{K} L`, for an algebraically closed extension $`A` of $`K`. In
particular all Cartan subalgebras of $`L` have the same dimension, even when they are not split,
such as the Cartan subalgebras of a real semisimple Lie algebra.

## Main results

* {forward}`LieSubalgebra.isCartanSubalgebra_baseChange`: a Cartan subalgebra stays a Cartan
  subalgebra after a free extension of scalars.
* {forward}`LieSubalgebra.rank_baseChange_eq_finrank`: in characteristic zero, for nondegenerate
  Killing form, the rank of $`A \otimes_{K} L` over an algebraically closed extension $`A` of $`K`
  (more generally, one over which {name}`LieSubalgebra.baseChange` of $`H` to $`A` is split) is the
  dimension of every Cartan subalgebra $`H` of $`L`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapters 7–9, Chapter VII, §2, no. 1 (Cartan
  subalgebras and extension of scalars).
-/

public section

open TensorProduct LieAlgebra LieModule Module

namespace LieSubalgebra

section CommRing

variable {R L : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L]
  [LieAlgebra R L] (H : LieSubalgebra R L)

/-- *A Cartan subalgebra stays a Cartan subalgebra after a free extension of scalars.* If {lean}`A`
is free over {lean}`R` and {lean}`H` is a Cartan subalgebra of a Noetherian {lean}`L`, then
{lean}`H.baseChange A` is a Cartan subalgebra of $`A \otimes_{R} L`. -/
instance isCartanSubalgebra_baseChange [Module.Free R A] [IsNoetherian R L]
    [IsNoetherian A (A ⊗[R] L)] [H.IsCartanSubalgebra] : (H.baseChange A).IsCartanSubalgebra := by
  classical
  rw [← zeroRootSubalgebra_eq_iff_is_cartan]
  refine le_antisymm (fun z hz ↦ ?_) (le_zeroRootSubalgebra A (A ⊗[R] L) _)
  rw [mem_zeroRootSubalgebra] at hz
  -- Test membership in `H.baseChange A` coordinatewise in a basis of `A` over `R`.
  rw [mem_baseChange_iff, Submodule.baseChange, LinearMap.mem_range]
  simp only [LinearMap.baseChange_eq_lTensor]
  refine ((Module.Free.chooseBasis R A).mem_range_lTensor_subtype_iff H.toSubmodule z).mpr
    fun i ↦ ?_
  -- Each coordinate is killed by a power of every `ad h`, `h ∈ H`, so lies in the zero root
  -- space of `H`, which is `H`.
  rw [← zeroRootSubalgebra_eq_of_is_cartan R L H, mem_toSubmodule, mem_zeroRootSubalgebra]
  intro h
  obtain ⟨k, hk⟩ := hz ⟨1 ⊗ₜ[R] (h : L), tmul_mem_baseChange 1 h.property⟩
  refine ⟨k, ?_⟩
  rw [toEnd_mk, toEnd_baseChange, ← LinearMap.baseChange_pow, LinearMap.baseChange_eq_lTensor,
    (Module.Free.chooseBasis R A).lTensor_eq_zero_iff_forall_equivFinsuppOfBasisLeft] at hk
  exact hk i

end CommRing

section Field

variable {K L : Type*} (A : Type*) [Field K] [Field A] [Algebra K A] [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L)

/-- *Every Cartan subalgebra has dimension the rank of a split extension of scalars.* Let {lean}`L`
be a finite-dimensional Lie algebra with nondegenerate Killing form over a field {lean}`K` of
characteristic zero, {lean}`H` a Cartan subalgebra of {lean}`L`, and {lean}`A` a field extension of
{lean}`K` over which {lean}`H.baseChange A` acts triangularizably on $`A \otimes_{K} L`, for
instance an algebraically closed one. Then {lean}`H` has dimension the rank of $`A \otimes_{K} L`.
-/
theorem rank_baseChange_eq_finrank [CharZero K] [FiniteDimensional K L] [IsKilling K L]
    [H.IsCartanSubalgebra] [IsTriangularizable A (H.baseChange A) (A ⊗[K] L)] :
    LieAlgebra.rank A (A ⊗[K] L) = finrank K H := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsKilling A (A ⊗[K] L) := (TauCeti.isKilling_baseChange_iff K A L).mpr inferInstance
  rw [(H.baseChange A).rank_eq_finrank_cartan, finrank_baseChange]

end Field

end LieSubalgebra
