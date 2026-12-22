/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.Algebra.Lie.Weights.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight filtration of a tensor product

Let $`h` be an element of a Lie algebra $`L` over $`K`, acting on two $`L`-modules $`M` and $`N`,
and on their tensor product $`M \otimes_{K} N` by $`h \otimes 1 + 1 \otimes h`. Eigenvalues add
under this action, so the image of $`M_a \otimes N_b` lies in $`(M \otimes N)_{a + b}`, and the
image of $`W_a(M) \otimes W_b(N)` lies in $`W_{a + b}(M \otimes N)` for the increasing weight
filtration {name}`TauCeti.weightFiltration`. Here the image of $`P \otimes Q` for subspaces
$`P \le M` and $`Q \le N` is written {name}`Submodule.map₂` of {name}`TensorProduct.mk` (for $`K`,
$`M`, $`N`) applied to $`P` and $`Q`, the span of the pure tensors $`p \otimes q`.

When the integer eigenspaces of $`h` span both factors, these inclusions are exhausting:

$`(M \otimes N)_j = \sum_a M_a \otimes N_{j - a}` and
$`W_i(M \otimes N) = \sum_a W_a(M) \otimes W_{i - a}(N)`.

This holds in particular for the neutral element of a zero-inclusive $`sl_2` triple acting on
finite-dimensional modules over a field of characteristic zero, the zero triple included. So the
weight filtration is compatible with tensor products, which, with exactness
({name (scope := "TauCeti.Algebra.Lie.Sl2.TripleOrZero.Exactness")}`LieModuleHom.map_weightFiltration_eq_range_inf`)
and duality
({name (scope := "TauCeti.Algebra.Lie.Sl2.TripleOrZero.Dual")}`TauCeti.IsSl2TripleOrZero.weightFiltration_dual_eq_dualAnnihilator`),
is the monoidal behaviour of the filtration used by Ciubotaru–Harris.

For example, for the standard module $`V(1)` of $`sl_2`, with weights $`1` and $`-1`, the weights of
$`V(1) \otimes V(1)` are $`2, 0, 0, -2`, and the steps $`W_{-2}, \ldots, W_2` have dimensions
$`1, 1, 3, 3, 4`.

## Main results

* {forward}`TauCeti.map₂_mk_weightFiltration_le`:
  $`W_a(M) \otimes W_b(N) \le W_{a + b}(M \otimes N)`, for any element.
* {forward}`TauCeti.weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top`: the filtration
  steps of $`M \otimes N` when the integer eigenspaces span both factors.
* {forward}`TauCeti.IsSl2TripleOrZero.eigenspace_tensorProduct_eq_iSup_map₂` and
  {forward}`TauCeti.IsSl2TripleOrZero.weightFiltration_tensorProduct_eq_iSup_map₂`: the same for the
  neutral element of a zero-inclusive triple on finite-dimensional modules.

The eigenspace statements for a general element, {name}`TauCeti.tmul_mem_eigenspace_add`,
{name}`TauCeti.map₂_mk_eigenspace_le` and
{name}`TauCeti.eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top`, live with the other
tensor-product weight-space results in {module}`TauCeti.Algebra.Lie.Weights.TensorProduct`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.2, Definition 2.2.
-/

public section

open LieModule Module TensorProduct

namespace TauCeti

section CommRing

variable {K L M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- *The filtration is submultiplicative.* The image of $`W_a(M) \otimes W_b(N)` in
$`M \otimes_{K} N` lies in $`W_{a + b}(M \otimes N)`. This holds for every element, without a triple
or a dimension hypothesis. -/
theorem map₂_mk_weightFiltration_le (a b : ℤ) :
    Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N b) ≤
      weightFiltration K h (M ⊗[K] N) (a + b) := by
  rw [weightFiltration_def (M := M), weightFiltration_def (M := N)]
  simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right, iSup_le_iff]
  intro d hd c hc
  refine (map₂_mk_eigenspace_le (c : K) (d : K)).trans ?_
  rw [← Int.cast_add]
  exact eigenspace_le_weightFiltration (by omega)

end CommRing

section Field

variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- *The filtration of a tensor product.* If the eigenspaces of {lean}`h` at the integers span
{lean}`M` and {lean}`N`, then $`W_i(M \otimes N)` is the sum over $`a` of the images of
$`W_a(M) \otimes W_{i - a}(N)`. -/
theorem weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    (hM : ⨆ a : ℤ, (toEnd K L M h).eigenspace (a : K) = ⊤)
    (hN : ⨆ b : ℤ, (toEnd K L N h).eigenspace (b : K) = ⊤) (i : ℤ) :
    weightFiltration K h (M ⊗[K] N) i =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N (i - a)) := by
  refine le_antisymm (weightFiltration_le_iff.2 fun j hj ↦ ?_)
    (iSup_le fun a ↦ (map₂_mk_weightFiltration_le a (i - a)).trans_eq (by rw [add_sub_cancel]))
  rw [eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top hM hN j]
  exact iSup_mono fun a ↦ Submodule.map₂_le_map₂ (eigenspace_le_weightFiltration le_rfl)
    (eigenspace_le_weightFiltration (by omega))

variable [FiniteDimensional K M] [FiniteDimensional K N] {e f : L}

/-- *Eigenspaces of a tensor product along a triple.* For the neutral element of a zero-inclusive
triple on finite-dimensional modules, the eigenspace on $`M \otimes_{K} N` at an integer {lean}`j`
is the sum over $`a` of the images of $`M_a \otimes N_{j - a}`. -/
theorem IsSl2TripleOrZero.eigenspace_tensorProduct_eq_iSup_map₂ (t : IsSl2TripleOrZero h e f)
    (j : ℤ) :
    (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace (a : K))
        ((toEnd K L N h).eigenspace ((j - a : ℤ) : K)) :=
  eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top t.iSup_eigenspace_toEnd_intCast_eq_top
    t.iSup_eigenspace_toEnd_intCast_eq_top j

/-- *The filtration of a tensor product along a triple.* For the neutral element of a zero-inclusive
triple on finite-dimensional modules over a field of characteristic zero, $`W_i(M \otimes N)` is the
sum over $`a` of the images of $`W_a(M) \otimes W_{i - a}(N)`. This includes the zero triple and
requires no algebraic closure of the field. -/
theorem IsSl2TripleOrZero.weightFiltration_tensorProduct_eq_iSup_map₂
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    weightFiltration K h (M ⊗[K] N) i =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) (weightFiltration K h M a)
        (weightFiltration K h N (i - a)) :=
  weightFiltration_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    t.iSup_eigenspace_toEnd_intCast_eq_top t.iSup_eigenspace_toEnd_intCast_eq_top i

end Field

end TauCeti
