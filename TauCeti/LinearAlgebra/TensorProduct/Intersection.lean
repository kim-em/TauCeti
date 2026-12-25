/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of submodules as intersections

Let $`P \le M` and $`Q \le N` be submodules. Inside $`M \otimes_{R} N` the image of
$`P \otimes_{R} Q` is always contained in both the image of $`M \otimes_{R} Q` and the image of
$`P \otimes_{R} N`. Over a field the three images satisfy

```
P ⊗ Q = (M ⊗ Q) ∩ (P ⊗ N),
```

and the same holds over any commutative ring as soon as $`M / P` is flat, or more generally whenever
$`(M / P) \otimes_{R} Q \to (M / P) \otimes_{R} N` is injective. This is the step that upgrades a
submodule of a coalgebra whose comultiplication lands in both one-sided tensor products to a
subcoalgebra.

For linear maps $`f : M \to M'` and $`g : N \to N'` the same identity computes a common kernel: when
the modules involved are flat, the kernel of $`f \otimes 1` is the image of $`\ker f \otimes N` and
the kernel of $`1 \otimes g` is the image of $`M \otimes \ker g`, so

```
ker (f ⊗ 1) ∩ ker (1 ⊗ g) = ker f ⊗ ker g.
```

## Main results

* {forward}`Submodule.range_map_subtype_subtype`: the image of $`P \otimes_{R} Q` in
  $`M \otimes_{R} N` is the intersection of the images of $`M \otimes_{R} Q` and $`P \otimes_{R} N`,
  when $`(M / P) \otimes_{R} Q \to (M / P) \otimes_{R} N` is injective, for instance when $`M / P`
  is flat.
* {forward}`LinearMap.ker_rTensor_inf_ker_lTensor`: the common kernel of $`f \otimes 1` and
  $`1 \otimes g` is the image of $`\ker f \otimes_{R} \ker g`, when $`M`, $`N` and $`M / \ker f` are
  flat.

## References

* {cite "bourbaki1989"}[N. Bourbaki, _Algebra I, Chapters 1-3_], Chapter II, §3, n°7, for the
  corresponding statement for vector spaces.
-/

public section

open TensorProduct LinearMap

namespace Submodule

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If $`(M / P) \otimes_{R} Q \to (M / P) \otimes_{R} N` is injective, the image of
$`P \otimes_{R} Q` in $`M \otimes_{R} N` is the intersection of the images of $`M \otimes_{R} Q` and
$`P \otimes_{R} N`. The injectivity holds for instance when $`M / P` is flat (so for all submodules
over a field), or when {lean}`Q` is a direct summand of {lean}`N`.
-/
theorem range_map_subtype_subtype (P : Submodule R M) (Q : Submodule R N)
    (hPQ : Function.Injective (Q.subtype.lTensor (M ⧸ P))) :
    range (TensorProduct.map P.subtype Q.subtype) =
      range (Q.subtype.lTensor M) ⊓ range (P.subtype.rTensor N) := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rw [← lTensor_comp_rTensor]
    exact range_comp_le_range _ _
  · rw [← rTensor_comp_lTensor]
    exact range_comp_le_range _ _
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  -- The image of `y` dies in `(M ⧸ P) ⊗ N`, hence by injectivity already in `(M ⧸ P) ⊗ Q`, so
  -- `y` comes from `P ⊗ Q` by right exactness.
  have hzero : Q.subtype.lTensor (M ⧸ P) (P.mkQ.rTensor Q y) = 0 := by
    rw [LinearMap.lTensor_rTensor_comm]
    exact (rTensor_exact N (exact_subtype_mkQ P) P.mkQ_surjective _).mpr hy
  obtain ⟨z, rfl⟩ := (rTensor_exact Q (exact_subtype_mkQ P) P.mkQ_surjective y).mp
    ((map_eq_zero_iff _ hPQ).mp hzero)
  exact ⟨z, by rw [← lTensor_comp_rTensor, comp_apply]⟩

end Submodule

namespace LinearMap

variable {R : Type*} {M M' N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

/-- The common kernel of $`f \otimes 1` and $`1 \otimes g` is the image of {lean}`ker f ⊗[R] ker g`,
when {lean}`M`, {lean}`N` and {lean}`M ⧸ ker f` are flat; over a field every module is flat. -/
theorem ker_rTensor_inf_ker_lTensor (f : M →ₗ[R] M') (g : N →ₗ[R] N') [Module.Flat R M]
    [Module.Flat R N] [Module.Flat R (M ⧸ ker f)] :
    ker (f.rTensor N) ⊓ ker (g.lTensor M) =
      range (TensorProduct.map (ker f).subtype (ker g).subtype) := by
  rw [Submodule.range_map_subtype_subtype _ _
      (Module.Flat.lTensor_preserves_injective_linearMap _ (ker g).injective_subtype),
    (Module.Flat.rTensor_exact N f.exact_subtype_ker_map).linearMap_ker_eq,
    (Module.Flat.lTensor_exact M g.exact_subtype_ker_map).linearMap_ker_eq, inf_comm]

end LinearMap
