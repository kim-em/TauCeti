/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of surjective and of augmented maps

For linear maps $`f : M \to N` and $`f' : M' \to N'` with finite-dimensional kernels and cokernels,
the direct sum isomorphism {name}`LinearMap.detLineProdMapEquiv` :
$`\det(f \oplus f') \simeq \det f \otimes \det f'` splits the determinant line of
$`\operatorname{prodMap}(f, f')`. This file reads that splitting through two other identifications
of determinant lines.

* *Surjective maps.* For onto maps the determinant line is that of the kernel
  ({name}`LinearMap.detLineEquivOfSurjective`), and the kernel of $`\operatorname{prodMap}(f, f')`
  is $`\ker f \times \ker f'` ({name}`LinearMap.kerProdMapEquiv`). Read through these, the direct
  sum isomorphism is the product isomorphism
  $`\det(\ker f) \otimes \det(\ker f') \simeq \det(\ker f \times \ker f')`
  ({name}`TauCeti.detLineProdEquiv`), with no sign: the Koszul sign of
  {name}`LinearMap.detLineProdMapEquiv` involves the dimension of the cokernel of $`f`, which is
  zero ({forward}`LinearMap.detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul`).
* *Augmented maps.* Let $`f` and $`f'` be augmented by finitely many conditions $`g : M \to V` and
  $`g' : M' \to V'`, with $`\operatorname{prod}(f, g)` and $`\operatorname{prod}(f', g')` bijective,
  so that $`\det f \simeq \det V` and $`\det f' \simeq \det V'`
  ({name}`LinearMap.detLineEquivOfBijectiveProd`). Then the direct sum {name}`LinearMap.prodMap` of
  $`f` and $`f'`, augmented by {name}`LinearMap.prodMap` of $`g` and $`g'`, is bijective as well
  ({name}`LinearMap.bijective_prod_prodMap_iff`), and its identification
  $`\det(\operatorname{prodMap}(f, f')) \simeq \det(V \times V')` is the product of the two: the
  direct sum of $`x \in \det f` and $`x' \in \det f'` goes to the image of the tensor product of
  their images under {name}`TauCeti.detLineProdEquiv`, with no sign
  ({forward}`LinearMap.detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul`).

The second statement is the binary form of
{name (scope := "TauCeti.LinearAlgebra.Determinant.Pi.Augmentation")}`LinearMap.detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod`,
stated for the direct sum isomorphism {name}`LinearMap.detLineProdMapEquiv` through which canonical
orientations of direct sums of Fredholm operators are compared
({name (scope := "TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex")}`TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap`).
For a configuration of two disjoint pseudoholomorphic curves through points, $`f` and $`f'` are the
normal operators of the components and $`g`, $`g'` the evaluations at the points each component
carries.

## Main results

* {forward}`LinearMap.detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul`: for onto maps,
  the direct sum isomorphism is the product isomorphism of the determinant lines of the kernels.
* {forward}`LinearMap.detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul`: the
  identification of a direct sum of bijective augmented maps splits as the product of the
  identifications of the summands.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant line bundles).
-/

public section

open Module TensorProduct

namespace LinearMap

variable {K : Type*} [Field K] {M N M' N' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  {f : M →ₗ[K] N} {f' : M' →ₗ[K] N'}

/-! ### Surjective summands -/

section Surjective

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker f')]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range f')]

/-- *Direct sums of onto maps.* For onto maps {lean}`f` and {lean}`f'`, whose determinant lines are
those of their kernels ({name}`LinearMap.detLineEquivOfSurjective`), the direct sum isomorphism
{name}`LinearMap.detLineProdMapEquiv` sends the element of $`\det(\operatorname{prodMap}(f, f'))`
corresponding to the image of $`a \otimes a'` in $`\det(\ker f \times \ker f')`
({name}`TauCeti.detLineProdEquiv`), read in $`\det(\ker(\operatorname{prodMap}(f, f')))` through
{name}`LinearMap.kerProdMapEquiv`, to the tensor product of the elements of $`\det f` and $`\det f'`
corresponding to {lean}`a` and {lean}`a'`. -/
theorem detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (a : TauCeti.detLine K (ker f))
    (a' : TauCeti.detLine K (ker f')) :
    (detLineProdMapEquiv f f').symm ((detLineEquivOfSurjective hf).symm a ⊗ₜ
        (detLineEquivOfSurjective hf').symm a') =
      (detLineEquivOfSurjective (surjective_prodMap hf hf')).symm
        ((kerProdMapEquiv f f').symm.detLineCongr
          (TauCeti.detLineProdEquiv K _ _ (a ⊗ₜ a'))) := by
  have hc := finrank_quotient_range_eq_zero_of_surjective hf
  have hc' := finrank_quotient_range_eq_zero_of_surjective hf'
  have hcc := finrank_quotient_range_eq_zero_of_surjective (surjective_prodMap hf hf')
  -- Each element of the determinant line of an onto map is the kernel factor tensored with the
  -- functional taking the value `1` at the empty exterior product of the zero cokernel.
  rw [detLineEquivOfSurjective_symm_apply hf a _ (Fin.elim0 ∘ Fin.cast hc)
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hc _),
    detLineEquivOfSurjective_symm_apply hf' a' _ (Fin.elim0 ∘ Fin.cast hc')
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hc' _),
    detLineProdMapEquiv_symm_tmul f f' (kerProdMapEquiv f f').symm
      (coe_kerProdMapEquiv_symm_apply f f') (cokerProdMapEquiv f f').symm
      (cokerProdMapEquiv_symm_mk f f'),
    show (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker f')) = 1 by simp [hc], one_smul,
    TauCeti.detLineTensorDualProdEquiv_tmul, TensorProduct.congr_tmul]
  refine (detLineEquivOfSurjective_symm_apply _ _ _ (Fin.elim0 ∘ Fin.cast hcc) ?_).symm
  -- The product of the two functionals takes the value `1` at the empty exterior product of the
  -- zero cokernel of `f.prodMap f'`, which is the product of the empty exterior products of the
  -- cokernels of `f` and `f'`.
  have hγ : (cokerProdMapEquiv f f').symm.detLineCongr.symm
      (exteriorPower.ιMulti K _ (Fin.elim0 ∘ Fin.cast hcc)) =
        TauCeti.detLineProdEquiv K _ _ ((TauCeti.detLineEquivOfFinrankEqZero hc).symm 1 ⊗ₜ
          (TauCeti.detLineEquivOfFinrankEqZero hc').symm 1) := by
    refine Subtype.ext ?_
    rw [LinearEquiv.detLineCongr_symm, LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _
        (exteriorPower.ιMulti_apply_coe _ _ _), TauCeti.detLineEquivOfFinrankEqZero_symm_one,
      TauCeti.detLineEquivOfFinrankEqZero_symm_one, TauCeti.coe_detLineProdEquiv_tmul,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hcc.symm, ExteriorAlgebra.ιMulti_zero_apply,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast
        (show 0 = finrank K (N ⧸ range f) + finrank K (N' ⧸ range f') by omega),
      ExteriorAlgebra.ιMulti_zero_apply]
  rw [LinearEquiv.dualMap_apply, hγ, TauCeti.detLineDualProdEquiv_tmul_apply]
  simp

end Surjective

/-! ### Augmented summands -/

section Augmented

variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup V']
  [Module K V'] [FiniteDimensional K V'] {g : M →ₗ[K] V} {g' : M' →ₗ[K] V'}
  [FiniteDimensional K (ker f)] [FiniteDimensional K (ker f')]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range f')]

/-- *The identification of a direct sum of augmented maps splits.* If the augmented maps
{lean}`f.prod g` and {lean}`f'.prod g'` are bijective, so is the direct sum {lean}`f.prodMap f'`
augmented by {lean}`g.prodMap g'` ({name}`LinearMap.bijective_prod_prodMap_iff`), and its
identification $`\det(\operatorname{prodMap}(f, f')) \simeq \det(V \times V')`
({name}`LinearMap.detLineEquivOfBijectiveProd`) sends the direct sum of $`x \in \det f` and
$`x' \in \det f'` ({name}`LinearMap.detLineProdMapEquiv`) to the image under
{name}`TauCeti.detLineProdEquiv` of the tensor product of the images of {lean}`x` in $`\det V` and
of {lean}`x'` in $`\det V'`. -/
theorem detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul
    (h : Function.Bijective (f.prod g)) (h' : Function.Bijective (f'.prod g')) (x : f.detLine)
    (x' : f'.detLine) :
    (f.prodMap f').detLineEquivOfBijectiveProd (g.prodMap g')
        ((bijective_prod_prodMap_iff f f' g g').2 ⟨h, h'⟩)
        ((detLineProdMapEquiv f f').symm (x ⊗ₜ x')) =
      TauCeti.detLineProdEquiv K V V'
        (f.detLineEquivOfBijectiveProd g h x ⊗ₜ f'.detLineEquivOfBijectiveProd g' h' x') := by
  -- Both augmented maps are onto in their first component; read every determinant line through
  -- the kernels.
  have hf : Function.Surjective f := Prod.fst_surjective.comp h.2
  have hf' : Function.Surjective f' := Prod.fst_surjective.comp h'.2
  obtain ⟨a, rfl⟩ := (detLineEquivOfSurjective hf).symm.surjective x
  obtain ⟨a', rfl⟩ := (detLineEquivOfSurjective hf').symm.surjective x'
  rw [detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul hf hf' a a']
  simp only [detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  -- On the kernels, the conditions of the direct sum act as the product of the conditions.
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, ← TensorProduct.congr_tmul,
    ← TauCeti.detLineCongr_prodCongr_detLineProdEquiv]
  congr 2
  ext ⟨k, k'⟩ <;> simp

end Augmented

end LinearMap
