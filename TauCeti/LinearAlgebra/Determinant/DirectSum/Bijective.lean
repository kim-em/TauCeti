/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums with a bijective summand

For linear maps $`f : M \to N` and $`g : M' \to N'` with finite-dimensional kernels and cokernels,
the direct sum isomorphism {name}`LinearMap.detLineProdMapEquiv`
($`\det(f \oplus g) \simeq \det f \otimes \det g`) identifies the determinant line of
$`\operatorname{prodMap}(f, g)` with the tensor product of the determinant lines of the summands.
When $`f` is bijective its kernel and cokernel vanish, the kernel and cokernel of
$`\operatorname{prodMap}(f, g)` are those of $`g` ({name}`LinearMap.kerProdMapEquivOfInjective`,
{name}`LinearMap.cokerProdMapEquivOfSurjective`), and $`\det f` has the generator given by
bijectivity ({name}`LinearMap.detLineEquivOfBijective`). This file shows that, read through these
identifications, the direct sum of that generator with $`y \in \det g` is $`y` itself, with no sign
({forward}`LinearMap.detLineProdMapEquiv_symm_detLineEquivOfBijective_symm_one_tmul`). So a
bijective summand can be dropped from a direct sum without changing orientations.

The underlying fact on spaces is that for $`U` of dimension zero, {name}`TauCeti.detLineProdEquiv`
sends $`1 \otimes b` to the image of $`b` under any isomorphism $`W \simeq U \times W` with second
component the identity
({forward}`TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul`). In particular, if
$`W` has dimension zero too, it sends $`1 \otimes 1` to $`1`
({forward}`TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul_symm_one`).

This is the step that compares the determinant line of a block operator whose upper left block is
invertible with the determinant line of its Schur complement
({module -checked}`TauCeti.Analysis.Fredholm.DeterminantLine.SchurComplement`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant line bundles).
-/

public section

open Module TensorProduct

namespace TauCeti

variable {K : Type*} [Field K] {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W]
  [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]

/-- *A zero-dimensional factor of a product.* If {lean}`U` has dimension zero,
{name}`TauCeti.detLineProdEquiv` sends $`1 \otimes b`, for the generator $`1` of $`\det U`, to the
image of $`b \in \det W` under any isomorphism $`e : W \simeq U \times W` whose second component is
the identity. -/
theorem detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul (h : finrank K U = 0)
    (e : W ≃ₗ[K] U × W) (he : ∀ w, (e w).2 = w) (b : detLine K W) :
    detLineProdEquiv K U W ((detLineEquivOfFinrankEqZero h).symm 1 ⊗ₜ b) =
      LinearEquiv.detLineCongr e b := by
  have : Subsingleton U := finrank_zero_iff.1 h
  have hinr : LinearMap.inr K U W = e.toLinearMap :=
    LinearMap.ext fun w ↦ Prod.ext (Subsingleton.elim _ _) (he w).symm
  refine Subtype.ext ?_
  rw [coe_detLineProdEquiv_tmul_eq_mul, LinearEquiv.coe_detLineCongr,
    detLineEquivOfFinrankEqZero_symm_one, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_of_eq_zero h, map_one, one_mul, hinr]

/-- *Two zero-dimensional factors.* If {lean}`U` and {lean}`W` have dimension zero,
{name}`TauCeti.detLineProdEquiv` sends the tensor product of the generators $`1` of $`\det U` and
$`\det W` to the generator $`1` of $`\det (U \times W)`. -/
theorem detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul_symm_one
    (hU : finrank K U = 0) (hW : finrank K W = 0) (hUW : finrank K (U × W) = 0) :
    detLineProdEquiv K U W ((detLineEquivOfFinrankEqZero hU).symm 1 ⊗ₜ
        (detLineEquivOfFinrankEqZero hW).symm 1) =
      (detLineEquivOfFinrankEqZero hUW).symm 1 := by
  refine Subtype.ext ?_
  rw [detLineEquivOfFinrankEqZero_symm_one, detLineEquivOfFinrankEqZero_symm_one,
    detLineEquivOfFinrankEqZero_symm_one, coe_detLineProdEquiv_tmul,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_of_eq_zero hUW,
    ExteriorAlgebra.ιMulti_of_eq_zero (by rw [hU, hW])]

end TauCeti

namespace LinearMap

variable {K : Type*} [Field K] {M N M' N' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  {f : M →ₗ[K] N} (g : M' →ₗ[K] N') [FiniteDimensional K (ker f)] [FiniteDimensional K (ker g)]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range g)]

/-- *Dropping a bijective summand.* For a bijective {lean}`f`, the direct sum isomorphism sends the
direct sum of the generator of $`\det f` given by bijectivity and $`y \in \det g` to the image of
{lean}`y` under the identifications {lean}`ker (f.prodMap g) ≃ ker g` and
$`\operatorname{coker}(\operatorname{prodMap}(f, g)) \simeq \operatorname{coker}(g)` by the second
component. The Koszul sign of {name}`LinearMap.detLineProdMapEquiv` is $`1`, since the cokernel of
{lean}`f` vanishes. -/
theorem detLineProdMapEquiv_symm_detLineEquivOfBijective_symm_one_tmul (hf : Function.Bijective f)
    (y : g.detLine) :
    (detLineProdMapEquiv f g).symm ((detLineEquivOfBijective hf).symm 1 ⊗ₜ y) =
      detLineCongrKerCoker (kerProdMapEquivOfInjective g hf.injective).symm
        (cokerProdMapEquivOfSurjective g hf.surjective).symm y := by
  have hkf := finrank_ker_eq_zero_of_injective hf.injective
  have hcf := finrank_quotient_range_eq_zero_of_surjective hf.surjective
  -- The empty exterior product of the zero kernel of `f` is the generator of its determinant line.
  have h0 : exteriorPower.ιMulti K (finrank K (ker f)) (0 : Fin _ → ker f) =
      (TauCeti.detLineEquivOfFinrankEqZero hkf).symm 1 := by
    rw [TauCeti.detLineEquivOfFinrankEqZero_symm_one]
    exact congrArg _ (funext fun i ↦ (Fin.cast hkf i).elim0)
  rw [detLineProdMapEquiv_symm_tmul f g (kerProdMapEquiv f g).symm
      (coe_kerProdMapEquiv_symm_apply f g) (cokerProdMapEquiv f g).symm
      (cokerProdMapEquiv_symm_mk f g)]
  -- The Koszul sign is `1`, since the cokernel of `f` vanishes.
  simp only [hcf, zero_mul, pow_zero, one_smul]
  rw [detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hf, h0]
  -- Isomorphisms `ker g ≃ ker f × ker g` and `coker g ≃ coker f × coker g` with second component
  -- the identity, through which `TauCeti.detLineProdEquiv` is computed.
  set eK := (kerProdMapEquivOfInjective g hf.injective).symm.trans (kerProdMapEquiv f g)
  have heK (w : ker g) : (eK w).2 = w := Subtype.ext (by simp [eK])
  have heK' :
      eK.trans (kerProdMapEquiv f g).symm = (kerProdMapEquivOfInjective g hf.injective).symm := by
    rw [LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]
  set eC := (cokerProdMapEquivOfSurjective g hf.surjective).symm.trans (cokerProdMapEquiv f g)
  have heC (z : N' ⧸ range g) : (eC z).2 = z := by
    induction z using Submodule.Quotient.induction_on
    simp [eC]
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | tmul b φ =>
    rw [TauCeti.detLineTensorDualProdEquiv_tmul, congr_tmul, detLineCongrKerCoker_tmul,
      TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hkf eK heK,
      ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, heK']
    congr 1
    refine LinearMap.ext fun t ↦ ?_
    -- The cokernel factor of `t` splits off the generator of the zero cokernel of `f`.
    have ht : (cokerProdMapEquiv f g).symm.detLineCongr.symm t = TauCeti.detLineProdEquiv K _ _
        ((TauCeti.detLineEquivOfFinrankEqZero hcf).symm 1 ⊗ₜ
          (cokerProdMapEquivOfSurjective g hf.surjective).detLineCongr t) := by
      rw [TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hcf eC heC,
        ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
        LinearEquiv.detLineCongr_symm, LinearEquiv.symm_symm]
      congr 2
      rw [← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
    rw [LinearEquiv.dualMap_apply, ht, TauCeti.detLineDualProdEquiv_tmul_apply]
    simp

end LinearMap
