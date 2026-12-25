/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.UniversalDifferential.ExteriorProduct
public import TauCeti.RingTheory.CyclicCohomology.GroundRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalization of Connes' periodicity operator via the exterior product

On a commutative ground ring $`k`, the calibrated scalar cyclic $`2m`-cocycle
$`\sigma_m(a_0, \ldots, a_{2m}) = m! a_0 \cdots a_{2m}` ({name}`TauCeti.scalarCocycle`) satisfies
$`\sigma_0(a_0) = a_0`, $`\sigma_1(a_0, a_1, a_2) = a_0 a_1 a_2`, and $`S(\sigma_m) = \sigma_{m+1}`
({name}`TauCeti.cyclicCocyclesPeriodicity_scalarCocycle`).

For any (possibly nonunital) $`k`-algebra $`A` and any cyclic $`p`-cocycle $`\varphi` on $`A` with
values in a $`k`-module $`M`, taking the exterior product $`\varphi \# \sigma_1`
({name}`TauCeti.exteriorProductCocycle`) and restricting along
$`a \mapsto a \otimes 1 : A \to A \otimes_{k} k` recovers {name}`TauCeti.cyclicCocyclesPeriodicity`
on the nose:

$`(\varphi \# \sigma_1)(a_0 \otimes 1, \ldots, a_{p+2} \otimes 1) = (S \varphi)(a_0, \ldots, a_{p+2}) \otimes 1`.

Likewise
$`(\varphi \# \sigma_0)(a_0 \otimes 1, \ldots, a_p \otimes 1) = \varphi(a_0, \ldots, a_p) \otimes 1`.
Together with $`S(\sigma_m) = \sigma_{m+1}`, this pins down the normalization of Connes' periodicity
operator $`S` by $`\varphi \mapsto \varphi \# \sigma_1` with $`\sigma_1(1, 1, 1) = 1`.

## Main results

* {forward}`TauCeti.exteriorProductCocycle_scalarCocycle_zero_apply_tmul_one`:
  $`(\varphi \# \sigma_0)(a_0 \otimes 1, \ldots, a_p \otimes 1) = \varphi(a_0, \ldots, a_p) \otimes 1`.
* {forward}`TauCeti.exteriorProductCocycle_scalarCocycle_one_apply_tmul_one` and
  {forward}`TauCeti.rid_comp_exteriorProductCocycle_scalarCocycle_one`: $`\varphi \# \sigma_1`
  restricted along $`a \mapsto a \otimes 1` equals $`S \varphi`.

## References

* A. Connes, _Noncommutative differential geometry_, Publ. Math. IHÉS 62 (1985), Part II, §1,
  Corollary 15.
* A. Connes, _Noncommutative Geometry_, Chapter III, §1.γ.
* J.-L. Loday, _Cyclic Homology_, §2.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

section ExteriorProduct

variable {k A M : Type*} [CommRing k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A]
  [SMulCommClass k A A] [AddCommGroup M] [Module k M] {p : ℕ}

/-- *Exterior product with $`\sigma_0`*: evaluating $`\varphi \# \sigma_0` on
$`(a_0 \otimes 1, \ldots, a_p \otimes 1)` recovers {lean}`φ`. -/
theorem exteriorProductCocycle_scalarCocycle_zero_apply_tmul_one
    (φ : cyclicCocycles k A M p) (a : Fin (p + 1) → A) :
    ((exteriorProductCocycle φ (scalarCocycle k 0) :
        cyclicCochains k (A ⊗[k] k) (M ⊗[k] k) (p + 0)) :
        MultilinearMap (RingHom.id k) (fun _ : Fin (p + 0 + 1) ↦ A ⊗[k] k) (M ⊗[k] k))
        (fun i ↦ a i ⊗ₜ[k] (1 : k)) =
      ((φ : cyclicCochains k A M p) :
        MultilinearMap (RingHom.id k) (fun _ : Fin (p + 1) ↦ A) M) a ⊗ₜ[k]
        (1 : k) := by
  rw [exteriorProductCocycle_apply_tmul_of_zero, scalarCocycle_zero_apply, List.ofFn_const,
    List.prod_replicate, one_pow]

/-- *Normalization of Connes' periodicity operator via the exterior product*: for any cyclic
{lean}`p`-cocycle {lean}`φ` on a (possibly nonunital) {lean}`k`-algebra {lean}`A`, evaluating the
exterior product $`\varphi \# \sigma_1` on $`(a_0 \otimes 1, \ldots, a_{p+2} \otimes 1)` yields
$`(S \varphi)(a_0, \ldots, a_{p+2}) \otimes 1`. -/
theorem exteriorProductCocycle_scalarCocycle_one_apply_tmul_one
    (φ : cyclicCocycles k A M p) (a : Fin (p + 3) → A) :
    ((exteriorProductCocycle φ (scalarCocycle k 1) :
        cyclicCochains k (A ⊗[k] k) (M ⊗[k] k) (p + 2)) :
        MultilinearMap (RingHom.id k) (fun _ : Fin (p + 3) ↦ A ⊗[k] k) (M ⊗[k] k))
        (fun i ↦ a i ⊗ₜ[k] (1 : k)) =
      ((cyclicCocyclesPeriodicity k A M p φ : cyclicCochains k A M (p + 2)) :
        MultilinearMap (RingHom.id k) (fun _ : Fin (p + 3) ↦ A) M) a ⊗ₜ[k] (1 : k) := by
  rw [exteriorProductCocycle_apply]
  refine (cycleCharacter_gradedTensorHomOfMemZero_tmul_of_two (UniversalForms.isDGAlgebra k A)
    (UniversalForms.isDGAlgebra k k) IsIdempotentElem.one a).trans ?_
  rw [UniversalForms.cycleCharacter_trace, UniversalForms.cycleCharacter_trace,
    scalarCocycle_one_apply, mul_one, mul_one, coe_cyclicCocyclesPeriodicity_apply]

/-- Composing $`\varphi \# \sigma_1` with {lean}`(TensorProduct.rid k A).symm`
($`a \mapsto a \otimes 1`) on inputs and {lean}`TensorProduct.rid k M` on outputs recovers
{name}`TauCeti.cyclicCocyclesPeriodicity` on the nose. -/
theorem rid_comp_exteriorProductCocycle_scalarCocycle_one (φ : cyclicCocycles k A M p) :
    (TensorProduct.rid k M).toLinearMap.compMultilinearMap
        ((((exteriorProductCocycle φ (scalarCocycle k 1) :
          cyclicCochains k (A ⊗[k] k) (M ⊗[k] k) (p + 2)) :
          MultilinearMap (RingHom.id k) (fun _ : Fin (p + 3) ↦ A ⊗[k] k) (M ⊗[k] k))).compLinearMap
          fun _ ↦ (TensorProduct.rid k A).symm.toLinearMap) =
      ((cyclicCocyclesPeriodicity k A M p φ : cyclicCochains k A M (p + 2)) :
        MultilinearMap (RingHom.id k) (fun _ : Fin (p + 3) ↦ A) M) := by
  ext a
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_symm_apply,
    exteriorProductCocycle_scalarCocycle_one_apply_tmul_one, TensorProduct.rid_tmul, one_smul]

end ExteriorProduct

end TauCeti
