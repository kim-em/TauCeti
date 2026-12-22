/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact sequence $`1 \to \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m} \to \mathbb{G}_m \to 1`

Over every commutative ring $`R`, the multiplier $`\nu : \mathrm{GSp}_{2m} \to \mathbb{G}_m` of the
symplectic similitude group scheme is faithfully flat, and its scheme-theoretic kernel is
$`\mathrm{Sp}_{2m}`, so that

$$`1 \to \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m} \to \mathbb{G}_m \to 1`

is a short exact sequence of affine groups over $`R`
({forward}`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`). The kernel is
identified in general for the similitudes of any constant form
({name}`TauCeti.ConstantFormSimilitude.multiplierKernelCoordinateIso`); this file proves that $`\nu`
is a quotient map.

The multiplier has a section on points, $`r \mapsto (\mu(r), r)` for the Siegel cocharacter $`\mu`
({name}`TauCeti.SymplecticSimilitude.siegelCocharacterPoints`). Hence
$`(h, r) \mapsto (r, h \mu(r)^{-1})` is an isomorphism of $`R`-schemes
$`\mathrm{GSp}_{2m} \cong \mathbb{G}_m \times \mathrm{Sp}_{2m}` over $`\mathbb{G}_m`, with inverse
$`(r, g) \mapsto (g \mu(r), r)`. It is not a homomorphism of groups. On coordinate rings it is an
$`R`-algebra isomorphism

```
R[T, T⁻¹] ⊗[R] O(Sp₂ₘ) ≃ O(GSp₂ₘ)
```

restricting to the multiplier coordinate morphism on the first factor
({forward}`TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`). Since $`O(\mathrm{Sp}_{2m})` is
faithfully flat over $`R` ({name}`TauCeti.Symplectic.instFaithfullyFlatCoordinateHopfAlgebra`), base
change makes $`R[T, T^{-1}] \otimes_R O(\mathrm{Sp}_{2m})` faithfully flat over $`R[T, T^{-1}]`, and
so $`\nu` is faithfully flat.

## Main declarations

* {forward}`TauCeti.SymplecticSimilitude.tensorCoordinateAlgEquiv`:
  $`R[T, T^{-1}] \otimes_R O(\mathrm{Sp}_{2m}) \simeq O(\mathrm{GSp}_{2m})`, computed on points by
  {forward (full := TauCeti.SymplecticSimilitude.hopfIdealPointsSubgroupMulEquiv_comp_tensorCoordinateAlgEquiv_includeRight)}`hopfIdealPointsSubgroupMulEquiv_comp_tensorCoordinateAlgEquiv_includeRight`
  and
  {forward (full := TauCeti.SymplecticSimilitude.pointsMulEquiv_comp_tensorCoordinateAlgEquiv_symm)}`pointsMulEquiv_comp_tensorCoordinateAlgEquiv_symm`.
* {forward}`TauCeti.SymplecticSimilitude.faithfullyFlat_multiplierCoordinateMap`: $`\nu` is
  faithfully flat.
* {forward}`TauCeti.SymplecticSimilitude.isShortExact_multiplierCoordinateMap`: the exact sequence
  $`1 \to \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m} \to \mathbb{G}_m \to 1`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §5.c for exact sequences of algebraic groups.
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open scoped LaurentPolynomial
open TauCeti.ConstantFormSimilitude (multiplierCoordinateMap kernelInclusionCoordinateMap)
open TauCeti.GSp (siegelCocharacterFin map_siegelCocharacterFin)

namespace TauCeti.SymplecticSimilitude

universe u

/-! ### The coordinate ring of $`\mathrm{GSp}_{2m}` as a tensor product -/

section Coordinate

variable (R : Type u) [CommRing R] (m : ℕ)

variable {R m} in
/-- $`(h, r) \mapsto h \mu(r)^{-1}` sends $`\mathrm{GSp}_{2m}(A)` to $`\mathrm{Sp}_{2m}(A)`. -/
private theorem fst_mul_siegelCocharacter_inv_mem {A : Type*} [CommRing A] [Algebra R A]
    (p : pointsSubgroup R m A) :
    (p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacterFin m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹ ∈
      GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A := by
  -- `p (μ(r), r)⁻¹` is a similitude with multiplier `1`, whose matrix is `h μ(r)⁻¹`.
  have hq := (p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹).property
  have hcoe : ((p * (siegelCocharacterPoints R m A (p : GL (Fin (m + m)) A × Aˣ).2)⁻¹ :
      pointsSubgroup R m A) : GL (Fin (m + m)) A × Aˣ) =
      ((p : GL (Fin (m + m)) A × Aˣ).1 * siegelCocharacterFin m (p : GL (Fin (m + m)) A × Aˣ).2⁻¹,
        1) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_siegelCocharacterPoints, Prod.inv_mk, ← map_inv]
    exact Prod.ext rfl (mul_inv_cancel _)
  rw [hcoe, ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff] at hq
  rwa [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal]

variable {R m} in
/-- $`(g, r) \mapsto (g \mu(r), r)` sends $`\mathrm{Sp}_{2m}(A) \times A^\times` to
$`\mathrm{GSp}_{2m}(A)`. -/
private theorem mul_siegelCocharacter_mem {A : Type*} [CommRing A] [Algebra R A]
    {g : GL (Fin (m + m)) A}
    (hg : g ∈ GeneralLinear.hopfIdealPointsSubgroup (m + m) (Symplectic.definingHopfIdeal R m) A)
    (r : Aˣ) : (g * siegelCocharacterFin m r, r) ∈ pointsSubgroup R m A := by
  rw [ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal,
    ← ConstantFormSimilitude.mk_one_mem_pointsSubgroup_iff (R := R)] at hg
  have h := (pointsSubgroup R m A).mul_mem hg (siegelCocharacterPoints R m A r).property
  rwa [coe_siegelCocharacterPoints, Prod.mk_mul_mk, one_mul] at h

/-- The universal point of $`\mathrm{GSp}_{2m}`: the similitude $`(h, r)` with values in
$`O(\mathrm{GSp}_{2m})` given by the identity of $`O(\mathrm{GSp}_{2m})`. -/
private noncomputable abbrev universalPoint :
    pointsSubgroup R m (coordinateHopfAlgebra R m) :=
  pointsMulEquiv R m (coordinateHopfAlgebra R m) (toConv (AlgHom.id R (coordinateHopfAlgebra R m)))

/-- The coordinate morphism of $`\mathrm{GSp}_{2m} \to \mathrm{Sp}_{2m}`,
$`(h, r) \mapsto h \mu(r)^{-1}`. -/
private noncomputable def toSymplectic :
    Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
      (CommAlgCat.of R (coordinateHopfAlgebra R m))).symm
    ⟨_, fst_mul_siegelCocharacter_inv_mem (universalPoint R m)⟩).ofConv

/-- The universal unit of $`R[T, T^{-1}] \otimes_R O(\mathrm{Sp}_{2m})`, the image of $`T`. -/
private noncomputable abbrev tensorUnit :
    (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)ˣ :=
  laurentEvalEquiv.symm (Algebra.TensorProduct.includeLeft (S := R))

/-- The coordinate morphism of $`\mathbb{G}_m \times \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m}`,
$`(r, g) \mapsto (g \mu(r), r)`. -/
private noncomputable def fromTensor :
    coordinateHopfAlgebra R m →ₐ[R] R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m :=
  ((pointsMulEquiv R m (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)).symm
    ⟨_, mul_siegelCocharacter_mem
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
      (CommAlgCat.of R (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m))
      (toConv Algebra.TensorProduct.includeRight)).property
    (tensorUnit R m)⟩).ofConv

/-- The coordinate morphism of $`\mathrm{GSp}_{2m} \to \mathbb{G}_m \times \mathrm{Sp}_{2m}`,
$`(h, r) \mapsto (r, h \mu(r)^{-1})`. -/
private noncomputable def toTensor :
    R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] coordinateHopfAlgebra R m :=
  Algebra.TensorProduct.productMap
    (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom
    (toSymplectic R m)

/-- On points, {name}`toSymplectic` is $`(h, r) \mapsto h \mu(r)^{-1}`. -/
private theorem hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic {A : Type u} [CommRing A]
    [Algebra R A] (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv (f.comp (toSymplectic R m))) : GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacterFin m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  have hf := ConstantFormSimilitude.pointsMulEquiv_comp R (m + m) (JFin m R) f (AlgHom.id R _)
  rw [AlgHom.comp_id] at hf
  rw [GeneralLinear.hopfIdealPointsSubgroupMulEquiv_comp, toSymplectic, toConv_ofConv,
    MulEquiv.apply_symm_apply, hf]
  simp [map_siegelCocharacterFin]

/-- On points, {name}`fromTensor` is $`(r, g) \mapsto (g \mu(r), r)`. -/
private theorem pointsMulEquiv_comp_fromTensor {A : Type u} [CommRing A] [Algebra R A]
    (f : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m A (toConv (f.comp (fromTensor R m))) : GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv (f.comp Algebra.TensorProduct.includeRight)) *
        siegelCocharacterFin m (laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)),
        laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)) := by
  rw [ConstantFormSimilitude.pointsMulEquiv_comp, fromTensor, toConv_ofConv,
    MulEquiv.apply_symm_apply, GeneralLinear.hopfIdealPointsSubgroupMulEquiv_comp,
    laurentEvalEquiv_symm_comp]
  simp only [Prod.map_apply, map_mul, map_siegelCocharacterFin, AlgHom.toRingHom_toMonoidHom]

/-- The multiplier coordinate morphism, read as a unit of $`O(\mathrm{GSp}_{2m})`, is the multiplier
of the universal point. -/
private theorem laurentEvalEquiv_symm_multiplierCoordinateMap :
    laurentEvalEquiv.symm (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom =
      (universalPoint R m : GL (Fin (m + m)) (coordinateHopfAlgebra R m) ×
        (coordinateHopfAlgebra R m)ˣ).2 := by
  have h := multiplierPoints_pointsMulEquiv (toConv (AlgHom.id R (coordinateHopfAlgebra R m)))
  rw [multiplierPoints_apply, ofConv_toConv, AlgHom.id_apply] at h
  ext
  rw [laurentEvalEquiv_symm_apply, BialgHom.coe_toAlgHom, ← h]

/-- $`\mathrm{GSp}_{2m} \to \mathbb{G}_m \times \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m}` is the
identity. -/
private theorem toTensor_comp_fromTensor :
    (toTensor R m).comp (fromTensor R m) = AlgHom.id R _ := by
  apply ConstantFormSimilitude.coordinateHopfAlgebra_algHom_ext
  rw [pointsMulEquiv_comp_fromTensor, toTensor, Algebra.TensorProduct.productMap_right,
    Algebra.TensorProduct.productMap_left, ← AlgHom.id_comp (toSymplectic R m),
    hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic,
    laurentEvalEquiv_symm_multiplierCoordinateMap, mul_assoc, ← map_mul, inv_mul_cancel, map_one,
    mul_one]

/-- The composite
$`\mathbb{G}_m \times \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m} \to \mathbb{G}_m \times \mathrm{Sp}_{2m}`
is the identity. -/
private theorem fromTensor_comp_toTensor :
    (fromTensor R m).comp (toTensor R m) = AlgHom.id R _ := by
  have hL : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft := by
    apply LaurentPolynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toTensor, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.productMap_left_apply, BialgHom.coe_toAlgHom,
      ← ofConv_toConv (fromTensor R m), ← multiplierPoints_pointsMulEquiv, multiplierPoints_apply,
      fromTensor, toConv_ofConv, MulEquiv.apply_symm_apply]
    simp
  have hR : ((fromTensor R m).comp (toTensor R m)).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
    apply GeneralLinear.quotient_algHom_ext
    rw [AlgHom.comp_assoc, toTensor, Algebra.TensorProduct.productMap_right,
      hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic, fromTensor, toConv_ofConv,
      MulEquiv.apply_symm_apply, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  -- `Algebra.TensorProduct.ext` states its second hypothesis after `AlgHom.restrictScalars R`,
  -- which does not change the underlying function, so `hR` is used pointwise.
  refine Algebra.TensorProduct.ext hL (AlgHom.ext fun x ↦ ?_)
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply] using
    DFunLike.congr_fun hR x

/-- *The coordinate ring of $`\mathrm{GSp}_{2m}` is $`R[T, T^{-1}] \otimes_R O(\mathrm{Sp}_{2m})`*:
the coordinate isomorphism of the isomorphism of {lean}`R`-schemes
$`\mathrm{GSp}_{2m} \cong \mathbb{G}_m \times \mathrm{Sp}_{2m}`,
$`(h, r) \mapsto (r, h \mu(r)^{-1})`, whose inverse is $`(r, g) \mapsto (g \mu(r), r)`. It is not an
isomorphism of groups. On the first factor it is the multiplier coordinate morphism
({forward}`tensorCoordinateAlgEquiv_comp_includeLeft`). -/
noncomputable def tensorCoordinateAlgEquiv :
    R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m ≃ₐ[R] coordinateHopfAlgebra R m :=
  AlgEquiv.ofAlgHom (toTensor R m) (fromTensor R m) (toTensor_comp_fromTensor R m)
    (fromTensor_comp_toTensor R m)

/-- On the Laurent factor, {name}`tensorCoordinateAlgEquiv` is the multiplier coordinate morphism:
the isomorphism $`\mathrm{GSp}_{2m} \cong \mathbb{G}_m \times \mathrm{Sp}_{2m}` lies over
$`\mathbb{G}_m`. -/
@[simp]
theorem tensorCoordinateAlgEquiv_comp_includeLeft :
    (tensorCoordinateAlgEquiv R m).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      ((multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom :
        R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R m) := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, toTensor,
    Algebra.TensorProduct.productMap_left]

/-- *On points, the $`\mathrm{Sp}_{2m}` component of
$`\mathrm{GSp}_{2m} \cong \mathbb{G}_m \times \mathrm{Sp}_{2m}` is $`(h, r) \mapsto h \mu(r)^{-1}`.*
-/
theorem hopfIdealPointsSubgroupMulEquiv_comp_tensorCoordinateAlgEquiv_includeRight
    {A : Type u} [CommRing A] [Algebra R A] (f : coordinateHopfAlgebra R m →ₐ[R] A) :
    (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
        (CommAlgCat.of R A) (toConv ((f.comp (tensorCoordinateAlgEquiv R m).toAlgHom).comp
          Algebra.TensorProduct.includeRight)) : GL (Fin (m + m)) A) =
      (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).1 *
        siegelCocharacterFin m (pointsMulEquiv R m A (toConv f) : GL (Fin (m + m)) A × Aˣ).2⁻¹ := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.toAlgHom_ofAlgHom, AlgHom.comp_assoc, toTensor,
    Algebra.TensorProduct.productMap_right]
  exact hopfIdealPointsSubgroupMulEquiv_comp_toSymplectic R m f

/-- *On points, the inverse of $`\mathrm{GSp}_{2m} \cong \mathbb{G}_m \times \mathrm{Sp}_{2m}` is
$`(r, g) \mapsto (g \mu(r), r)`*, for $`r` the unit given by the Laurent factor and $`g` the
symplectic matrix given by the $`\mathrm{Sp}_{2m}` factor. -/
theorem pointsMulEquiv_comp_tensorCoordinateAlgEquiv_symm {A : Type u} [CommRing A] [Algebra R A]
    (f : R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m →ₐ[R] A) :
    (pointsMulEquiv R m A (toConv (f.comp (tensorCoordinateAlgEquiv R m).symm.toAlgHom)) :
        GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinear.hopfIdealPointsSubgroupMulEquiv (m + m) (Symplectic.definingHopfIdeal R m)
          (CommAlgCat.of R A) (toConv (f.comp Algebra.TensorProduct.includeRight)) *
        siegelCocharacterFin m (laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)),
        laurentEvalEquiv.symm (f.comp Algebra.TensorProduct.includeLeft)) := by
  rw [tensorCoordinateAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.toAlgHom_ofAlgHom]
  exact pointsMulEquiv_comp_fromTensor R m f

/-- *The multiplier $`\nu : \mathrm{GSp}_{2m} \to \mathbb{G}_m` is faithfully flat*, over every
commutative ring. -/
theorem faithfullyFlat_multiplierCoordinateMap :
    (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hL : (algebraMap R[T;T⁻¹]
      (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hν :
      (multiplierCoordinateMap R (m + m) (JFin m R)).hom.toAlgHom.toRingHom =
      (tensorCoordinateAlgEquiv R m).toAlgHom.toRingHom.comp
        (algebraMap R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] Symplectic.coordinateHopfAlgebra R m)) := by
    rw [← tensorCoordinateAlgEquiv_comp_includeLeft]
    exact RingHom.ext fun x ↦ by simp [Algebra.TensorProduct.algebraMap_apply]
  rw [hν]
  exact hL.comp (RingHom.FaithfullyFlat.of_bijective (tensorCoordinateAlgEquiv R m).bijective)

/-- *The exact sequence $`1 \to \mathrm{Sp}_{2m} \to \mathrm{GSp}_{2m} \to \mathbb{G}_m \to 1`*:
over every commutative ring, the multiplier $`\nu : \mathrm{GSp}_{2m} \to \mathbb{G}_m` is
faithfully flat and the inclusion $`h \mapsto (h, 1)` identifies $`\mathrm{Sp}_{2m}` with its
scheme-theoretic kernel. -/
theorem isShortExact_multiplierCoordinateMap :
    CommHopfAlgCat.IsShortExact (multiplierCoordinateMap R (m + m) (JFin m R))
      (kernelInclusionCoordinateMap R (m + m) (JFin m R)) :=
  (ConstantFormSimilitude.isShortExact_multiplierCoordinateMap_iff R _ _).mpr
    (faithfullyFlat_multiplierCoordinateMap R m)

end Coordinate

end TauCeti.SymplecticSimilitude
