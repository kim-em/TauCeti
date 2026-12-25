/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap
public import TauCeti.LinearAlgebra.Determinant.Dual
public import TauCeti.LinearAlgebra.Determinant.Pi.Basic
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines of finite families of maps

The determinant line of a linear map $`f : M \to N` with finite-dimensional kernel and cokernel is
$`\det f = \det(\ker f) \otimes (\det(\operatorname{coker} f))^*`. For two maps the direct sum
isomorphism $`\det (f \oplus g) \simeq \det f \otimes \det g`
({name}`LinearMap.detLineProdMapEquiv`) carries a Koszul sign, and exchanging $`f` and $`g` costs
$`(-1)^{\operatorname{ind}(f) \cdot \operatorname{ind}(g)}`
({name}`LinearMap.detLineProdMapEquiv_detLineCongr_prodComm`). This file constructs the isomorphism
$`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))` for a finite family of maps, ordered
by an enumeration of the family, and computes how it depends on that enumeration; when every index
is even it does not.

Through the pairing $`\det(V^*) \simeq (\det V)^*` ({name}`TauCeti.detLineDualEquiv`) and the
product isomorphism $`\det U \otimes \det W \simeq \det (U \times W)`
({name}`TauCeti.detLineProdEquiv`), the determinant line of $`f` is that of the single space
$`\ker f \times (\operatorname{coker} f)^*`:

$`\det f \simeq \det(\ker f \times (\operatorname{coker} f)^*)`
({forward}`LinearMap.detLineEquivProdDual`).

This space has dimension $`\dim \ker f + \dim \operatorname{coker} f`, which is even exactly when
the index $`\dim \ker f - \dim \operatorname{coker} f` is. For a finite family $`f i : M i \to N i`
the coordinatewise map {name}`LinearMap.piMap` applied to $`f` has kernel $`\forall i,\ \ker(f(i))`
and cokernel $`\forall i,\ \operatorname{coker}(f(i))` ({name}`LinearMap.kerPiMapEquiv`,
{name}`LinearMap.cokerPiMapEquiv`), and the dual of a finite product is the product of the duals, so

$`\ker(\operatorname{piMap}(f)) \times (\operatorname{coker}(\operatorname{piMap}(f)))^* \simeq \forall i,\ \ker(f(i)) \times (\operatorname{coker}(f(i)))^*`

({forward}`LinearMap.piKerProdDualEquiv`). For an enumeration $`e` of the index set, the ordered
determinant isomorphism of this product ({name}`TauCeti.detLinePiOrderedEquiv`) gives the *ordered
determinant line of a coordinatewise map*

$`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`
({forward}`LinearMap.detLinePiMapOrderedEquiv`),

with the unordered tensor product {name}`PiTensorProduct`. On pure tensors, after
$`\det(\operatorname{piMap}(f)) \simeq \det(\ker \times \operatorname{coker}^*)`, its inverse is the
exterior product of the images of the factors in the order of $`e`
({forward}`LinearMap.coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod`). Listing the
maps in another order multiplies it by the Koszul sign of the parities of their indices
({forward}`LinearMap.detLinePiMapOrderedEquiv_perm_trans`). For bijective maps it sends the
canonical generator $`1` of $`\det(\operatorname{piMap}(f))` to the tensor product of the canonical
generators of the $`\det(f(i))`
({forward}`LinearMap.detLinePiMapOrderedEquiv_detLineEquivOfBijective_symm_one`), so orientations of
invertible operators multiply.

When every $`f(i)` has even index, every factor $`\ker(f(i)) \times (\operatorname{coker}(f(i)))^*`
is even-dimensional, and the determinant line of the product is the tensor product of the
determinant lines of its factors over the unordered index set ({name}`TauCeti.detLinePiEquiv`). This
gives the *determinant line of a coordinatewise map of even index*
{forward}`LinearMap.detLinePiMapEquiv`, which is the ordered isomorphism of every enumeration
({forward}`LinearMap.detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv`).

In Taubes's count of pseudoholomorphic curves with point constraints, each component $`C` of a
configuration carries a normal operator together with evaluation at the constraint points on
$`C`; these operators have even index, and the configuration is an unordered set of components.
This isomorphism orients the product of their determinant lines without ordering the components.
For operators of arbitrary index, such as those on the pieces of a broken trajectory, the ordered
isomorphism orients the product once the pieces are ordered.

## Main declarations

* {forward}`LinearMap.detLineEquivProdDual`:
  $`\det f \simeq \det(\ker f \times (\operatorname{coker} f)^*)`, with value
  {forward}`LinearMap.coe_detLineEquivProdDual_tmul`.
* {forward}`LinearMap.map_fst_coe_detLineEquivProdDual`: for an onto map it is the identification
  $`\det f \simeq \det(\ker f)` ({name}`LinearMap.detLineEquivOfSurjective`), read in the first
  factor.
* {forward}`LinearMap.piKerProdDualEquiv`:
  $`\forall i,\ \ker(f(i)) \times (\operatorname{coker}(f(i)))^* \simeq \ker(\operatorname{piMap}(f)) \times (\operatorname{coker}(\operatorname{piMap}(f)))^*`.
* {forward}`LinearMap.detLinePiMapOrderedEquiv`: for an enumeration $`e` of the index set,
  $`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`.
* {forward}`LinearMap.detLinePiMapOrderedEquiv_perm_trans`: reordering the maps by $`\sigma`
  multiplies it by the Koszul sign of $`\sigma` on the parities of the indices.
* {forward}`LinearMap.detLinePiMapOrderedEquiv_detLineEquivOfBijective_symm_one`: compatibility with
  the canonical generators of bijective maps.
* {forward}`LinearMap.detLinePiMapEquiv`: for maps of even index, the order-free isomorphism
  $`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`, equal to the ordered one of every
  enumeration ({forward}`LinearMap.detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv`).
* {forward}`LinearMap.detLinePiMapOrderedEquiv_symm_tprod_ne_zero`,
  {forward}`LinearMap.detLinePiMapEquiv_symm_tprod_ne_zero`: they take tensor products of nonzero
  elements to nonzero elements.
* {forward}`LinearMap.coe_detLineEquivProdDual_detLinePiMapEquiv_symm_tprod`: the permutation law
  for maps of even index, its inverse on pure tensors as an exterior product in the order of any
  enumeration.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant line bundles).
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

section Single

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] (f : M →ₗ[K] N) [FiniteDimensional K (ker f)] [FiniteDimensional K (N ⧸ range f)]

/-- *The determinant line of a map as that of a single space.* For {lean}`f` with finite-dimensional
kernel and cokernel, $`\det f = \det(\ker f) \otimes (\det(\operatorname{coker} f))^*` is the
determinant line of $`\ker f \times (\operatorname{coker} f)^*`: the dual of the cokernel line is
the determinant line of the dual of the cokernel ({name}`TauCeti.detLineDualEquiv`), and the tensor
product of two determinant lines is that of the product ({name}`TauCeti.detLineProdEquiv`). Its
value is {forward}`LinearMap.coe_detLineEquivProdDual_tmul`. -/
def detLineEquivProdDual : f.detLine ≃ₗ[K] TauCeti.detLine K (ker f × Dual K (N ⧸ range f)) :=
  TensorProduct.congr (LinearEquiv.refl K _) (TauCeti.detLineDualEquiv K (N ⧸ range f)).symm ≪≫ₗ
    TauCeti.detLineProdEquiv K _ _

/-- {name}`LinearMap.detLineEquivProdDual` sends
$`(u_1 \land \cdots \land u_a) \otimes \langle\varphi_1 \land \cdots \land \varphi_c\rangle`, where
the second factor is the functional
$`\operatorname{detLineDualEquiv}(\varphi_1 \land \cdots \land \varphi_c)`
({name}`TauCeti.detLineDualEquiv`) on the cokernel line, to
$`(u_1, 0) \land \cdots \land (u_a, 0) \land (0, \varphi_1) \land \cdots \land (0, \varphi_c)`.
-/
@[simp]
theorem coe_detLineEquivProdDual_tmul (u : Fin (finrank K (ker f)) → ker f)
    (φ : Fin (finrank K (Dual K (N ⧸ range f))) → Dual K (N ⧸ range f)) :
    (f.detLineEquivProdDual (exteriorPower.ιMulti K _ u ⊗ₜ
        TauCeti.detLineDualEquiv K _ (exteriorPower.ιMulti K _ φ)) :
        ExteriorAlgebra K (ker f × Dual K (N ⧸ range f))) =
      ExteriorAlgebra.ιMulti K _
        (Fin.append (LinearMap.inl K _ _ ∘ u) (LinearMap.inr K _ _ ∘ φ)) := by
  simp [detLineEquivProdDual]

/-- The space $`\ker f \times (\operatorname{coker} f)^*` has dimension
$`\dim \ker f + \dim \operatorname{coker} f`. -/
theorem finrank_ker_prod_dual :
    finrank K (ker f × Dual K (N ⧸ range f)) = finrank K (ker f) + finrank K (N ⧸ range f) := by
  rw [Module.finrank_prod, Subspace.dual_finrank_eq]

/-- For a bijective map, {name}`LinearMap.detLineEquivProdDual` sends the canonical generator of
$`\det f` ({name}`LinearMap.detLineEquivOfBijective`) to the empty exterior product $`1` of the zero
space $`\ker f \times (\operatorname{coker} f)^*`. -/
theorem coe_detLineEquivProdDual_detLineEquivOfBijective_symm_one (hf : Function.Bijective f) :
    (f.detLineEquivProdDual ((detLineEquivOfBijective hf).symm 1) :
        ExteriorAlgebra K (ker f × Dual K (N ⧸ range f))) = 1 := by
  have hc := finrank_quotient_range_eq_zero_of_surjective hf.2
  have : IsEmpty (Fin (finrank K (N ⧸ range f))) := by
    rw [hc]
    infer_instance
  -- The functional pairing the empty exterior products of the cokernel and its dual is `1`.
  rw [detLineEquivOfBijective_symm_one hf 0
      (TauCeti.detLineDualEquiv K _ (exteriorPower.ιMulti K _ 0)) 0
      (by rw [TauCeti.detLineDualEquiv_ιMulti_ιMulti, Matrix.det_isEmpty]),
    coe_detLineEquivProdDual_tmul]
  simp [ExteriorAlgebra.ιMulti_apply, finrank_ker_eq_zero_of_injective hf.1, hc]

variable {f} in
/-- *{name}`LinearMap.detLineEquivProdDual` of an onto map.* For an onto map {lean}`f`, the cokernel
is zero, and the identification $`\det f \simeq \det(\ker f \times (\operatorname{coker} f)^*)`
({name}`LinearMap.detLineEquivProdDual`), read in the exterior algebra of {lean}`ker f` through the
first projection, is the identification $`\det f \simeq \det(\ker f)`
({name}`LinearMap.detLineEquivOfSurjective`). -/
theorem map_fst_coe_detLineEquivProdDual (hf : Function.Surjective f) (x : f.detLine) :
    ExteriorAlgebra.map (fst K (ker f) (Dual K (N ⧸ range f)))
        (f.detLineEquivProdDual x : ExteriorAlgebra K (ker f × Dual K (N ⧸ range f))) =
      (detLineEquivOfSurjective hf x : ExteriorAlgebra K (ker f)) := by
  have hc := finrank_quotient_range_eq_zero_of_surjective hf
  have hd : finrank K (Dual K (N ⧸ range f)) = 0 := by rw [Subspace.dual_finrank_eq, hc]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul a φ =>
    -- Write `a` and the functional `φ` on the cokernel line through exterior products of bases;
    -- the dual of the zero cokernel contributes the empty exterior product.
    obtain ⟨b, rfl⟩ := (TauCeti.detLineDualEquiv K (N ⧸ range f)).surjective φ
    obtain ⟨s, rfl⟩ := (Module.finBasis K (ker f)).exists_smul_ιMulti_eq a
    obtain ⟨t, rfl⟩ := (Module.finBasis K (Dual K (N ⧸ range f))).exists_smul_ιMulti_eq b
    have : IsEmpty (Fin (finrank K (N ⧸ range f))) := by rw [hc]; infer_instance
    rw [map_smul, smul_tmul_smul, map_smul, map_smul, Submodule.coe_smul, map_smul,
      coe_detLineEquivProdDual_tmul, ExteriorAlgebra.map_apply_ιMulti,
      detLineEquivOfSurjective_tmul_ιMulti hf _ _ 0, TauCeti.detLineDualEquiv_ιMulti_ιMulti,
      Matrix.det_isEmpty, one_smul, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe]
    congr 1
    convert TauCeti.ExteriorAlgebra.ιMulti_append_of_eq_zero_right hd (finBasis K (ker f)) 0
      using 2
    funext i
    induction i using Fin.addCases <;> simp

end Single

section PiCommRing

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  (f : ∀ i, M i →ₗ[R] N i)

/-- The space $`\ker \times \operatorname{coker}^*` of a coordinatewise map is the product of those
of its components: {lean}`ker (piMap f) ≃ ∀ i, ker (f i)` ({name}`LinearMap.kerPiMapEquiv`), and the
dual of
$`\operatorname{coker}(\operatorname{piMap}(f)) \simeq \forall i,\ \operatorname{coker}(f(i))`
({name}`LinearMap.cokerPiMapEquiv`) is the product of the duals ({name}`LinearMap.lsum`). -/
def piKerProdDualEquiv :
    ((i : ι) → ker (f i) × Dual R (N i ⧸ range (f i))) ≃ₗ[R]
      ker (piMap f) × Dual R (((i : ι) → N i) ⧸ range (piMap f)) :=
  TauCeti.LinearEquiv.arrowProdEquivProdArrow R _ _ ≪≫ₗ
    (kerPiMapEquiv f).symm.prodCongr
      (LinearMap.lsum R (fun i ↦ N i ⧸ range (f i)) R ≪≫ₗ (cokerPiMapEquiv f).dualMap)

@[simp]
theorem coe_piKerProdDualEquiv_apply_fst (x : (i : ι) → ker (f i) × Dual R (N i ⧸ range (f i))) :
    ((piKerProdDualEquiv f x).1 : (i : ι) → M i) = fun i ↦ ((x i).1 : M i) := by
  simp [piKerProdDualEquiv]

/-- The functional component of {name}`LinearMap.piKerProdDualEquiv` evaluates on the class of
{lean}`y` to the sum over $`i` of the $`i`th functional on the class of $`y(i)`. -/
@[simp]
theorem piKerProdDualEquiv_apply_snd_mk (x : (i : ι) → ker (f i) × Dual R (N i ⧸ range (f i)))
    (y : (i : ι) → N i) :
    (piKerProdDualEquiv f x).2 (Submodule.Quotient.mk y) =
      ∑ i, (x i).2 (Submodule.Quotient.mk (y i)) := by
  simp [piKerProdDualEquiv]

end PiCommRing

section Pi

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
  (f : ∀ i, M i →ₗ[K] N i)

variable [∀ i, FiniteDimensional K (ker (f i))] [∀ i, FiniteDimensional K (N i ⧸ range (f i))]
  {n : ℕ}

/-- *The ordered determinant line of a coordinatewise map.* Let $`f i : M i \to N i` be a finite
family of maps with finite-dimensional kernels and cokernels, and {lean}`e : Fin n ≃ ι` an
enumeration of the index set. Then the determinant line of {lean}`piMap f` is the tensor product of
the determinant lines of the $`f(i)`:
$`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`. It is assembled from
$`\det(f(i)) \simeq \det(\ker \times \operatorname{coker}^*)`
({name}`LinearMap.detLineEquivProdDual`), the ordered determinant isomorphism of products
({name}`TauCeti.detLinePiOrderedEquiv`) and the splitting {name}`LinearMap.piKerProdDualEquiv`. Its
inverse on pure tensors is
{forward}`LinearMap.coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod`; changing the
enumeration changes it by a Koszul sign ({forward}`LinearMap.detLinePiMapOrderedEquiv_perm_trans`).
-/
def detLinePiMapOrderedEquiv (e : Fin n ≃ ι) : (piMap f).detLine ≃ₗ[K] ⨂[K] i, (f i).detLine :=
  ((PiTensorProduct.congr fun i ↦ (f i).detLineEquivProdDual) ≪≫ₗ
    TauCeti.detLinePiOrderedEquiv K _ e ≪≫ₗ
    (piKerProdDualEquiv f).detLineCongr ≪≫ₗ (piMap f).detLineEquivProdDual.symm).symm

/-- The inverse of {name}`LinearMap.detLinePiMapOrderedEquiv` on a pure tensor $`\bigotimes_i x_i`,
after $`\det(\operatorname{piMap}(f)) \simeq \det(\ker \times \operatorname{coker}^*)`: the image
under {name}`LinearMap.piKerProdDualEquiv` of the {name}`TauCeti.detLinePiOrderedEquiv` image of the
family of the $`\det(\ker(f(i)) \times \operatorname{coker}(f(i))^*)` images of the $`x_i`. -/
theorem detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod (e : Fin n ≃ ι)
    (x : (i : ι) → (f i).detLine) :
    (piMap f).detLineEquivProdDual ((detLinePiMapOrderedEquiv f e).symm (⨂ₜ[K] i, x i)) =
      (piKerProdDualEquiv f).detLineCongr (TauCeti.detLinePiOrderedEquiv K _ e
        (⨂ₜ[K] i, (f i).detLineEquivProdDual (x i))) := by
  simp [detLinePiMapOrderedEquiv]

/-- The inverse of {name}`LinearMap.detLinePiMapOrderedEquiv` sends $`\bigotimes_i x_i` to the
element of $`\det(\operatorname{piMap}(f)) \simeq \det(\ker \times \operatorname{coker}^*)` which,
in the exterior algebra of
$`\ker(\operatorname{piMap}(f)) \times (\operatorname{coker}(\operatorname{piMap}(f)))^*`, is the
image under {name}`LinearMap.piKerProdDualEquiv` of the exterior product of the images of the
$`\det(\ker(f(i)) \times \operatorname{coker}(f(i))^*)` images of the $`x_i` under the inclusions of
the factors, taken in the order of {lean}`e`. -/
theorem coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod (e : Fin n ≃ ι)
    (x : (i : ι) → (f i).detLine) :
    ((piMap f).detLineEquivProdDual ((detLinePiMapOrderedEquiv f e).symm (⨂ₜ[K] i, x i)) :
        ExteriorAlgebra K (ker (piMap f) × Dual K (((i : ι) → N i) ⧸ range (piMap f)))) =
      ExteriorAlgebra.map (piKerProdDualEquiv f).toLinearMap
        (List.ofFn fun k ↦ ExteriorAlgebra.map
          (LinearMap.single K (fun i ↦ ker (f i) × Dual K (N i ⧸ range (f i))) (e k))
          ((f (e k)).detLineEquivProdDual (x (e k)) : ExteriorAlgebra K _)).prod := by
  rw [detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod, LinearEquiv.coe_detLineCongr,
    TauCeti.coe_detLinePiOrderedEquiv_tprod]

/-- The ordered splitting of the determinant line of a coordinatewise map takes the tensor product
of nonzero elements of the determinant lines of the factors back to a nonzero element. -/
theorem detLinePiMapOrderedEquiv_symm_tprod_ne_zero (e : Fin n ≃ ι) {x : (i : ι) → (f i).detLine}
    (hx : ∀ i, x i ≠ 0) : (detLinePiMapOrderedEquiv f e).symm (⨂ₜ[K] i, x i) ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (PiTensorProduct.tprod_ne_zero hx)

/-- *The permutation law of ordered determinant lines of maps.* Listing the maps in the order
$`e (\sigma 0), \ldots, e (\sigma (n - 1))` instead of $`e 0, \ldots, e (n - 1)` multiplies the
ordered determinant isomorphism by the Koszul sign {name}`Equiv.Perm.koszulSign` of {lean}`σ` for
the numbers $`\dim \ker(f(i)) + \dim \operatorname{coker}(f(i))`, whose parities are those of the
indices: the product of the signs $`(-1)^{\operatorname{ind}(f(i)) \cdot \operatorname{ind}(f(j))}`
over the pairs of maps whose order {lean}`σ` reverses. -/
theorem detLinePiMapOrderedEquiv_perm_trans (σ : Equiv.Perm (Fin n)) (e : Fin n ≃ ι)
    (x : (piMap f).detLine) :
    detLinePiMapOrderedEquiv f (σ.trans e) x =
      ((σ.koszulSign fun k ↦
          finrank K (ker (f (e k))) + finrank K (N (e k) ⧸ range (f (e k))) : ℤ) : K) •
        detLinePiMapOrderedEquiv f e x := by
  simp only [detLinePiMapOrderedEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    TauCeti.detLinePiOrderedEquiv_symm_perm_trans, finrank_ker_prod_dual, map_smul]

/-- *Orientations of invertible maps multiply.* For bijective maps, the ordered isomorphism
{name}`LinearMap.detLinePiMapOrderedEquiv` sends the canonical generator of
$`\det(\operatorname{piMap}(f))` to the tensor product of the canonical generators of the
$`\det(f(i))` ({name}`LinearMap.detLineEquivOfBijective`), whatever the enumeration. -/
theorem detLinePiMapOrderedEquiv_detLineEquivOfBijective_symm_one
    (hf : ∀ i, Function.Bijective (f i)) (e : Fin n ≃ ι) :
    detLinePiMapOrderedEquiv f e ((detLineEquivOfBijective (Function.Bijective.piMap hf)).symm 1) =
      ⨂ₜ[K] i, (detLineEquivOfBijective (hf i)).symm 1 := by
  rw [← LinearEquiv.eq_symm_apply]
  refine (piMap f).detLineEquivProdDual.injective (Subtype.ext ?_)
  rw [coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod f e,
    coe_detLineEquivProdDual_detLineEquivOfBijective_symm_one (piMap f) (.piMap hf)]
  simp [coe_detLineEquivProdDual_detLineEquivOfBijective_symm_one]

omit [Fintype ι] [DecidableEq ι] in
/-- If $`\dim \ker(f(i)) + \dim \operatorname{coker}(f(i))` is even, so is the dimension of the
space $`\ker(f(i)) \times (\operatorname{coker}(f(i)))^*` whose determinant line is that of
{lean}`f i`. -/
theorem even_finrank_ker_prod_dual
    (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i)))) (i : ι) :
    Even (finrank K (ker (f i) × Dual K (N i ⧸ range (f i)))) := by
  rw [finrank_ker_prod_dual]
  exact h i

/-- *The determinant line of a coordinatewise map of even index.* Let $`f i : M i \to N i` be a
finite family of maps with finite-dimensional kernels and cokernels, each of even index, i.e. with
$`\dim \ker(f(i)) + \dim \operatorname{coker}(f(i))` even. Then the determinant line of
{lean}`piMap f` is the tensor product of the determinant lines of the $`f(i)` over the unordered
index set: $`\det(\operatorname{piMap}(f)) \simeq \bigotimes_i \det(f(i))`. It is assembled from
$`\det(f(i)) \simeq \det(\ker \times \operatorname{coker}^*)`
({name}`LinearMap.detLineEquivProdDual`), the order-free isomorphism of determinant lines of
products of even-dimensional spaces ({name}`TauCeti.detLinePiEquiv`), and the splitting
{name}`LinearMap.piKerProdDualEquiv`. It is the ordered isomorphism of every enumeration of the
index set ({forward}`LinearMap.detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv`). -/
def detLinePiMapEquiv (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i)))) :
    (piMap f).detLine ≃ₗ[K] ⨂[K] i, (f i).detLine :=
  ((PiTensorProduct.congr fun i ↦ (f i).detLineEquivProdDual) ≪≫ₗ
    TauCeti.detLinePiEquiv K _ (even_finrank_ker_prod_dual f h) ≪≫ₗ
    (piKerProdDualEquiv f).detLineCongr ≪≫ₗ (piMap f).detLineEquivProdDual.symm).symm

/-- For maps of even index, the order-free isomorphism {name}`LinearMap.detLinePiMapEquiv` is the
ordered determinant isomorphism of every enumeration of the index set. -/
theorem detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv
    (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i)))) (e : Fin n ≃ ι) :
    detLinePiMapEquiv f h = detLinePiMapOrderedEquiv f e := by
  rw [detLinePiMapEquiv, detLinePiMapOrderedEquiv,
    TauCeti.detLinePiEquiv_eq_detLinePiOrderedEquiv K _ _ e]

/-- The order-free splitting of the determinant line of a coordinatewise map of even index takes
the tensor product of nonzero elements of the determinant lines of the factors back to a nonzero
element. -/
theorem detLinePiMapEquiv_symm_tprod_ne_zero
    (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i))))
    {x : (i : ι) → (f i).detLine} (hx : ∀ i, x i ≠ 0) :
    (detLinePiMapEquiv f h).symm (⨂ₜ[K] i, x i) ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (PiTensorProduct.tprod_ne_zero hx)

/-- *The permutation law for maps of even index.* The inverse of {name}`LinearMap.detLinePiMapEquiv`
sends $`\bigotimes_i x_i` to the element of
$`\det(\operatorname{piMap}(f)) \simeq \det(\ker \times \operatorname{coker}^*)` which, in the
exterior algebra of
$`\ker(\operatorname{piMap}(f)) \times (\operatorname{coker}(\operatorname{piMap}(f)))^*`, is the
image under {name}`LinearMap.piKerProdDualEquiv` of the exterior product of the images of the
$`\det(\ker(f(i)) \times \operatorname{coker}(f(i))^*)` images of the $`x_i` under the inclusions of
the factors, taken in the order of any enumeration {lean}`e` of the index set. In particular this
product does not depend on {lean}`e`. -/
theorem coe_detLineEquivProdDual_detLinePiMapEquiv_symm_tprod
    (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i))))
    (x : (i : ι) → (f i).detLine) (e : Fin n ≃ ι) :
    ((piMap f).detLineEquivProdDual ((detLinePiMapEquiv f h).symm (⨂ₜ[K] i, x i)) :
        ExteriorAlgebra K (ker (piMap f) × Dual K (((i : ι) → N i) ⧸ range (piMap f)))) =
      ExteriorAlgebra.map (piKerProdDualEquiv f).toLinearMap
        (List.ofFn fun k ↦ ExteriorAlgebra.map
          (LinearMap.single K (fun i ↦ ker (f i) × Dual K (N i ⧸ range (f i))) (e k))
          ((f (e k)).detLineEquivProdDual (x (e k)) : ExteriorAlgebra K _)).prod := by
  rw [detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv f h e,
    coe_detLineEquivProdDual_detLinePiMapOrderedEquiv_symm_tprod]

/-- *Orientations of invertible maps multiply.* For bijective maps of even index (index zero),
{name}`LinearMap.detLinePiMapEquiv` sends the canonical generator of
$`\det(\operatorname{piMap}(f))` to the tensor product of the canonical generators of the
$`\det(f(i))` ({name}`LinearMap.detLineEquivOfBijective`). -/
theorem detLinePiMapEquiv_detLineEquivOfBijective_symm_one
    (h : ∀ i, Even (finrank K (ker (f i)) + finrank K (N i ⧸ range (f i))))
    (hf : ∀ i, Function.Bijective (f i)) :
    detLinePiMapEquiv f h ((detLineEquivOfBijective (Function.Bijective.piMap hf)).symm 1) =
      ⨂ₜ[K] i, (detLineEquivOfBijective (hf i)).symm 1 := by
  rw [detLinePiMapEquiv_eq_detLinePiMapOrderedEquiv f h (Fintype.equivFin ι).symm]
  exact detLinePiMapOrderedEquiv_detLineEquivOfBijective_symm_one f hf _

end Pi

end LinearMap
