/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal
public import TauCeti.Algebra.Coalgebra.MonoidAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Comodules over an additive monoid algebra are gradings

Let $`R[\iota]` be the additive monoid algebra $`\operatorname{AddMonoidAlgebra}(R, \iota)`, with
its coalgebra structure in which every $`\operatorname{single}(i, 1)` is group-like. A right
$`R[\iota]`-comodule $`V` is the same thing as an $`\iota`-indexed internal direct sum decomposition
of the $`R`-module $`V`: the $`i`-th summand is the weight submodule
$`\operatorname{addWeightSpace}(R, \iota, V, i)` of the vectors $`v` with
$`\operatorname{coact}(v) = v \otimes \operatorname{single}(i, 1)`, and conversely a vector in the
$`i`-th summand of a decomposition coacts as $`v \mapsto v \otimes \operatorname{single}(i, 1)`.

For $`\iota = \mathbb{Z}`, $`R[\mathbb{Z}]` is the Laurent polynomial ring $`R[T;T^{-1}]`, the
coordinate Hopf algebra of the multiplicative group $`\mathbb{G}_m`, so this says that a
representation of $`\mathbb{G}_m` is the same as a $`\mathbb{Z}`-graded module, the degree-$`d` part
being where $`\mathbb{G}_m` acts through the character $`t \mapsto t^d`.

Only the coalgebra structure of $`R[\iota]` is used, so $`\iota` carries no operation. The
coalgebras $`R[\iota]` and $`\operatorname{MonoidAlgebra}(R, \iota)` agree
({name}`AddMonoidAlgebra.coalgEquivMonoidAlgebra`), and the results are obtained by corestricting
along this isomorphism from the multiplicative weight theory of
{module}`TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic` and
{module}`TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal`.

## Main definitions

* $`\operatorname{addWeightSpace}(R, \iota, V, i)`: the weight submodule of the vectors coacting as
  $`v \mapsto v \otimes \operatorname{single}(i, 1)`.
* {forward}`DirectSum.IsInternal.addMonoidAlgebraComodule`: the comodule structure of an internal
  direct sum, in which the $`i`-th summand has weight $`i`.
* {forward}`TauCeti.Comodule.addMonoidAlgebraEquiv`: the bijection between right
  $`R[\iota]`-comodule structures on $`V` and internal direct sum decompositions of $`V` indexed by
  $`\iota`.

## Main results

* {forward}`TauCeti.Comodule.isInternal_addWeightSpace`: *a comodule over $`R[\iota]` is the
  internal direct sum of its weight submodules.*
* {forward}`DirectSum.IsInternal.addWeightSpace_addMonoidAlgebraComodule`: the weight submodules of
  the comodule of a decomposition are its summands.
* {forward}`DirectSum.IsInternal.addMonoidAlgebraComodule_unique`: a coaction is determined by its
  values on the summands.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, I.2.11 (representations of
  diagonalizable groups as graded modules).
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, §2.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R : Type*) (ι : Type*) (V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

section WeightSpace

variable [Comodule R (AddMonoidAlgebra R ι) V]

/-- The {lean}`i`-weight submodule of a comodule over the additive monoid algebra $`R[\iota]`: the
vectors whose coaction is $`v \mapsto v \otimes \operatorname{single}(i, 1)`. -/
def addWeightSpace (i : ι) : Submodule R V where
  carrier := {v | coact (R := R) (C := AddMonoidAlgebra R ι) v =
    v ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, TensorProduct.smul_tmul']

variable {R ι V}

/-- Membership in a weight submodule is the coaction formula
$`\operatorname{coact}(v) = v \otimes \operatorname{single}(i, 1)`. -/
@[simp]
theorem mem_addWeightSpace {i : ι} {v : V} :
    v ∈ addWeightSpace R ι V i ↔
      coact (R := R) (C := AddMonoidAlgebra R ι) v = v ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R) :=
  Iff.rfl

omit [Comodule R (AddMonoidAlgebra R ι) V] in
/-- Tensoring {name}`AddMonoidAlgebra.coalgEquivMonoidAlgebra` with the identity of {lean}`V` is the
equivalence
{lean}`TensorProduct.congr (LinearEquiv.refl R V) (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv`.
-/
private theorem map_id_coalgEquivMonoidAlgebra :
    TensorProduct.map (LinearMap.id (M := V))
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom.toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl R V)
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).toLinearMap := by
  rw [TensorProduct.toLinearMap_congr, LinearEquiv.refl_toLinearMap,
    CoalgEquiv.toLinearEquiv_toLinearMap, CoalgHom.toLinearMap_eq_ofClass]

omit [Comodule R (AddMonoidAlgebra R ι) V] in
/-- Tensoring the inverse of {name}`AddMonoidAlgebra.coalgEquivMonoidAlgebra` with the identity of
{lean}`V` is the inverse of
{lean}`TensorProduct.congr (LinearEquiv.refl R V) (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv`.
-/
private theorem map_id_coalgEquivMonoidAlgebra_symm :
    TensorProduct.map (LinearMap.id (M := V))
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom.toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl R V)
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).symm.toLinearMap := by
  rw [TensorProduct.congr_symm, TensorProduct.toLinearMap_congr, LinearEquiv.refl_symm,
    LinearEquiv.refl_toLinearMap, ← CoalgEquiv.symm_toLinearEquiv,
    CoalgEquiv.toLinearEquiv_toLinearMap, CoalgHom.toLinearMap_eq_ofClass]

/-- Corestricting along {name}`AddMonoidAlgebra.coalgEquivMonoidAlgebra` keeps the weight
submodules: the weight submodules over $`R[\iota]` are those of the corresponding comodule over
{lean}`MonoidAlgebra R ι`. -/
theorem weightSpace_corestrict_coalgEquivMonoidAlgebra (i : ι) :
    letI : Comodule R (MonoidAlgebra R ι) V :=
      Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
    weightSpace R ι V i = addWeightSpace R ι V i := by
  let : Comodule R (MonoidAlgebra R ι) V :=
    Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
  ext v
  rw [mem_weightSpace, mem_addWeightSpace, corestrict_coact_apply,
    ← AddMonoidAlgebra.coalgEquivMonoidAlgebra_single (R := R) i 1, map_id_coalgEquivMonoidAlgebra]
  exact (TensorProduct.congr (LinearEquiv.refl R V)
    (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).injective.eq_iff' (by simp)

variable (R ι V)

/-- *A comodule over $`R[\iota]` is the internal direct sum of its weight submodules.* For
$`\iota = \mathbb{Z}`, this is the decomposition of a representation of $`\mathbb{G}_m` into the
parts on which $`\mathbb{G}_m` acts through a single character. -/
theorem isInternal_addWeightSpace [DecidableEq ι] :
    DirectSum.IsInternal (addWeightSpace R ι V) := by
  let : Comodule R (MonoidAlgebra R ι) V :=
    Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
  -- `isInternal_weightSpace` is stated with classical decidable equality on the index.
  convert isInternal_weightSpace R ι V
  exact funext fun i ↦
    (weightSpace_corestrict_coalgEquivMonoidAlgebra (R := R) (ι := ι) (V := V) i).symm

/-- The weight submodules of a comodule over $`R[\iota]` span it. -/
theorem iSup_addWeightSpace_eq_top : ⨆ i : ι, addWeightSpace R ι V i = ⊤ := by
  classical
  exact (isInternal_addWeightSpace R ι V).submodule_iSup_eq_top

end WeightSpace

end TauCeti.Comodule

namespace DirectSum.IsInternal

open TauCeti TauCeti.Comodule

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]
  {A : ι → Submodule R V}

/-- The comodule over $`R[\iota]` attached to an internal direct sum: a vector in the $`i`-th
summand coacts as $`v \mapsto v \otimes \operatorname{single}(i, 1)`. For $`\iota = \mathbb{Z}`,
this is the representation of $`\mathbb{G}_m` in which $`t` acts on the degree-$`d` part by $`t^d`.
-/
@[instance_reducible]
noncomputable def addMonoidAlgebraComodule (hA : IsInternal A) :
    Comodule R (AddMonoidAlgebra R ι) V :=
  letI := hA.monoidAlgebraComodule
  Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom

/-- The coaction on a vector in one of the summands.
Supply the weight explicitly when rewriting: the coaction of zero does not determine it. -/
theorem coact_addMonoidAlgebraComodule_of_mem (hA : IsInternal A) {i : ι} {v : V}
    (hv : v ∈ A i) :
    letI := hA.addMonoidAlgebraComodule
    coact (R := R) (C := AddMonoidAlgebra R ι) v = v ⊗ₜ[R] AddMonoidAlgebra.single i 1 := by
  let := hA.monoidAlgebraComodule
  simp [coact_monoidAlgebraComodule_of_mem hA hv]

/-- The comodule of an internal direct sum is corestricted from the multiplicative one. -/
private theorem coact_addMonoidAlgebraComodule (hA : IsInternal A) (v : V) :
    hA.addMonoidAlgebraComodule.coact v = TensorProduct.map LinearMap.id
      (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom.toLinearMap
        (hA.monoidAlgebraComodule.coact v) :=
  (rfl)

/-- Corestricting the comodule of an internal direct sum back to {lean}`MonoidAlgebra R ι` gives the
multiplicative comodule of the same decomposition. -/
private theorem corestrict_addMonoidAlgebraComodule (hA : IsInternal A) :
    (letI := hA.addMonoidAlgebraComodule;
      Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom) =
      hA.monoidAlgebraComodule := by
  let := hA.addMonoidAlgebraComodule
  ext v
  rw [corestrict_coact_apply, coact_addMonoidAlgebraComodule, map_id_coalgEquivMonoidAlgebra,
    map_id_coalgEquivMonoidAlgebra_symm]
  exact LinearEquiv.apply_symm_apply _ _

/-- The weight submodules of the comodule of an internal direct sum are its summands. -/
@[simp]
theorem addWeightSpace_addMonoidAlgebraComodule (hA : IsInternal A) (i : ι) :
    letI := hA.addMonoidAlgebraComodule
    addWeightSpace R ι V i = A i := by
  let := hA.addMonoidAlgebraComodule
  rw [← weightSpace_corestrict_coalgEquivMonoidAlgebra, corestrict_addMonoidAlgebraComodule,
    weightSpace_monoidAlgebraComodule]

/-- A coaction of $`R[\iota]` is determined by its values on the summands of an internal direct sum:
if it coacts on the $`i`-th summand as $`v \mapsto v \otimes \operatorname{single}(i, 1)`, it is
{name}`DirectSum.IsInternal.addMonoidAlgebraComodule`. -/
theorem addMonoidAlgebraComodule_unique (hA : IsInternal A)
    (c : Comodule R (AddMonoidAlgebra R ι) V)
    (hc : ∀ i, ∀ v ∈ A i, c.coact v = v ⊗ₜ[R] AddMonoidAlgebra.single i 1) :
    c = hA.addMonoidAlgebraComodule := by
  let := c
  have hmul : Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom =
      hA.monoidAlgebraComodule :=
    hA.monoidAlgebraComodule_unique
      (Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom)
      fun i v ↦ by simp [hc i v v.property]
  ext v
  rw [coact_addMonoidAlgebraComodule, ← hmul, corestrict_coact_apply,
    map_id_coalgEquivMonoidAlgebra, map_id_coalgEquivMonoidAlgebra_symm]
  exact (LinearEquiv.symm_apply_apply _ _).symm

end DirectSum.IsInternal

namespace TauCeti.Comodule

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]

/-- A comodule over $`R[\iota]` is the comodule of its own weight decomposition. -/
theorem addMonoidAlgebraComodule_isInternal_addWeightSpace
    [Comodule R (AddMonoidAlgebra R ι) V] :
    (isInternal_addWeightSpace R ι V).addMonoidAlgebraComodule =
      ‹Comodule R (AddMonoidAlgebra R ι) V› :=
  ((isInternal_addWeightSpace R ι V).addMonoidAlgebraComodule_unique _ fun _ _ ↦ id).symm

variable (R ι V) in
/-- *Comodules over $`R[\iota]` are {lean}`ι`-gradings.* Right $`R[\iota]`-comodule structures on
{lean}`V` correspond to internal direct sum decompositions of {lean}`V` indexed by {lean}`ι`, by
taking the weight submodules. For $`\iota = \mathbb{Z}`, representations of $`\mathbb{G}_m` on
{lean}`V` are $`\mathbb{Z}`-gradings of {lean}`V`. -/
noncomputable def addMonoidAlgebraEquiv :
    Comodule R (AddMonoidAlgebra R ι) V ≃ {A : ι → Submodule R V // DirectSum.IsInternal A} where
  toFun c := letI := c; ⟨addWeightSpace R ι V, isInternal_addWeightSpace R ι V⟩
  invFun A := A.property.addMonoidAlgebraComodule
  left_inv c := by
    let := c
    exact addMonoidAlgebraComodule_isInternal_addWeightSpace
  right_inv A := Subtype.ext <| funext A.property.addWeightSpace_addMonoidAlgebraComodule

/-- The grading attached to a comodule is its family of weight submodules. -/
@[simp]
theorem coe_addMonoidAlgebraEquiv_apply (c : Comodule R (AddMonoidAlgebra R ι) V) :
    (addMonoidAlgebraEquiv R ι V c : ι → Submodule R V) =
      letI := c; addWeightSpace R ι V :=
  (rfl)

/-- The comodule attached to a grading is {name}`DirectSum.IsInternal.addMonoidAlgebraComodule`. -/
@[simp]
theorem addMonoidAlgebraEquiv_symm_apply (A : {A : ι → Submodule R V // DirectSum.IsInternal A}) :
    (addMonoidAlgebraEquiv R ι V).symm A = A.property.addMonoidAlgebraComodule :=
  (rfl)

end TauCeti.Comodule
