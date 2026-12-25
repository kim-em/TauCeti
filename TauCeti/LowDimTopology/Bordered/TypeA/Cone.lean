/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Bordered.TypeA.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact triangle of the box tensor product with a mapping cone

A homomorphism $`F` from a type $`D` structure $`N` to a type $`D` structure $`N'` has a mapping
cone {name}`TauCeti.TypeDStructure.cone`, the type $`D` structure on the generators $`X \oplus X'`
with coefficient matrix $`\operatorname{fromBlocks}(\delta, F, 0, \delta')`. Pairing with a type
$`A` module $`M` turns it into the mapping cone of the chain map
$`T_F : M \boxtimes N \to M \boxtimes N'` induced by $`F`
({name}`TauCeti.TypeDStructure.typeABoxMap`), whose homology fits into an exact triangle. This is
how bordered Floer homology deduces exact triangles of Floer homology, such as the surgery exact
triangle, from homotopy equivalences of type $`D` structures with mapping cones.

* *The box tensor differential of a mapping cone.* On a row vector {forward_lean}`Sum.elim a b` with
  components $`a : X \to M` and $`b : X' \to M`, the box tensor differential of the cone is
  {name}`Sum.elim` applied to $`\partial a` and $`T_F a + \partial' b`, when the operations of the
  matrix module of $`X \oplus X'` along $`\operatorname{fromBlocks}(\delta, F, 0, \delta')` vanish
  from some arity on ({forward}`TauCeti.TypeDStructure.typeABoxDifferential_cone_sumElim`).
* *The box tensor product over the idempotents.* A row vector lies in
  $`M \otimes \operatorname{cone}(F)` exactly when its two components lie in $`M \otimes N` and
  $`M \otimes N'` ({forward}`TauCeti.TypeDStructure.mem_typeABoxTensor_cone_iff`), so
  $`M \otimes \operatorname{cone}(F) \simeq (M \otimes N) \times (M \otimes N')`
  ({forward}`TauCeti.TypeDStructure.typeABoxTensorConeEquiv`). For a strictly unital bounded module
  whose idempotents are cycles, over a ring of characteristic two, this identifies the box tensor
  differential of the cone with the mapping cone {name}`LinearMap.mappingCone` of the restriction of
  $`T_F` to the box tensor products over the idempotents
  ({name}`TauCeti.TypeDStructure.typeABoxTensorMap`)
  ({forward}`TauCeti.TypeDStructure.typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential`).
* *The exact triangle.* Consequently the maps induced on homology by $`T_F`, by the inclusion
  $`b \mapsto \operatorname{Sum.elim}(0, b)` of $`M \otimes N'` into
  $`M \otimes \operatorname{cone}(F)` ({forward}`TauCeti.TypeDStructure.typeABoxTensorConeInr`), and
  by the projection {lean}`fun φ ↦ φ ∘ Sum.inl` of $`M \otimes \operatorname{cone}(F)` onto
  $`M \otimes N`
  ({forward}`TauCeti.TypeDStructure.typeABoxTensorConeFst`) form an exact triangle

  $`H(M \boxtimes N) \to H(M \boxtimes N') \to H(M \boxtimes \operatorname{cone}(F)) \to H(M \boxtimes N)`

  ({forward}`TauCeti.TypeDStructure.exact_typeABoxTensor_cone`), by the exact triangle of a mapping
  cone of differential modules ({name}`LinearMap.exact_homologyMap_homologyMap_inr`).
* *Structures homotopy equivalent to a cone.* If a type $`D` structure $`N''` is homotopy equivalent
  to the cone, by homomorphisms $`P_0 : N'' \to \operatorname{cone}(F)` and
  $`Q_0 : \operatorname{cone}(F) \to N''` with $`\partial H_0 = P_0 Q_0 + 1` and
  $`\partial H_0' = Q_0 P_0 + 1`, the homology of $`M \boxtimes N''` takes the place of that of the
  cone ({name}`TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`): the maps induced by $`T_F`, by
  $`T_{Q_0}` after the inclusion, and by the projection after $`T_{P_0}` form an exact triangle
  $`H(M \boxtimes N) \to H(M \boxtimes N') \to H(M \boxtimes N'') \to H(M \boxtimes N)`
  ({forward}`TauCeti.TypeDStructure.exact_typeABoxTensor_of_homotopyEquiv_cone`).

The bounded module hypothesis, that the operations $`m_{k+1}` of $`M` vanish for large $`k`, makes
the box tensor products with every type $`D` structure finite sums; the type $`D` structures need
not be bounded, as for the type $`D` structure of the $`\infty`-framed solid torus, whose generator
carries a coefficient of itself.

## Main definitions

* {forward}`TauCeti.TypeDStructure.typeABoxTensorConeEquiv`:
  $`M \otimes \operatorname{cone}(F) \simeq (M \otimes N) \times (M \otimes N')`.
* {forward}`TauCeti.TypeDStructure.typeABoxTensorConeInr`,
  {forward}`TauCeti.TypeDStructure.typeABoxTensorConeFst`: the inclusion of $`M \otimes N'` into
  $`M \otimes \operatorname{cone}(F)` and the projection of $`M \otimes \operatorname{cone}(F)` onto
  $`M \otimes N`.

## Main results

* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_cone_sumElim`: the box tensor differential
  of a mapping cone.
* {forward}`TauCeti.TypeDStructure.typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential`: over
  the idempotents it is the mapping cone of $`T_F`.
* {forward}`TauCeti.TypeDStructure.exact_typeABoxTensor_cone`: the exact triangle of homologies.
* {forward}`TauCeti.TypeDStructure.exact_typeABoxTensor_of_homotopyEquiv_cone`: the exact triangle
  for a type $`D` structure homotopy equivalent to the cone.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product and its functoriality) and Chapter 11 (the surgery exact
  triangle, deduced from a homotopy equivalence of type $`D` structures with a mapping cone).
* C. Weibel, _An Introduction to Homological Algebra_, Section 1.5 (mapping cones and their long
  exact sequences).
-/

public section

open Finset

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X X' : Type*} [Fintype X] [Fintype X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M} {F : Matrix X X' A} {hF : F ∈ morphisms N N'}
  {hF' : morphismDifferential N N' F = 0}

/-! ### The box tensor differential of a mapping cone -/

section Differential

variable [DecidableEq X] [DecidableEq X'] {K : ℕ}

/-- *The box tensor differential of a mapping cone.* When the operations of the matrix module of
$`X \oplus X'` along $`\operatorname{fromBlocks}(\delta, F, 0, \delta')` vanish from some arity on,
the box tensor differential of the mapping cone of {lean}`F` sends the row vector
{lean}`Sum.elim a b` to {name}`Sum.elim` applied to $`\partial a` and $`T_F a + \partial' b`. -/
theorem typeABoxDifferential_cone_sumElim
    (hK : ∀ n, K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0)
    (a : X → M) (b : X' → M) :
    (cone N N' F hF hF').typeABoxDifferential Mm (Sum.elim a b) =
      Sum.elim (N.typeABoxDifferential Mm a)
        (typeABoxMap N N' Mm F a + N'.typeABoxDifferential Mm b) := by
  have hC : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 :=
    fun n hn => by rw [UngradedAInfinityRightModule.matrix_act]; exact hK n hn
  funext w
  rcases w with z | z
  · rw [typeABoxDifferential_def, cone_coeff, twistedDifferential_fromBlocks_apply_inl hC,
      Sum.elim_comp_inl, Sum.elim_inl]
  · rw [typeABoxDifferential_def, cone_coeff, twistedDifferential_fromBlocks_apply_inr hC,
      Sum.elim_inr, Pi.add_apply]

/-- *The box tensor differential of a mapping cone, for a bounded module.* If the operations
$`m_{k+1}` of {lean}`M` vanish for $`k \ge K`, the box tensor differential of the mapping cone of
{lean}`F` sends {lean}`Sum.elim a b` to {name}`Sum.elim` applied to $`\partial a` and
$`T_F a + \partial' b`. -/
theorem typeABoxDifferential_cone_sumElim_of_act_eq_zero (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (a : X → M) (b : X' → M) :
    (cone N N' F hF hF').typeABoxDifferential Mm (Sum.elim a b) =
      Sum.elim (N.typeABoxDifferential Mm a)
        (typeABoxMap N N' Mm F a + N'.typeABoxDifferential Mm b) :=
  typeABoxDifferential_cone_sumElim (K := K) (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]) a b

end Differential

/-! ### The box tensor product of a mapping cone over the idempotents -/

/-- A row vector lies in the box tensor product of {lean}`M` with the mapping cone of {lean}`F` over
the idempotents exactly when its components on {lean}`X` and on {lean}`X'` lie in $`M \otimes N` and
$`M \otimes N'`. -/
theorem mem_typeABoxTensor_cone_iff {φ : X ⊕ X' → M} :
    φ ∈ (cone N N' F hF hF').typeABoxTensor Mm ↔
      φ ∘ Sum.inl ∈ N.typeABoxTensor Mm ∧ φ ∘ Sum.inr ∈ N'.typeABoxTensor Mm := by
  simp [Sum.forall]

variable (N N' Mm F hF hF') in
/-- The box tensor product of {lean}`M` with the mapping cone of {lean}`F` over the idempotents is
the product $`(M \otimes N) \times (M \otimes N')`, by the components of a row vector on {lean}`X`
and on {lean}`X'`. -/
noncomputable def typeABoxTensorConeEquiv :
    (cone N N' F hF hF').typeABoxTensor Mm ≃ₗ[R] N.typeABoxTensor Mm × N'.typeABoxTensor Mm where
  toFun φ := (⟨φ.val ∘ Sum.inl, (mem_typeABoxTensor_cone_iff.1 φ.property).1⟩,
    ⟨φ.val ∘ Sum.inr, (mem_typeABoxTensor_cone_iff.1 φ.property).2⟩)
  invFun x := ⟨Sum.elim x.1 x.2, mem_typeABoxTensor_cone_iff.2 ⟨x.1.property, x.2.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext (Sum.elim_comp_inl_inr φ.val)
  right_inv _ := rfl

@[simp]
theorem coe_typeABoxTensorConeEquiv_apply_fst (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF' φ).1 : X → M) = φ.val ∘ Sum.inl :=
  (rfl)

@[simp]
theorem coe_typeABoxTensorConeEquiv_apply_snd (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF' φ).2 : X' → M) = φ.val ∘ Sum.inr :=
  (rfl)

@[simp]
theorem coe_typeABoxTensorConeEquiv_symm_apply
    (x : N.typeABoxTensor Mm × N'.typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF').symm x : X ⊕ X' → M) = Sum.elim x.1 x.2 :=
  (rfl)

variable (N N' Mm F hF hF') in
/-- The inclusion {lean}`fun b : X' → M ↦ Sum.elim (0 : X → M) b` of $`M \otimes N'` into the box
tensor product of {lean}`M` with the mapping cone of {lean}`F` over the idempotents. -/
noncomputable def typeABoxTensorConeInr :
    N'.typeABoxTensor Mm →ₗ[R] (cone N N' F hF hF').typeABoxTensor Mm :=
  (typeABoxTensorConeEquiv N N' Mm F hF hF').symm.toLinearMap ∘ₗ
    LinearMap.inr R (N.typeABoxTensor Mm) (N'.typeABoxTensor Mm)

@[simp]
theorem coe_typeABoxTensorConeInr_apply (b : N'.typeABoxTensor Mm) :
    (typeABoxTensorConeInr N N' Mm F hF hF' b : X ⊕ X' → M) = Sum.elim (0 : X → M) b :=
  (rfl)

variable (N N' Mm F hF hF') in
/-- The projection {lean}`fun φ : X ⊕ X' → M ↦ φ ∘ Sum.inl` of the box tensor product of {lean}`M`
with the mapping cone of {lean}`F` over the idempotents onto $`M \otimes N`. -/
noncomputable def typeABoxTensorConeFst :
    (cone N N' F hF hF').typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm :=
  LinearMap.fst R (N.typeABoxTensor Mm) (N'.typeABoxTensor Mm) ∘ₗ
    (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap

@[simp]
theorem coe_typeABoxTensorConeFst_apply (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    (typeABoxTensorConeFst N N' Mm F hF hF' φ : X → M) = φ.val ∘ Sum.inl :=
  (rfl)

section StrictUnit

variable [DecidableEq X] [DecidableEq X'] [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0)

variable {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)

include hK in
/-- *The box tensor product with a mapping cone is the mapping cone of the induced map.* For a
strictly unital module whose operations $`m_{k+1}` vanish for $`k \ge K` and whose idempotents are
cycles, over a ring of characteristic two, the identification
$`M \otimes \operatorname{cone}(F) \simeq (M \otimes N) \times (M \otimes N')` carries the box
tensor differential of the cone to the mapping cone
$`(a, b) \mapsto (-\partial a, T_F a + \partial' b)` of $`T_F`. -/
theorem typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential :
    (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap ∘ₗ
        (cone N N' F hF hF').typeABoxTensorDifferential hMm hι =
      LinearMap.mappingCone (N.typeABoxTensorDifferential hMm hι)
          (N'.typeABoxTensorDifferential hMm hι)
          (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF)) ∘ₗ
        (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap := by
  refine LinearMap.ext fun φ => ?_
  have hφ : φ.val = Sum.elim (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr φ.val).symm
  have h := typeABoxDifferential_cone_sumElim_of_act_eq_zero (hF := hF) (hF' := hF') hK
    (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr)
  rw [← hφ] at h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      coe_typeABoxTensorConeEquiv_apply_fst, coe_typeABoxTensorDifferential_apply,
      LinearMap.mappingCone_apply, Submodule.coe_neg]
    rw [h, Sum.elim_comp_inl, neg_eq_self_of_charTwo R]
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      coe_typeABoxTensorConeEquiv_apply_snd, coe_typeABoxTensorDifferential_apply,
      LinearMap.mappingCone_apply, Submodule.coe_add, coe_typeABoxTensorMap_apply]
    rw [h, Sum.elim_comp_inr, coe_typeABoxTensorConeEquiv_apply_fst]

include hK in
/-- The inclusion of $`M \otimes N'` into the box tensor product with the mapping cone is a chain
map, for a strictly unital bounded module. -/
theorem typeABoxTensorConeInr_comp_typeABoxTensorDifferential :
    typeABoxTensorConeInr N N' Mm F hF hF' ∘ₗ N'.typeABoxTensorDifferential hMm hι =
      (cone N N' F hF hF').typeABoxTensorDifferential hMm hι ∘ₗ
        typeABoxTensorConeInr N N' Mm F hF hF' := by
  refine LinearMap.ext fun b => Subtype.ext ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorConeInr_apply,
    coe_typeABoxTensorDifferential_apply]
  rw [typeABoxDifferential_cone_sumElim_of_act_eq_zero hK, map_zero, map_zero, zero_add]

include hK in
/-- The projection of the box tensor product with the mapping cone onto $`M \otimes N` is a chain
map, for a strictly unital bounded module. -/
theorem typeABoxTensorConeFst_comp_typeABoxTensorDifferential :
    typeABoxTensorConeFst N N' Mm F hF hF' ∘ₗ
        (cone N N' F hF hF').typeABoxTensorDifferential hMm hι =
      N.typeABoxTensorDifferential hMm hι ∘ₗ typeABoxTensorConeFst N N' Mm F hF hF' := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  have hφ : φ.val = Sum.elim (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr φ.val).symm
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorConeFst_apply,
    coe_typeABoxTensorDifferential_apply]
  conv_lhs => rw [hφ, typeABoxDifferential_cone_sumElim_of_act_eq_zero hK]
  exact Sum.elim_comp_inl _ _

/-- *The exact triangle of the box tensor product with a mapping cone.* Let {lean}`M` be a strictly
unital module whose operations $`m_{k+1}` vanish for $`k \ge K`, over a differential algebra whose
idempotents are cycles, over a ring of characteristic two, and let {lean}`F` be a homomorphism of
type $`D` structures from {lean}`N` to {lean}`N'`. Then the maps induced on homology by $`T_F`, by
the inclusion of $`M \otimes N'` into the box tensor product with the mapping cone of {lean}`F`, and
by the projection of the latter onto $`M \otimes N` form an exact triangle
$`H(M \boxtimes N) \to H(M \boxtimes N') \to H(M \boxtimes \operatorname{cone}(F)) \to H(M \boxtimes N)`:
the sequence is exact at each of the three places. -/
theorem exact_typeABoxTensor_cone :
    Function.Exact
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF'))
        (LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF')) := by
  have hN := typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := N) hMm hι hK
  have hN' := typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := N') hMm hι hK
  have hC :=
    typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := cone N N' F hF hF') hMm hι hK
  have hT := typeABoxTensorMap_comp_typeABoxTensorDifferential
    (hF := mul_idMorphism hF) hMm hι hK hF'
  have hmodel := LinearMap.mappingCone_comp_self _ hN hN' hT
  -- Transport the exact triangle of the mapping cone of `T_F` along `M ⊗ cone F ≃ M ⊗ N × M ⊗ N'`.
  set E := typeABoxTensorConeEquiv N N' Mm F hF hF'
  set HE := E.homologyEquiv hC hmodel
    (typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential hMm hι hK)
  have hinr : LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF') hN' hC
      (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK) =
      HE.symm.toLinearMap ∘ₗ LinearMap.homologyMap (LinearMap.inr R _ _) hN' hmodel
        (LinearMap.inr_comp_eq_mappingCone_comp_inr _ _) := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eq_comm, LinearEquiv.symm_apply_eq,
      LinearMap.homologyMap_mk, LinearMap.homologyMap_mk, LinearEquiv.homologyEquiv_mk]
    exact congrArg _ (Subtype.ext (E.apply_symm_apply _).symm)
  have hfst : LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF') hC hN
      (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) =
      LinearMap.homologyMap (LinearMap.fst R _ _) hmodel hN
        (LinearMap.fst_comp_mappingCone _ _) ∘ₗ HE.toLinearMap := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.homologyEquiv_mk,
      LinearMap.homologyMap_mk, LinearMap.homologyMap_mk]
    -- `typeABoxTensorConeFst` is the projection `fst` after the equivalence, by definition.
    rfl
  rw [hinr, hfst]
  exact ⟨LinearEquiv.postcomp_exact_iff_exact.2
      (LinearMap.exact_homologyMap_homologyMap_inr _ hN hN' hT),
    (LinearEquiv.conj_symm_exact_iff_exact _ _ HE).2
      (LinearMap.exact_homologyMap_inr_homologyMap_fst _ hN hN' hT),
    LinearEquiv.precomp_exact_iff_exact.2
      (LinearMap.exact_homologyMap_fst_homologyMap _ hN hN' hT)⟩

end StrictUnit

/-! ### Homotopy equivalent type $`D` structures -/

section HomotopyEquiv

variable [DecidableEq X] [DecidableEq X'] [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
  {P : Matrix X X' A} {Q : Matrix X' X A} {H : Matrix X X A} {H' : Matrix X' X' A}

variable {X'' : Type*} [Fintype X''] [DecidableEq X''] {N'' : TypeDStructure d ι X''}
  {P₀ : Matrix X'' (X ⊕ X') A} {Q₀ : Matrix (X ⊕ X') X'' A} {H₀ : Matrix X'' X'' A}
  {H₀' : Matrix (X ⊕ X') (X ⊕ X') A}

/-- *The exact triangle for a type $`D` structure homotopy equivalent to a mapping cone.* Let
{lean}`M` be a strictly unital module whose operations $`m_{k+1}` vanish for $`k \ge K`, over a
differential algebra whose idempotents are cycles, over a ring of characteristic two, and let
{lean}`F` be a homomorphism of type $`D` structures from {lean}`N` to {lean}`N'`. Let {lean}`N''` be
homotopy equivalent to the mapping cone of {lean}`F`, by homomorphisms {lean}`P₀` from {lean}`N''`
to the cone and {lean}`Q₀` back, with $`\partial H_0 = P_0 Q_0 + 1` and
$`\partial H_0' = Q_0 P_0 + 1`. Then, with $`\Phi` the isomorphism from the homology of the box
tensor product with the cone to that of $`M \otimes N''` induced by $`T_{Q_0}`, the maps induced on
homology by $`T_F`, by $`\Phi` after the inclusion of $`M \otimes N'` into the cone, and by the
projection onto $`M \otimes N` after $`\Phi^{-1}` form an exact triangle
$`H(M \boxtimes N) \to H(M \boxtimes N') \to H(M \boxtimes N'') \to H(M \boxtimes N)`. -/
theorem exact_typeABoxTensor_of_homotopyEquiv_cone
    (hP₀ : P₀ * (cone N N' F hF hF').idMorphism = P₀)
    (hP₀' : morphismDifferential N'' (cone N N' F hF hF') P₀ = 0)
    (hQ₀ : Q₀ * N''.idMorphism = Q₀)
    (hQ₀' : morphismDifferential (cone N N' F hF hF') N'' Q₀ = 0)
    (hH₀ : H₀ * N''.idMorphism = H₀)
    (hH₀₁ : morphismDifferential N'' N'' H₀ = P₀ * Q₀ + N''.idMorphism)
    (hH₀' : H₀' * (cone N N' F hF hF').idMorphism = H₀')
    (hH₀₂ : morphismDifferential (cone N N' F hF hF') (cone N N' F hF hF') H₀' =
      Q₀ * P₀ + (cone N N' F hF hF').idMorphism) :
    Function.Exact
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF'))
        ((typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).toLinearMap ∘ₗ
          LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        ((typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).toLinearMap ∘ₗ
          LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) ∘ₗ
          (typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).symm.toLinearMap) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) ∘ₗ
          (typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).symm.toLinearMap)
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF')) := by
  obtain ⟨h₁, h₂, h₃⟩ := exact_typeABoxTensor_cone (hF' := hF') hMm hι hK
  exact ⟨LinearEquiv.postcomp_exact_iff_exact.2 h₁,
    (LinearEquiv.conj_exact_iff_exact _ _ _).2 h₂, LinearEquiv.precomp_exact_iff_exact.2 h₃⟩

end HomotopyEquiv

end TypeDStructure

end TauCeti
