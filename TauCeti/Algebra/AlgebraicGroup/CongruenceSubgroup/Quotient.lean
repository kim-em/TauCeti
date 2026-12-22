/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.NumberTheory.LocalField.Henselian
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Successive quotients of congruence subgroups

Let $`H` be a commutative Hopf algebra over $`k`, $`R` a commutative $`k`-algebra and $`J \le I`
ideals of $`R` with $`I \cdot I \le J`. A point $`x` of the congruence subgroup $`G(R)_I` is
$`\varepsilon + D` with $`D` valued in $`I`; on the augmentation ideal $`\ker \varepsilon` it is
just $`D`, and modulo $`J` it vanishes on products of two elements of $`\ker \varepsilon`. So $`x`
defines a $`k`-linear map from the cotangent space $`\ker \varepsilon / (\ker \varepsilon)^2` at the
identity to $`I / J`, viewed as the ideal $`\operatorname{map}_{R \to R / J}(I)` of $`R / J`.
Because $`I \cdot I \le J`, convolution of points adds these linear maps, and a point gives zero
exactly when it lies in $`G(R)_J`. Conversely every such linear map $`f` comes from the point
$`\varepsilon + f` of $`G(R / J)`, which lifts to $`G(R)` whenever points lift along $`R \to R / J`,
for instance when $`H` is formally smooth and $`R` is $`J`-adically complete. Hence

  $`G(R)_I / G(R)_J \cong \operatorname{Hom}_k(\ker \varepsilon / (\ker \varepsilon)^2, I / J)`.

For a smooth affine group $`\mathcal{G} = \operatorname{Spec} H` over a complete discrete valuation
ring $`O` with maximal ideal $`m` and residue field $`\kappa`, the cotangent space is free of some
rank $`d` (the dimension of the Lie algebra of $`\mathcal{G}`) and $`m^n / m^{n + 1} \cong \kappa`,
so for $`n \ge 1`

  $`|\mathcal{G}(O)_n / \mathcal{G}(O)_{n+1}| = |\kappa|^d`.

Over the valuation ring of a nonarchimedean local field with residue field of order $`q`, this is
$`q^d`. These indices compute the volumes of congruence subgroups for Haar measure on
$`\mathcal{G}(O)`.

## Main declarations

* {forward}`TauCeti.HopfAlgebra.congruenceCotangentHom`: the homomorphism
  $`G(R)_I \to \operatorname{Hom}_k(\ker \varepsilon / (\ker \varepsilon)^2, I / J)` for
  $`I \cdot I \le J`.
* {forward}`TauCeti.HopfAlgebra.ker_congruenceCotangentHom`: its kernel is $`G(R)_J`.
* {forward}`TauCeti.HopfAlgebra.congruenceCotangentHom_surjective`: it is onto when $`J \le I` and
  points lift along $`R \to R / J`;
  {forward (full := TauCeti.HopfAlgebra.congruenceCotangentHom_surjective_of_formallySmooth)}`congruenceCotangentHom_surjective_of_formallySmooth`
  supplies the lifting for formally smooth $`H` and $`J`-adically complete $`R`.
* {forward}`TauCeti.HopfAlgebra.congruenceQuotientEquiv`: the resulting isomorphism
  $`G(R)_I / G(R)_J \simeq_{*} \operatorname{Hom}_k(\ker \varepsilon / (\ker \varepsilon)^2, I / J)`.
* {forward}`TauCeti.HopfAlgebra.natCard_quotient_congruenceSubgroup_pow_succ`: over a complete
  discrete valuation ring, $`|\mathcal{G}(O)_n / \mathcal{G}(O)_{n+1}| = |\kappa|^d` for $`n \ge 1`.
* {forward}`TauCeti.HopfAlgebra.natCard_quotient_congruenceSubgroup_pow_succ_integer`: the same over
  the valuation ring of a nonarchimedean local field.

## References

* J. S. Milne, _Algebraic Groups_, Cambridge Stud. Adv. Math. 170 (2017), 12.5, pp. 184–185.
* V. Platonov, A. Rapinchuk, I. Rapinchuk, _Algebraic groups and number theory_, vol. 1,
  2nd ed. (2023), §3.1, p. 126, and Lemma 3.38, p. 160.
-/

public section

open Coalgebra WithConv IsLocalRing TauCeti.Bialgebra

namespace TauCeti

namespace HopfAlgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] {I J : Ideal R}

/-- Convolving two points of $`G(R)_I` adds their displacements from the identity, up to an error
in $`I \cdot I`. -/
private theorem mul_apply_sub_mem {x y : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) (hy : y ∈ congruenceSubgroup k H I) (h : H) :
    (x * y).ofConv h - (x.ofConv h + y.ofConv h - algebraMap k R (counit h)) ∈ I * I := by
  -- Write `x = 1 + D` and `y = 1 + D'` in the convolution algebra of linear maps.
  set D : WithConv (H →ₗ[k] R) := toConv x.ofConv.toLinearMap - 1 with hD_def
  set D' : WithConv (H →ₗ[k] R) := toConv y.ofConv.toLinearMap - 1 with hD'_def
  have hD : ∀ h, D h ∈ I := fun h ↦ by simpa [hD_def] using mem_congruenceSubgroup_iff.1 hx h
  have hD' : ∀ h, D' h ∈ I := fun h ↦ by simpa [hD'_def] using mem_congruenceSubgroup_iff.1 hy h
  have hxD : toConv x.ofConv.toLinearMap = D + 1 := by simp [hD_def]
  have hyD : toConv y.ofConv.toLinearMap = D' + 1 := by simp [hD'_def]
  have hprod : toConv (x * y).ofConv.toLinearMap = D * D' + D + D' + 1 := by
    rw [AlgHom.toLinearMap_convMul, hxD, hyD]
    noncomm_ring
  have hval := congrArg (fun f : WithConv (H →ₗ[k] R) ↦ f h) hprod
  simp only [AlgHom.toLinearMap_apply, ofConv_add, LinearMap.add_apply,
    LinearMap.convOne_apply] at hval
  have hDh : D h = x.ofConv h - algebraMap k R (counit h) := by simp [hD_def]
  have hD'h : D' h = y.ofConv h - algebraMap k R (counit h) := by simp [hD'_def]
  -- The convolution bound lands in the product of `I` with itself as `k`-submodules.
  have hmem := LinearMap.convMul_apply_mem_mul (M := I.restrictScalars k)
    (N := I.restrictScalars k) hD hD' h
  rw [← Ideal.restrictScalars_mul, Submodule.restrictScalars_mem] at hmem
  convert hmem using 1
  rw [hval, hDh, hD'h]
  ring

/-- A point of $`G(R)_I` takes values in {lean}`I` on the augmentation ideal. -/
private theorem apply_mem_of_mem_augmentationIdeal {x : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) (a : AugmentationIdeal k H) : x.ofConv a ∈ I := by
  have ha : counit (R := k) (a : H) = 0 := a.prop
  simpa [ha] using mem_congruenceSubgroup_iff.1 hx a

variable (k H) in
/-- The value modulo {lean}`J` of a point of $`G(R)_I` on the augmentation ideal, as a
{lean}`k`-linear map to $`I / J`. -/
private noncomputable def augmentationValue (x : congruenceSubgroup k H I) :
    AugmentationIdeal k H →ₗ[k] I.map (Ideal.Quotient.mk J) where
  toFun a := ⟨Ideal.Quotient.mk J (x.val.ofConv a),
    Ideal.mem_map_of_mem _ (apply_mem_of_mem_augmentationIdeal x.property a)⟩
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp [Algebra.smul_def]

variable (k H) in
/-- The linear map $`\ker \varepsilon / (\ker \varepsilon)^2 \to I / J` of a point of $`G(R)_I`, for
$`I \cdot I \le J`. -/
private noncomputable def cotangentValue (hIJ : I * I ≤ J) (x : congruenceSubgroup k H I) :
    CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J) :=
  Ideal.Cotangent.lift (augmentationValue k H x) fun a b ↦ by
    ext
    simpa [augmentationValue, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] using
      hIJ (Ideal.mul_mem_mul (apply_mem_of_mem_augmentationIdeal x.property a)
        (apply_mem_of_mem_augmentationIdeal x.property b))

private theorem coe_cotangentValue_cotangentMap (hIJ : I * I ≤ J) (x : congruenceSubgroup k H I)
    (h : H) :
    (cotangentValue k H hIJ x (cotangentMap k H h) : R ⧸ J) =
      Ideal.Quotient.mk J (x.val.ofConv h - algebraMap k R (counit h)) := by
  rw [cotangentMap_apply, cotangentValue, Ideal.Cotangent.lift_toCotangent]
  simp [augmentationValue]

variable (k H) in
/-- *The graded pieces of the congruence filtration.* For ideals with $`I \cdot I \le J`, a point
$`x \in G(R)_I` gives the {lean}`k`-linear map $`\ker \varepsilon / (\ker \varepsilon)^2 \to I / J`
sending the class of $`h - \varepsilon(h)` to $`x(h) - \varepsilon(h)` modulo {lean}`J`; convolution
of points adds these maps. Here $`I / J` is the ideal $`\operatorname{map}_{R \to R / J}(I)` of
$`R / J`. -/
noncomputable def congruenceCotangentHom (hIJ : I * I ≤ J) :
    congruenceSubgroup k H I →*
      Multiplicative (CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) where
  toFun x := .ofAdd (cotangentValue k H hIJ x)
  map_one' := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)
    obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
    ext
    simp [coe_cotangentValue_cotangentMap]
  map_mul' x y := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)
    obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
    ext
    simp only [toAdd_ofAdd, toAdd_mul, LinearMap.add_apply, Submodule.coe_add,
      coe_cotangentValue_cotangentMap, Subgroup.coe_mul, ← map_add]
    rw [Ideal.Quotient.eq]
    convert hIJ (mul_apply_sub_mem x.property y.property h) using 1
    ring

/-- The linear map of a point $`x \in G(R)_I` sends the cotangent class of {lean}`h` to
$`x(h) - \varepsilon(h)` modulo {lean}`J`. -/
@[simp]
theorem coe_congruenceCotangentHom_apply_cotangentMap (hIJ : I * I ≤ J)
    (x : congruenceSubgroup k H I) (h : H) :
    ((congruenceCotangentHom k H hIJ x).toAdd (cotangentMap k H h) : R ⧸ J) =
      Ideal.Quotient.mk J (x.val.ofConv h - algebraMap k R (counit h)) :=
  coe_cotangentValue_cotangentMap hIJ x h

/-- A point of $`G(R)_I` gives the zero linear map exactly when it lies in $`G(R)_J`. -/
theorem ker_congruenceCotangentHom (hIJ : I * I ≤ J) :
    (congruenceCotangentHom k H hIJ).ker =
      (congruenceSubgroup k H J).subgroupOf (congruenceSubgroup k H I) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_congruenceSubgroup_iff,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_one, LinearMap.ext_iff,
    (cotangentMap_surjective k H).forall]
  refine forall_congr' fun h ↦ ?_
  rw [LinearMap.zero_apply, ← Subtype.coe_inj, coe_congruenceCotangentHom_apply_cotangentMap,
    ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem]

variable (k H) in
/-- The derivation {lean}`fun h ↦ f (cotangentMap k H h)` of {lean}`H` into $`I / J`, where
{lean}`H` acts on $`R / J` through the counit ({name}`Bialgebra.CounitAlgebra`). -/
private noncomputable def cotangentDerivation
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) :
    Derivation k H
      ((I.map (Ideal.Quotient.mk J)).comap
        (CounitAlgebra.algEquivSelf k H (R ⧸ J) : CounitAlgebra k H (R ⧸ J) →+* R ⧸ J)) :=
  Derivation.mk'
    { toFun h := ⟨(CounitAlgebra.algEquivSelf k H (R ⧸ J)).symm (f (cotangentMap k H h)), by
        rw [Ideal.mem_comap, RingHom.coe_coe, AlgEquiv.apply_symm_apply]
        exact (f _).property⟩
      map_add' a b := by ext; simp [-CounitAlgebra.algEquivSelf_symm_apply]
      map_smul' c a := by ext; simp [-CounitAlgebra.algEquivSelf_symm_apply] }
    fun a b ↦ by
      ext
      apply (CounitAlgebra.algEquivSelf k H (R ⧸ J)).injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
        map_add, CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply, cotangentMap_mul,
        map_smul]
      simp only [Algebra.smul_def]

private theorem algEquivSelf_cotangentDerivation_apply
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) (h : H) :
    CounitAlgebra.algEquivSelf k H (R ⧸ J) (cotangentDerivation k H f h) =
      f (cotangentMap k H h) :=
  AlgEquiv.apply_symm_apply _ _

variable (k H) in
/-- The point $`\varepsilon + f` of $`G(R / J)` attached to a linear map
$`f : \ker \varepsilon / (\ker \varepsilon)^2 \to I / J`: the square-zero lift of
{lean}`cotangentDerivation k H f`, since products of two elements of $`I / J` vanish when
$`I \cdot I \le J`.
-/
private noncomputable def cotangentPoint (hIJ : I * I ≤ J)
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) : H →ₐ[k] R ⧸ J :=
  (CounitAlgebra.algEquivSelf k H (R ⧸ J)).toAlgHom.comp <|
    liftOfDerivationToSquareZero _ (by
      refine eq_bot_iff.2 <| (pow_two _).trans_le <| Ideal.mul_le.2 fun u hu v hv ↦ ?_
      have huv := Ideal.map_mono (f := Ideal.Quotient.mk J) hIJ
        (Ideal.map_mul (Ideal.Quotient.mk J) I I ▸
          Ideal.mul_mem_mul (Ideal.mem_comap.1 hu) (Ideal.mem_comap.1 hv))
      rw [Ideal.map_quotient_self, Ideal.mem_bot, ← map_mul] at huv
      rw [Ideal.mem_bot, ← map_eq_zero_iff _ (CounitAlgebra.algEquivSelf k H (R ⧸ J)).injective]
      exact huv) (cotangentDerivation k H f)

private theorem cotangentPoint_apply (hIJ : I * I ≤ J)
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) (h : H) :
    cotangentPoint k H hIJ f h = algebraMap k (R ⧸ J) (counit h) + f (cotangentMap k H h) := by
  rw [cotangentPoint, AlgHom.comp_apply, liftOfDerivationToSquareZero_apply, AlgEquiv.coe_toAlgHom,
    map_add, add_comm, algEquivSelf_cotangentDerivation_apply, CounitAlgebra.algebraMap_apply]
  exact congrArg (· + _) (CounitAlgebra.algEquivSelf_apply k H (R ⧸ J) _)

/-- *Every graded piece is attained.* If $`J \le I`, $`I \cdot I \le J` and every point of
$`G(R / J)` lifts to $`G(R)`, then every linear map
$`\ker \varepsilon / (\ker \varepsilon)^2 \to I / J` comes from a point of $`G(R)_I`: lift the point
$`\varepsilon + f` of $`G(R / J)`. -/
theorem congruenceCotangentHom_surjective (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J)) :
    Function.Surjective (congruenceCotangentHom k H hIJ) := by
  intro f
  obtain ⟨x, hx⟩ := hlift (cotangentPoint k H hIJ f.toAdd)
  have hval (h : H) : Ideal.Quotient.mk J (x h - algebraMap k R (counit h)) =
      f.toAdd (cotangentMap k H h) := by
    have hxh := congrArg (· h) hx
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, cotangentPoint_apply] at hxh
    rw [map_sub, hxh, Ideal.Quotient.mk_algebraMap, add_sub_cancel_left]
  have hmem : toConv x ∈ congruenceSubgroup k H I := by
    refine mem_congruenceSubgroup_iff.2 fun h ↦ ?_
    have hf := (f.toAdd (cotangentMap k H h)).property
    rwa [← hval, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hJI] at hf
  refine ⟨⟨toConv x, hmem⟩, Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)⟩
  obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
  ext
  rw [coe_congruenceCotangentHom_apply_cotangentMap]
  exact hval h

/-- For formally smooth {lean}`H` and {lean}`J`-adically complete {lean}`R`, every linear map
$`\ker \varepsilon / (\ker \varepsilon)^2 \to I / J` comes from a point of $`G(R)_I`, when
$`J \le I` and $`I \cdot I \le J`. -/
theorem congruenceCotangentHom_surjective_of_formallySmooth [Algebra.FormallySmooth k H]
    [IsAdicComplete J R] (hIJ : I * I ≤ J) (hJI : J ≤ I) :
    Function.Surjective (congruenceCotangentHom k H hIJ) :=
  congruenceCotangentHom_surjective hIJ hJI
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete

variable (k H) in
/-- *The successive quotients of the congruence filtration.* If $`J \le I`, $`I \cdot I \le J` and
points lift along $`R \to R / J`, then $`G(R)_I / G(R)_J` is isomorphic to the additive group of
{lean}`k`-linear maps from the cotangent space $`\ker \varepsilon / (\ker \varepsilon)^2` at the
identity to $`I / J`. -/
noncomputable def congruenceQuotientEquiv (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J)) :
    congruenceSubgroup k H I ⧸ (congruenceSubgroup k H J).subgroupOf (congruenceSubgroup k H I) ≃*
      Multiplicative (CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_congruenceCotangentHom hIJ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      (congruenceCotangentHom_surjective hIJ hJI hlift))

/-- The isomorphism {name}`congruenceQuotientEquiv` sends the class of {lean}`x` to the linear map
{forward_lean}`congruenceCotangentHom x`. -/
@[simp]
theorem congruenceQuotientEquiv_mk (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J))
    (x : congruenceSubgroup k H I) :
    congruenceQuotientEquiv k H hIJ hJI hlift x = congruenceCotangentHom k H hIJ x := by
  simp only [congruenceQuotientEquiv, MulEquiv.trans_apply]
  exact QuotientGroup.kerLift_mk (congruenceCotangentHom k H hIJ) x

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {H : Type*} [CommRing H] [_root_.HopfAlgebra O H]

/-- *Indices of the congruence filtration of a smooth group.* Let
$`\mathcal{G} = \operatorname{Spec} H` be an affine group over a complete discrete valuation ring
{lean}`O` with maximal ideal $`m` and residue field $`\kappa`, with {lean}`H` formally smooth and of
finite type over {lean}`O`, and let $`d` be the rank of the free {lean}`O`-module
$`\ker \varepsilon / (\ker \varepsilon)^2`. For $`n \ge 1`, the quotient
$`\mathcal{G}(O)_n / \mathcal{G}(O)_{n+1}` of successive congruence subgroups has $`|\kappa|^d`
elements. When $`\kappa` is infinite and $`d \ne 0`, both sides are $`0`. -/
theorem natCard_quotient_congruenceSubgroup_pow_succ [IsAdicComplete (maximalIdeal O) O]
    [Algebra.FormallySmooth O H] [Algebra.FiniteType O H] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (congruenceSubgroup O H (maximalIdeal O ^ n) ⧸
        (congruenceSubgroup O H (maximalIdeal O ^ (n + 1))).subgroupOf
          (congruenceSubgroup O H (maximalIdeal O ^ n))) =
      Nat.card (ResidueField O) ^ Module.finrank O (CotangentSpace O H) := by
  have hIJ : maximalIdeal O ^ n * maximalIdeal O ^ n ≤ maximalIdeal O ^ (n + 1) := by
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)
  have hJI : maximalIdeal O ^ (n + 1) ≤ maximalIdeal O ^ n := Ideal.pow_le_pow_right n.le_succ
  have : IsAdicComplete (maximalIdeal O ^ (n + 1)) O := IsAdicComplete.pow n.succ_ne_zero
  -- The cotangent space is finite projective, hence free over the local ring `O`.
  have : Module.Free O (CotangentSpace O H) := Module.free_of_flat_of_isLocalRing
  rw [Nat.card_congr (congruenceQuotientEquiv O H hIJ hJI
      Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete).toEquiv,
    Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr ((Module.finBasis O (CotangentSpace O H)).constr O).symm.toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    TauCeti.IsDiscreteValuationRing.natCard_map_maximalIdeal_pow]

end DiscreteValuationRing

section LocalField

open ValuativeRel

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {H : Type*} [CommRing H] [_root_.HopfAlgebra 𝒪[E] H]

/-- *Indices of the congruence filtration over a local field.* Let
$`\mathcal{G} = \operatorname{Spec} H` be a smooth affine group over the valuation ring
$`O = \mathcal{O}[E]` of a nonarchimedean local field whose residue field has $`q` elements, and let
$`d` be the rank of the free $`O`-module $`\ker \varepsilon / (\ker \varepsilon)^2`, the dimension
of the Lie algebra of $`\mathcal{G}`. For $`n \ge 1`, $`\mathcal{G}(O)_n / \mathcal{G}(O)_{n+1}` has
$`q^d` elements. -/
theorem natCard_quotient_congruenceSubgroup_pow_succ_integer [Algebra.FormallySmooth 𝒪[E] H]
    [Algebra.FiniteType 𝒪[E] H] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ n) ⧸
        (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ (n + 1))).subgroupOf
          (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ n))) =
      Nat.card 𝓀[E] ^ Module.finrank 𝒪[E] (CotangentSpace 𝒪[E] H) := by
  -- Mathlib's completeness of `𝒪[E]` is stated for the uniformity of the additive group `E`.
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  let _ := isUniformAddGroup_of_addCommGroup (G := E)
  exact natCard_quotient_congruenceSubgroup_pow_succ hn

end LocalField

end HopfAlgebra

end TauCeti
