/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The root contraction $`\mu_n \otimes \mu_n \to \mu_n` and its dependence on the root

Two Kummer classes cup naturally into $`H^2(G_F, \mu_n \otimes \mu_n)`. A primitive $`n`th root of
unity $`\zeta \in F` selects the coefficient pairing
{name (full := TauCeti.ClassFieldTheory.kummerCupPairing)}`kummerCupPairing` ζ hζ of type
$`\mu_n \times \mu_n \to \mu_n`; this file constructs the linear map through which it factors,
the *root contraction*

```
c_ζ : μₙ ⊗_{ℤ/n} μₙ → μₙ,   ζ^i ⊗ ζ^j ↦ ζ^(i j).
```

It is the tensor lift of the pairing
({forward (full := TauCeti.ClassFieldTheory.kummerContraction_tmul)}`kummerContraction_tmul`), and
it is the map $`x \otimes y \mapsto e_{\zeta}(y) \cdot x`, that is $`id \otimes e_{\zeta}` followed
by the scalar unitor, where $`e_{\zeta} : \mu_n \simeq \mathbb{Z}/n` is the chosen-root coordinate
{name (full := TauCeti.ClassFieldTheory.muNRepEquivZMod)}`muNRepEquivZMod` ζ hζ
({forward (full := TauCeti.ClassFieldTheory.kummerContraction_eq_rid_comp_map)}`kummerContraction_eq_rid_comp_map`);
in particular it is a linear equivalence
({forward (full := TauCeti.ClassFieldTheory.kummerContractionEquiv)}`kummerContractionEquiv`). It is
equivariant for the diagonal Galois action
({forward (full := TauCeti.ClassFieldTheory.kummerContraction_map_ρ)}`kummerContraction_map_ρ`). It
is not multiplication of roots: on the generator $`g = \zeta` it sends
$`(i \cdot g) \otimes (j \cdot g)` to $`(i j) \cdot g`, written additively.

The contraction depends on $`\zeta`. If $`\zeta^k` is another primitive root, then the chosen-root
coordinate of $`\zeta` is $`k` times that of $`\zeta^k`
({name (full := TauCeti.ClassFieldTheory.muNRepEquivZMod_eq_mul_muNRepEquivZMod_pow)}`muNRepEquivZMod_eq_mul_muNRepEquivZMod_pow`),
and

```
k • c_(ζ^k) = c_ζ,   k • β_(ζ^k)(a, b) = β_ζ(a, b),
```

where $`\beta_{\zeta}(a, b)` =
{forward_lean (ns := TauCeti.ClassFieldTheory)}`kummerBrauerClass ζ hζ a b` is the Brauer class of
the cup of the Kummer classes of $`a` and $`b` along
{name (full := TauCeti.ClassFieldTheory.kummerCupPairing)}`kummerCupPairing` ζ hζ. Thus for a unit
$`u` of $`\mathbb{Z}/n` represented by $`k`, the contraction and the Brauer symbol of $`\zeta^k` are
$`u^{-1}` times those of $`\zeta`
({forward (full := TauCeti.ClassFieldTheory.kummerContraction_pow_eq_inv_smul)}`kummerContraction_pow_eq_inv_smul`,
{forward (full := TauCeti.ClassFieldTheory.kummerBrauerClass_pow_eq_nsmul)}`kummerBrauerClass_pow_eq_nsmul`).
For example, at $`n = 5` the contraction of $`\zeta^2` is $`3` times that of $`\zeta`.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.kummerContraction`: the root contraction
  $`\mu_n \otimes \mu_n \to \mu_n` of a primitive root $`\zeta`, the tensor lift of
  {name (full := TauCeti.ClassFieldTheory.kummerCupPairing)}`kummerCupPairing` ζ hζ.
* {forward}`TauCeti.ClassFieldTheory.kummerContractionEquiv`: the root contraction as a linear
  equivalence $`\mu_n \otimes \mu_n \simeq \mu_n`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.kummerContraction_tmul`: the value on a pure tensor is the
  pairing.
* {forward}`TauCeti.ClassFieldTheory.kummerContraction_smul_tmul_smul`:
  $`(i \cdot \zeta) \otimes (j \cdot \zeta) \mapsto (i j) \cdot \zeta`.
* {forward}`TauCeti.ClassFieldTheory.kummerContraction_map_ρ`: equivariance for the diagonal action.
* {forward}`TauCeti.ClassFieldTheory.eq_kummerContraction`,
  {forward}`TauCeti.ClassFieldTheory.eq_kummerContraction_of_apply_generator_tmul`: uniqueness, from
  the values on pure tensors or from the single value $`\zeta \otimes \zeta \mapsto \zeta`.
* {forward}`TauCeti.ClassFieldTheory.kummerContraction_eq_rid_comp_map`:
  $`c_{\zeta} = \operatorname{rid} \circ (\operatorname{id} \otimes e_{\zeta})`.
* {forward}`TauCeti.ClassFieldTheory.natCast_smul_kummerContraction_pow`,
  {forward}`TauCeti.ClassFieldTheory.kummerContraction_pow_eq_inv_smul`: the root-change formula for
  the contraction.
* {forward}`TauCeti.ClassFieldTheory.nsmul_kummerBrauerClass_pow`,
  {forward}`TauCeti.ClassFieldTheory.kummerBrauerClass_pow_eq_nsmul`: the root-change formula for
  the Kummer-cup Brauer class.

## References

* C. A. Weibel, _The K-book_, Graduate Studies in Mathematics 145, AMS (2013), Chapter III,
  6.10–6.10.3, for the identification $`\mu_n \otimes \mu_n \cong \mu_n` selected by a primitive
  root.
* J. S. Milne, _Class Field Theory_, Chapter III, §4, Step 4, for the coefficient pairing of a
  primitive root.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology
open scoped TensorProduct

universe u

variable {n : ℕ} {F : Type u} [Field F]

/-! ### The root contraction -/

section Contraction

variable [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)

/-- *The root contraction* $`c_{\zeta} : \mu_n \otimes_{\mathbb{Z}/n} \mu_n \to \mu_n` of a
primitive {lean}`n`th root of unity $`\zeta \in F`, sending $`\zeta^i \otimes \zeta^j` to
$`\zeta^{i j}`: the tensor lift of the coefficient pairing {lean}`kummerCupPairing ζ hζ`. -/
def kummerContraction : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V →ₗ[ZMod n] (muNRep n F).V :=
  TensorProduct.lift (kummerCupPairing ζ hζ).bil

/-- *The root contraction on a pure tensor is the pairing of the root.* -/
@[simp]
theorem kummerContraction_tmul (x y : (muNRep n F).V) :
    kummerContraction ζ hζ (x ⊗ₜ y) = (kummerCupPairing ζ hζ).bil x y :=
  TensorProduct.lift.tmul x y

/-- The root contraction composed with the tensor product map is the pairing of the root. -/
theorem kummerContraction_compr₂_mk :
    (TensorProduct.mk (ZMod n) (muNRep n F).V (muNRep n F).V).compr₂ (kummerContraction ζ hζ) =
      (kummerCupPairing ζ hζ).bil :=
  LinearMap.ext₂ (kummerContraction_tmul ζ hζ)

/-- *The chosen-root coordinate of a contraction is the product of the coordinates.* -/
theorem muNRepEquivZMod_kummerContraction_tmul (x y : (muNRep n F).V) :
    muNRepEquivZMod ζ hζ (kummerContraction ζ hζ (x ⊗ₜ y)) =
      muNRepEquivZMod ζ hζ x * muNRepEquivZMod ζ hζ y := by
  rw [kummerContraction_tmul, kummerCupPairing_bil, ZMod.map_smul, smul_eq_mul]

/-- *The root contraction multiplies exponents*: written additively with the chosen generator
$`g = \zeta`, it sends $`(i \cdot g) \otimes (j \cdot g)` to $`(i j) \cdot g`. -/
theorem kummerContraction_smul_tmul_smul (i j : ZMod n) :
    kummerContraction ζ hζ
        ((i • muNRepGenerator ζ hζ) ⊗ₜ (j • muNRepGenerator ζ hζ)) =
      (i * j) • muNRepGenerator ζ hζ := by
  apply (muNRepEquivZMod ζ hζ).injective
  simp only [muNRepEquivZMod_kummerContraction_tmul, ZMod.map_smul, muNRepEquivZMod_generator,
    smul_eq_mul, mul_one]

/-- The root contraction sends $`\zeta \otimes \zeta` to {lean}`ζ`. -/
theorem kummerContraction_generator_tmul_generator :
    kummerContraction ζ hζ (muNRepGenerator ζ hζ ⊗ₜ muNRepGenerator ζ hζ) =
      muNRepGenerator ζ hζ := by
  simpa only [one_smul, mul_one] using kummerContraction_smul_tmul_smul ζ hζ 1 1

/-- *The root contraction on roots of unity*: if {lean}`x` and {lean}`y` represent the roots
$`\zeta^i` and $`\zeta^j` of $`F^s`, then their contraction represents $`\zeta^{i j}`. -/
theorem coe_galRepOfModuleEquiv_symm_kummerContraction_tmul {x y : (muNRep n F).V} {i j : ℤ}
    (hx : ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm x).toMul :
      (SeparableClosure F)ˣ) : SeparableClosure F) = algebraMap F (SeparableClosure F) ζ ^ i)
    (hy : ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm y).toMul :
      (SeparableClosure F)ˣ) : SeparableClosure F) = algebraMap F (SeparableClosure F) ζ ^ j) :
    ((((galRepOfModuleEquiv (ZMod n) F (KummerCoeff F n)).symm
      (kummerContraction ζ hζ (x ⊗ₜ y))).toMul : (SeparableClosure F)ˣ) : SeparableClosure F) =
      algebraMap F (SeparableClosure F) ζ ^ (i * j) := by
  rw [kummerContraction_tmul, kummerCupPairing_bil_apply ζ hζ hx,
    coe_galRepOfModuleEquiv_symm_zsmul, hy, ← zpow_mul,
    mul_comm]

/-- *The root contraction is equivariant for the diagonal Galois action* on $`\mu_n \otimes \mu_n`.
-/
theorem kummerContraction_map_ρ (g : Field.absoluteGaloisGroup F)
    (t : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V) :
    kummerContraction ζ hζ
        (TensorProduct.map ((muNRep n F).ρ g).toLinearMap ((muNRep n F).ρ g).toLinearMap t) =
      (muNRep n F).ρ g (kummerContraction ζ hζ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe, kummerContraction_tmul,
      kummerContraction_tmul, (kummerCupPairing ζ hζ).equivariant]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- *Uniqueness of the root contraction*: a linear map on $`\mu_n \otimes \mu_n` whose value on
every pure tensor is the pairing of the root is the root contraction. -/
theorem eq_kummerContraction
    {f : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V →ₗ[ZMod n] (muNRep n F).V}
    (hf : ∀ x y, f (x ⊗ₜ y) = (kummerCupPairing ζ hζ).bil x y) : f = kummerContraction ζ hζ :=
  TensorProduct.ext' fun x y ↦ by rw [hf, kummerContraction_tmul]

/-- Two linear maps out of $`\mu_n \otimes \mu_n` agreeing on $`\zeta \otimes \zeta` are equal:
$`\mu_n \otimes \mu_n` is generated by $`\zeta \otimes \zeta`. -/
theorem linearMap_ext_muNRepGenerator_tmul {M : Type*} [AddCommGroup M] [Module (ZMod n) M]
    {f f' : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V →ₗ[ZMod n] M}
    (h : f (muNRepGenerator ζ hζ ⊗ₜ muNRepGenerator ζ hζ) =
      f' (muNRepGenerator ζ hζ ⊗ₜ muNRepGenerator ζ hζ)) : f = f' :=
  TensorProduct.ext' fun x y ↦ by
    rw [← muNRepEquivZMod_smul_generator hζ x, ← muNRepEquivZMod_smul_generator hζ y,
      TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- *Uniqueness of the root contraction from one value*: a linear map on $`\mu_n \otimes \mu_n`
sending $`\zeta \otimes \zeta` to {lean}`ζ` is the root contraction. -/
theorem eq_kummerContraction_of_apply_generator_tmul
    {f : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V →ₗ[ZMod n] (muNRep n F).V}
    (hf : f (muNRepGenerator ζ hζ ⊗ₜ muNRepGenerator ζ hζ) = muNRepGenerator ζ hζ) :
    f = kummerContraction ζ hζ :=
  linearMap_ext_muNRepGenerator_tmul ζ hζ (by rw [hf, kummerContraction_generator_tmul_generator])

/-- *The root contraction is $`id \otimes e_{\zeta}` followed by the scalar unitor*, where
$`e_{\zeta}` = {lean}`muNRepEquivZMod ζ hζ` is the chosen-root coordinate
$`\mu_n \simeq \mathbb{Z}/n`. -/
theorem kummerContraction_eq_rid_comp_map :
    kummerContraction ζ hζ =
      (TensorProduct.rid (ZMod n) (muNRep n F).V).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id ((muNRepEquivZMod ζ hζ).toAddMonoidHom.toZModLinearMap n) :=
  (eq_kummerContraction_of_apply_generator_tmul ζ hζ (by simp)).symm

/-- *The root contraction as a linear equivalence*
$`\mu_n \otimes_{\mathbb{Z}/n} \mu_n \simeq \mu_n`: the tensor product of the identity with the
chosen-root coordinate $`\mu_n \simeq \mathbb{Z}/n`, followed by the scalar unitor. Its underlying
linear map is {lean}`kummerContraction ζ hζ` ({forward}`kummerContractionEquiv_toLinearMap`). -/
def kummerContractionEquiv : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V ≃ₗ[ZMod n] (muNRep n F).V :=
  (TensorProduct.congr (LinearEquiv.refl (ZMod n) (muNRep n F).V)
    ((muNRepEquivZMod ζ hζ).toLinearEquiv (ZMod.map_smul _))).trans (TensorProduct.rid (ZMod n) _)

/-- The linear equivalence {lean}`kummerContractionEquiv ζ hζ` is the root contraction. -/
@[simp]
theorem kummerContractionEquiv_toLinearMap :
    (kummerContractionEquiv ζ hζ).toLinearMap = kummerContraction ζ hζ :=
  eq_kummerContraction_of_apply_generator_tmul ζ hζ (by
    simp only [kummerContractionEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, AddEquiv.coe_toLinearEquiv,
      muNRepEquivZMod_generator, TensorProduct.rid_tmul, one_smul])

/-- The linear equivalence {lean}`kummerContractionEquiv ζ hζ` acts as the root contraction. -/
@[simp]
theorem kummerContractionEquiv_apply (t : (muNRep n F).V ⊗[ZMod n] (muNRep n F).V) :
    kummerContractionEquiv ζ hζ t = kummerContraction ζ hζ t :=
  LinearMap.congr_fun (kummerContractionEquiv_toLinearMap ζ hζ) t

/-- The inverse of {lean}`kummerContractionEquiv ζ hζ` sends {lean}`x` to $`x \otimes \zeta`. -/
@[simp]
theorem kummerContractionEquiv_symm_apply (x : (muNRep n F).V) :
    (kummerContractionEquiv ζ hζ).symm x = x ⊗ₜ muNRepGenerator ζ hζ := by
  rw [LinearEquiv.symm_apply_eq, kummerContractionEquiv_apply, kummerContraction_tmul,
    kummerCupPairing_bil, muNRepEquivZMod_smul_generator]

/-- The root contraction is bijective. -/
theorem kummerContraction_bijective : Function.Bijective (kummerContraction ζ hζ) := by
  rw [← kummerContractionEquiv_toLinearMap]
  exact (kummerContractionEquiv ζ hζ).bijective

end Contraction

/-! ### Changing the root -/

section RootChange

variable [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) {k : ℕ} (hζk : IsPrimitiveRoot (ζ ^ k) n)

/-- *The pairing of a root under a change of root*: {lean}`k` times the pairing of $`\zeta^k` is the
pairing of {lean}`ζ`. -/
theorem nsmul_kummerCupPairing_pow_bil (x y : (muNRep n F).V) :
    k • (kummerCupPairing (ζ ^ k) hζk).bil x y = (kummerCupPairing ζ hζ).bil x y := by
  rw [kummerCupPairing_bil, kummerCupPairing_bil, muNRepEquivZMod_eq_mul_muNRepEquivZMod_pow hζ hζk,
    mul_smul, Nat.cast_smul_eq_nsmul]

/-- *The root contraction under a change of root*: {lean}`k` times the contraction of $`\zeta^k` is
the contraction of {lean}`ζ`. -/
theorem natCast_smul_kummerContraction_pow :
    (k : ZMod n) • kummerContraction (ζ ^ k) hζk = kummerContraction ζ hζ :=
  TensorProduct.ext' fun x y ↦ by
    rw [LinearMap.smul_apply, kummerContraction_tmul, kummerContraction_tmul,
      Nat.cast_smul_eq_nsmul, nsmul_kummerCupPairing_pow_bil hζ hζk]

/-- *The root contraction of $`\zeta^u` is $`u^{-1}` times that of {lean}`ζ`*, for a unit $`u` of
$`\mathbb{Z}/n` represented by {lean}`k`. -/
theorem kummerContraction_pow_eq_inv_smul (v : (ZMod n)ˣ) (hv : (k : ZMod n) = v) :
    kummerContraction (ζ ^ k) hζk = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) • kummerContraction ζ hζ := by
  rw [← natCast_smul_kummerContraction_pow hζ hζk, hv, smul_smul, Units.inv_mul, one_smul]

/-- *The Kummer-cup Brauer class under a change of root*: {lean}`k` times the Brauer class of the
cup along the pairing of $`\zeta^k` is the Brauer class of the cup along the pairing of {lean}`ζ`.
-/
theorem nsmul_kummerBrauerClass_pow (a b : Fˣ) :
    k • kummerBrauerClass (ζ ^ k) hζk a b = kummerBrauerClass ζ hζ a b := by
  have hn : IsUnit (n : F) := hζ.neZero'.out.isUnit
  -- Multiplication by `k` on `μₙ` intertwines the pairing of `ζ ^ k` with the pairing of `ζ`.
  have hcup := (kummerCupPairing (ζ ^ k) hζk).cup_coeffMap (kummerCupPairing ζ hζ)
    (𝟙 _) (𝟙 _) ((k : ZMod n) • 𝟙 (muNRep n F)) (fun x y ↦ by
      rw [CategoryTheory.id_apply, CategoryTheory.id_apply, TopRep.natCast_smul_id_apply,
        nsmul_kummerCupPairing_pow_bil hζ hζk]) 1 1 (kummerClass F hn a) (kummerClass F hn b)
  -- The functor `H²(G_F, ·)` is `ℤ/n`-linear, so it sends `(k : ℤ/n) • 𝟙` to `k • 𝟙`.
  have hk : TauCeti.ContinuousCohomology.coeffMap ((k : ZMod n) • 𝟙 (muNRep n F)) (1 + 1) =
      k • 𝟙 (continuousCohomology (1 + 1) (muNRep n F)) := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ← TauCeti.ContinuousCohomology.coeffMap_id]
    exact (TauCeti.ContinuousCohomology.continuousCohomologyFunctor (ZMod n)
      (Field.absoluteGaloisGroup F) (1 + 1)).map_smul _ _
  rw [TauCeti.ContinuousCohomology.coeffMap_id, CategoryTheory.id_apply, CategoryTheory.id_apply,
    hk] at hcup
  simp only [TopModuleCat.hom_nsmul, smul_apply, TopModuleCat.hom_id,
    ContinuousLinearMap.id_apply] at hcup
  rw [kummerBrauerClass_def, kummerBrauerClass_def, ← map_nsmul, hcup]

/-- *The Kummer-cup Brauer class of $`\zeta^u` is $`u^{-1}` times that of {lean}`ζ`*: if {lean}`l`
is an inverse of {lean}`k` modulo {lean}`n`, the Brauer class of the cup along the pairing of
$`\zeta^k` is {lean}`l` times the Brauer class of the cup along the pairing of {lean}`ζ`. -/
theorem kummerBrauerClass_pow_eq_nsmul {l : ℕ} (hkl : k * l ≡ 1 [MOD n]) (a b : Fˣ) :
    kummerBrauerClass (ζ ^ k) hζk a b = l • kummerBrauerClass ζ hζ a b := by
  rw [← nsmul_kummerBrauerClass_pow hζ hζk, smul_smul, mul_comm,
    nsmul_eq_nsmul_of_modEq hkl (nsmul_kummerBrauerClass_eq_zero (ζ ^ k) hζk a b), one_smul]

end RootChange

end TauCeti.ClassFieldTheory
