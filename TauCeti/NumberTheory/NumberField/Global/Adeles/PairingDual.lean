/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Pontryagin self-duality of adelic vector spaces

Let $`K` be a number field with adele ring $`\mathbb{A}`, let $`V` be a finite-dimensional
$`K`-vector space with a nondegenerate bilinear form $`B`, and let
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V`, with its module topology over $`\mathbb{A}` and the
base-changed form $`B_{\mathbb{A}} = \operatorname{baseChange}_{\mathbb{A}}(B)`. For a nontrivial
continuous additive character $`\psi` of $`\mathbb{A}` trivial on $`K`, for instance the standard
character $`\operatorname{adeleAddChar}(K)`:

* $`y \mapsto (x \mapsto \psi(B_{\mathbb{A}}(x, y)))` is an isomorphism of topological groups from
  $`V_{\mathbb{A}}` onto its Pontryagin dual
  ({forward}`TauCeti.GlobalNumberFields.adeleTensorPairingContinuousMulEquiv`);
* the annihilator of $`V`, embedded as $`v \mapsto 1 \otimes v`, is $`V`
  ({forward}`TauCeti.GlobalNumberFields.forall_baseChange_one_tmul_eq_one_iff`);
* hence every continuous character of $`V_{\mathbb{A}}` trivial on $`V` is
  $`x \mapsto \psi (B_{\mathbb{A}} x (1 \otimes w))` for exactly one $`w \in V`
  ({forward}`TauCeti.GlobalNumberFields.existsUnique_eq_baseChange_one_tmul`).

The topology of $`V_{\mathbb{A}}` (local compactness, σ-compactness, continuity of
$`B_{\mathbb{A}}`, and discreteness and cocompactness of $`V`) is in
{module}`TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic`.

The case $`V = K`, $`B(x, y) = x y` is {name}`TauCeti.GlobalNumberFields.adeleRing_selfDual`, and
the general case reduces to it through a basis of $`V`. Every continuous character of $`\mathbb{A}`
is $`\psi (a \cdot)` and $`\psi` is primitive, so the pairing map of the finite free
$`\mathbb{A}`-module $`V_{\mathbb{A}}` is bijective
({name}`AddChar.pairingDual_bijective_of_isPrimitive`), the form $`B_{\mathbb{A}}` being perfect
({name}`LinearMap.BilinForm.bijective_flip_baseChange`). For the annihilator, pairing $`y` with
$`1 \otimes t \cdot e_i'`, where $`(e_i')` is the $`B`-dual basis of a basis $`(e_i)` of $`V` and
$`t \in K`, gives $`\psi(t c_i)` for the $`i`-th coordinate $`c_i` of $`y` in the basis
$`(1 \otimes e_i)`; so each $`c_i` lies in the annihilator $`K` of $`K` in $`\mathbb{A}`.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.adeleTensorPairingContinuousMulEquiv`: the topological
  isomorphism $`y \mapsto \psi (B_{\mathbb{A}} (\cdot, y))` of $`V_{\mathbb{A}}` onto its Pontryagin
  dual.

## Main results

* {forward}`TauCeti.GlobalNumberFields.adeleTensorPairingDual_bijective`: the pairing map is
  bijective.
* {forward}`TauCeti.GlobalNumberFields.forall_baseChange_one_tmul_eq_one_iff`: $`V^\perp = V`.
* {forward}`TauCeti.GlobalNumberFields.existsUnique_eq_baseChange_one_tmul`: the continuous
  characters of $`V_{\mathbb{A}}` trivial on $`V` are the
  $`\psi (B_{\mathbb{A}} (\cdot, 1 \otimes w))`, $`w \in V`, each for exactly one $`w`.
* {forward}`TauCeti.GlobalNumberFields.adeleTensor_selfDual`: the self-duality of $`V_{\mathbb{A}}`
  and $`V^\perp = V` for every nontrivial continuous character of $`\mathbb{A}` trivial on $`K`, in
  the form of {name (full := TauCeti.GlobalNumberFields.adeleRing_selfDual)}`adeleRing_selfDual`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §4.1.
* A. Weil, _Basic Number Theory_, Chapter IV, §2.

The Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo, commit 6dfe34ef2e)
proves the one-dimensional annihilator statement $`K^\perp = K` (the source's annihilator lemma for
the diagonal in [RiemannMasullo/AppA\_AlgebraicNT/Sec3.lean][Sec3]); it has no version for a vector
space with a pairing.

[Sec3]: https://github.com/mccorvie/riemann-masullo/blob/6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c/RiemannMasullo/AppA_AlgebraicNT/Sec3.lean
-/

public section

noncomputable section

open Function Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  {ψ : AddChar 𝔸[K] Circle} {B : LinearMap.BilinForm K V}

/-- *The adelic pairing map is bijective*: for a nontrivial continuous character {lean}`ψ` of
$`\mathbb{A}` trivial on {lean}`K` and a nondegenerate form {lean}`B` on {lean}`V`, every continuous
character of $`V_{\mathbb{A}}` is $`x \mapsto \psi(B_{\mathbb{A}}(x, y))` for exactly one
$`y \in V_{\mathbb{A}}`. -/
theorem adeleTensorPairingDual_bijective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) :
    Bijective (AddChar.pairingDual ψ (B.baseChange 𝔸[K]) hψ (continuous_baseChange_adele B)) :=
  have := IsModuleTopology.toContinuousSMul 𝔸[K] (𝔸[K] ⊗[K] V)
  AddChar.pairingDual_bijective_of_isPrimitive hψ _
    (isPrimitive_of_forall_algebraMap_eq_one hψ h1 hK)
    (fun _ ↦ exists_eq_mulShift_of_forall_algebraMap_eq_one hψ h1 hK)
    (LinearMap.BilinForm.bijective_flip_baseChange hB)

variable (ψ B) in
/-- *Pontryagin self-duality of $`V_{\mathbb{A}}`*: for a nontrivial continuous character {lean}`ψ`
of $`\mathbb{A}` trivial on {lean}`K` and a nondegenerate form {lean}`B` on {lean}`V`,
$`y \mapsto (x \mapsto \psi(B_{\mathbb{A}}(x, y)))` is an isomorphism of topological groups from
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` onto its Pontryagin dual. -/
def adeleTensorPairingContinuousMulEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) :
    Multiplicative (𝔸[K] ⊗[K] V) ≃ₜ* PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)) :=
  letI := IsModuleTopology.isTopologicalAddGroup 𝔸[K] (𝔸[K] ⊗[K] V)
  AddChar.pairingContinuousMulEquivOfBijective ψ _ hψ _
    (adeleTensorPairingDual_bijective hψ h1 hK hB)

/-- {name}`adeleTensorPairingContinuousMulEquiv` sends {lean}`y` to the character
$`x \mapsto \psi(B_{\mathbb{A}}(x, y))`.
-/
@[simp]
theorem adeleTensorPairingContinuousMulEquiv_apply_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) (y x : 𝔸[K] ⊗[K] V) :
    adeleTensorPairingContinuousMulEquiv ψ B hψ h1 hK hB (.ofAdd y) (.ofAdd x) =
      ψ (B.baseChange 𝔸[K] x y) := by
  let := IsModuleTopology.isTopologicalAddGroup 𝔸[K] (𝔸[K] ⊗[K] V)
  rw [adeleTensorPairingContinuousMulEquiv,
    AddChar.pairingContinuousMulEquivOfBijective_apply_apply]

omit [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] in
/-- *{lean}`V` is its own annihilator in $`V_{\mathbb{A}}`*: for a nontrivial continuous character
{lean}`ψ` of $`\mathbb{A}` trivial on {lean}`K` and a nondegenerate form {lean}`B` on {lean}`V`, an
element $`y \in V_{\mathbb{A}}` satisfies $`\psi (B_{\mathbb{A}} (1 \otimes v) y) = 1` for every
$`v \in V` exactly when $`y = 1 \otimes w` for some $`w \in V`. -/
theorem forall_baseChange_one_tmul_eq_one_iff (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate) (y : 𝔸[K] ⊗[K] V) :
    (∀ v : V, ψ (B.baseChange 𝔸[K] (1 ⊗ₜ v) y) = 1) ↔
      y ∈ Set.range fun w : V ↦ (1 : 𝔸[K]) ⊗ₜ[K] w := by
  classical
  refine ⟨fun hy ↦ ?_, ?_⟩
  · let b := Module.finBasis K V
    let E := b.baseChange 𝔸[K]
    -- Each coordinate of `y` in the basis `1 ⊗ bᵢ` lies in the annihilator `K` of `K`.
    have hc (i : Fin (finrank K V)) : E.repr y i ∈ Set.range (algebraMap K 𝔸[K]) := by
      refine (forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one hψ h1 hK _).1
        fun t ↦ ?_
      simpa [TensorProduct.tmul_smul, LinearMap.BilinForm.baseChange_one_tmul_dualBasis,
        Algebra.smul_def] using hy (t • B.dualBasis hB b i)
    choose k hk using hc
    refine ⟨b.equivFun.symm k, E.ext_elem fun i ↦ ?_⟩
    rw [Basis.baseChange_repr_tmul, ← hk, Algebra.smul_def, mul_one,
      ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨w, rfl⟩ v
    rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
    exact hK _

/-- *Characters of $`V_{\mathbb{A}} / V`*: for a nontrivial continuous character {lean}`ψ` of
$`\mathbb{A}` trivial on {lean}`K` and a nondegenerate form {lean}`B` on {lean}`V`, every continuous
character {lean}`χ` of $`V_{\mathbb{A}}` trivial on {lean}`V` is
$`x \mapsto \psi (B_{\mathbb{A}} x (1 \otimes w))` for exactly one $`w \in V`. -/
theorem existsUnique_eq_baseChange_one_tmul (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hB : B.Nondegenerate)
    (χ : PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)))
    (hχ : ∀ v : V, χ (.ofAdd (1 ⊗ₜ v)) = 1) :
    ∃! w : V, ∀ x, χ (.ofAdd x) = ψ (B.baseChange 𝔸[K] x (1 ⊗ₜ w)) := by
  have hbij := adeleTensorPairingDual_bijective hψ h1 hK hB
  obtain ⟨y, rfl⟩ := hbij.2 χ
  obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
  obtain ⟨w, rfl⟩ := (forall_baseChange_one_tmul_eq_one_iff hψ h1 hK hB y).1 fun v ↦ by
    rw [← hχ v, AddChar.pairingDual_apply_apply]
  refine ⟨w, fun x ↦ AddChar.pairingDual_apply_apply ..,
    fun w' hw' ↦ Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := 𝔸[K]) V ?_⟩
  refine Multiplicative.ofAdd.injective (hbij.1 (PontryaginDual.ext fun x ↦ ?_))
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  exact (AddChar.pairingDual_apply_apply ..).trans (hw' x).symm

variable (K) in
/-- *Self-duality of $`V_{\mathbb{A}}`*: for a nondegenerate bilinear form {lean}`B` on a
finite-dimensional {lean}`K`-vector space {lean}`V` and every nontrivial continuous character
{lean}`ψ` of $`\mathbb{A}` trivial on {lean}`K`, the map
$`y \mapsto \psi (B_{\mathbb{A}} (\cdot, y))` is a homeomorphism of
$`V_{\mathbb{A}} = \mathbb{A} \otimes_{K} V` onto its Pontryagin dual under which the annihilator of
{lean}`V` is {lean}`V`. For $`V = K` and $`B(x, y) = x y` this is {name}`adeleRing_selfDual`. -/
theorem adeleTensor_selfDual (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (ψ : PontryaginDual (Multiplicative 𝔸[K])) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (.ofAdd (algebraMap K 𝔸[K] ξ)) = 1) :
    ∃ e : 𝔸[K] ⊗[K] V ≃ₜ PontryaginDual (Multiplicative (𝔸[K] ⊗[K] V)),
      (∀ x y, e y (.ofAdd x) = ψ (.ofAdd (B.baseChange 𝔸[K] x y))) ∧
      ∀ y, (∀ v : V, ψ (.ofAdd (B.baseChange 𝔸[K] (1 ⊗ₜ v) y)) = 1) ↔
        y ∈ Set.range fun w : V ↦ (1 : 𝔸[K]) ⊗ₜ[K] w := by
  have h1' : ψ.toAddChar ≠ 1 := by rwa [Ne, PontryaginDual.toAddChar_eq_one_iff]
  have hK' (ξ : K) : ψ.toAddChar (algebraMap K 𝔸[K] ξ) = 1 := by
    rw [PontryaginDual.toAddChar_apply, hK]
  refine ⟨Homeomorph.ofAdd.trans (adeleTensorPairingContinuousMulEquiv ψ.toAddChar B
    ψ.continuous_toAddChar h1' hK' hB).toHomeomorph, fun x y ↦ ?_, fun y ↦ ?_⟩
  · simp
  simpa only [PontryaginDual.toAddChar_apply] using
    forall_baseChange_one_tmul_eq_one_iff ψ.continuous_toAddChar h1' hK' hB y

end TauCeti.GlobalNumberFields
