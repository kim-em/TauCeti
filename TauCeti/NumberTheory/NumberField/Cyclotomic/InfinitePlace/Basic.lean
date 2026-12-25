/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Galois
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

set_option doc.verso true

/-!
# Cyclotomic labels for infinite places

Over a field with a unique infinite place, an irreducible cyclotomic polynomial labels all the
infinite places of the cyclotomic extension by units modulo its order. To fix these labels, choose
an embedding whose infinite place is unramified over the base. The representative embedding at label
$`a` sends the chosen root of unity to the $`a`th power of its image under the basepoint embedding,
by {name (full := IsCyclotomicExtension.autEquivPow_symm_apply_zeta)}`autEquivPow_symm_apply_zeta`
and {name}`map_pow`.

This is the labeling of infinite places used in lsernau/grh-lean,
[New/Reduction/Data/FieldsAndPlaces.lean][FieldsAndPlaces] (the source's definition
[New.Parameters.placeMulEquiv][FieldsAndPlaces-282],
revision [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1)).

[FieldsAndPlaces]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean
[FieldsAndPlaces-282]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L282
-/

public section

namespace NumberField.InfinitePlace

open IsCyclotomicExtension Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Subsingleton (InfinitePlace K)] {n : ℕ} [IsCyclotomicExtension {n} K L]

/-- Label the infinite places of a cyclotomic extension by units modulo the order of the
roots of unity, relative to an unramified basepoint {lean}`w`. -/
noncomputable def equivUnitsZMod (w : InfinitePlace L) (hw : w.IsUnramified K)
    (h : Irreducible (cyclotomic n K)) : InfinitePlace L ≃ (ZMod n)ˣ := by
  haveI : NeZero n := ⟨ne_zero_of_irreducible_cyclotomic h⟩
  letI := IsCyclotomicExtension.isGalois {n} K L
  exact (w.galEquivOfSubsingleton hw).symm.trans (autEquivPow L h).toEquiv

/-- The basepoint has cyclotomic label $`1`. -/
@[simp]
theorem equivUnitsZMod_self (w : InfinitePlace L) (hw : w.IsUnramified K)
    (h : Irreducible (cyclotomic n K)) : w.equivUnitsZMod hw h w = 1 := by
  simp only [equivUnitsZMod, Equiv.trans_apply, galEquivOfSubsingleton_symm_self,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_one]

variable [NeZero n]

/-- The left Galois action on infinite places multiplies the cyclotomic label by the inverse of
the acting automorphism's label. -/
@[simp] theorem equivUnitsZMod_smul (w : InfinitePlace L) (hw : w.IsUnramified K)
    (h : Irreducible (cyclotomic n K)) (σ : Gal(L/K)) (v : InfinitePlace L) :
    w.equivUnitsZMod hw h (σ • v) = w.equivUnitsZMod hw h v * (autEquivPow L h σ)⁻¹ := by
  let := IsCyclotomicExtension.isGalois {n} K L
  simp only [equivUnitsZMod, Equiv.trans_apply, galEquivOfSubsingleton_symm_smul,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul, map_inv]

/-- The place of $`\varphi \circ \sigma` has the cyclotomic label of {lean}`σ`, relative to the
place of {lean}`φ`. -/
@[simp]
theorem equivUnitsZMod_mk_comp (φ : L →+* ℂ) (hφ : (mk φ).IsUnramified K)
    (h : Irreducible (cyclotomic n K)) (σ : Gal(L/K)) :
    (mk φ).equivUnitsZMod hφ h (mk (φ.comp σ)) = autEquivPow L h σ := by
  let := IsCyclotomicExtension.isGalois {n} K L
  rw [← galEquivOfSubsingleton_mk_apply φ hφ, galEquivOfSubsingleton_apply,
    equivUnitsZMod_smul, equivUnitsZMod_self, map_inv, inv_inv, one_mul]

/-- The place with label {lean}`a` is obtained by the inverse action of the corresponding
automorphism. -/
@[simp low]
theorem equivUnitsZMod_symm_apply (w : InfinitePlace L) (hw : w.IsUnramified K)
    (h : Irreducible (cyclotomic n K)) (a : (ZMod n)ˣ) :
    (w.equivUnitsZMod hw h).symm a = ((autEquivPow L h).symm a)⁻¹ • w := by
  simp only [equivUnitsZMod, Equiv.symm_trans_apply, Equiv.symm_symm,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv_symm, galEquivOfSubsingleton_apply]

/-- The place with label {lean}`a` is induced by precomposing the reference embedding with the
automorphism attached to {lean}`a` by {name}`autEquivPow`. -/
@[simp]
theorem equivUnitsZMod_symm_apply_mk (φ : L →+* ℂ) (hφ : (mk φ).IsUnramified K)
    (h : Irreducible (cyclotomic n K)) (a : (ZMod n)ˣ) :
    ((mk φ).equivUnitsZMod hφ h).symm a = mk (φ.comp ((autEquivPow L h).symm a)) := by
  rw [equivUnitsZMod_symm_apply, smul_mk, AlgEquiv.aut_inv, AlgEquiv.symm_symm]

end NumberField.InfinitePlace
