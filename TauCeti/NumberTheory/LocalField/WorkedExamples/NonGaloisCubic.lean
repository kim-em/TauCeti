/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Rational
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.FieldTheory.Kummer.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The non-Galois cubic $`\mathbb{Q}_5(\sqrt[3]{5})`

Adjoining a root of the Eisenstein polynomial $`X^3 - 5` to $`\mathbb{Q}_5` gives a totally ramified
cubic extension $`\mathbb{Q}_5(\sqrt[3]{5})`. It is *not* Galois: a nontrivial
$`\mathbb{Q}_5`-automorphism would send $`\sqrt[3]{5}` to $`\zeta \sqrt[3]{5}` for a primitive cube
root of unity $`\zeta`, and $`\zeta`, a root of the irreducible quadratic $`X^2 + X + 1` over
$`\mathbb{Q}_5` (since $`-3` is not a square in $`\mathbb{Q}_5`), would generate a quadratic
subfield of a cubic extension. So its automorphism group is trivial, of order
$`1 < 3 = [\mathbb{Q}_5(\sqrt[3]{5}) : \mathbb{Q}_5]`.

This makes $`\mathbb{Q}_5(\sqrt[3]{5})` the standard instance of a finite layer of $`p`-adic fields
whose automorphism group is finite but smaller than its degree. On such a layer the rational
decomposition
$`A(L) \otimes \mathbb{Q}_p \simeq \mathbb{Q}_p[\operatorname{Gal}(L/K)]^N \oplus \mathbb{Q}_p` of
the completed multiplicative module fails: here the two $`\mathbb{Q}_5`-dimensions are
$`[L : \mathbb{Q}_5] + 1 = 4` and $`N \cdot \#\operatorname{Aut}(L) + 1 = 2`
({name}`TauCeti.not_nonempty_padicCompletionUnits_tensorRat_linearEquiv_of_card_lt`). The field is
an explicit witness that the Galois hypothesis of that decomposition cannot be replaced by
finiteness of the automorphism group.

## Main definitions

* {forward}`TauCeti.NonGaloisCubic`: the field $`\mathbb{Q}_5(\sqrt[3]{5})`.
* {forward}`TauCeti.NonGaloisCubic.cbrtFive`: the cube root of $`5` generating it.

## Main results

* {forward}`TauCeti.NonGaloisCubic.finrank_eq_three`:
  $`[\mathbb{Q}_5(\sqrt[3]{5}) : \mathbb{Q}_5] = 3`.
* {forward}`TauCeti.NonGaloisCubic.eq_one_of_pow_three_eq_one`: $`\mathbb{Q}_5(\sqrt[3]{5})` has no
  nontrivial cube root of unity.
* {forward}`TauCeti.NonGaloisCubic.subsingleton_algEquiv`: the automorphism group of
  $`\mathbb{Q}_5(\sqrt[3]{5})/\mathbb{Q}_5` is trivial, so
  {forward}`TauCeti.NonGaloisCubic.natCard_algEquiv_lt_finrank` and
  {forward}`TauCeti.NonGaloisCubic.not_isGalois`.
* {forward}`TauCeti.NonGaloisCubic.not_nonempty_padicCompletionUnits_tensorRat_linearEquiv`: the
  rational decomposition of $`A(\mathbb{Q}_5(\sqrt[3]{5}))` as
  $`\mathbb{Z}_5[\operatorname{Aut}]`-module fails.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, (7.4.4).
* J.-P. Serre, _Local Fields_, Chapter I, §6.
-/

public section
noncomputable section

open Polynomial IntermediateField

namespace TauCeti

/-- The prime $`5`, as a {name}`Fact`, so that {lean}`ℚ_[5]` can be written. -/
instance NonGaloisCubic.factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The field $`\mathbb{Q}_5(\sqrt[3]{5})`, obtained from $`\mathbb{Q}_5` by adjoining a root of
$`X^3 - 5`. -/
def NonGaloisCubic : Type := AdjoinRoot (X ^ 3 - C 5 : ℚ_[5][X])

namespace NonGaloisCubic

/-- $`X^3 - 5` is irreducible over $`\mathbb{Q}_5`: it is Eisenstein at $`5`. -/
local instance factIrreducible : Fact (Irreducible (X ^ 3 - C 5 : ℚ_[5][X])) :=
  ⟨by
    have := X_pow_sub_C_irreducible_of_irreducible (R := ℤ_[5]) (K := ℚ_[5])
      PadicInt.irreducible_p three_ne_zero
    rwa [map_natCast, Nat.cast_ofNat] at this⟩

instance : Field NonGaloisCubic := inferInstanceAs (Field (AdjoinRoot (X ^ 3 - C 5 : ℚ_[5][X])))

instance : Algebra ℚ_[5] NonGaloisCubic :=
  inferInstanceAs (Algebra ℚ_[5] (AdjoinRoot (X ^ 3 - C 5 : ℚ_[5][X])))

/-- The power basis $`1, \sqrt[3]{5}, \sqrt[3]{5}^2` of $`\mathbb{Q}_5(\sqrt[3]{5})` over
$`\mathbb{Q}_5`. -/
private def powerBasis : PowerBasis ℚ_[5] NonGaloisCubic :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 3 - C 5 : ℚ_[5][X])).ne_zero

instance : FiniteDimensional ℚ_[5] NonGaloisCubic := powerBasis.finite

instance : CharZero NonGaloisCubic :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[5] NonGaloisCubic).injective

/-- The cube root $`\sqrt[3]{5}` of $`5` in $`\mathbb{Q}_5(\sqrt[3]{5})`, the class of {name}`X`. -/
def cbrtFive : NonGaloisCubic := AdjoinRoot.root (X ^ 3 - C 5 : ℚ_[5][X])

/-- The cube of $`\sqrt[3]{5}` is $`5`. -/
@[simp]
theorem cbrtFive_pow_three : cbrtFive ^ 3 = 5 :=
  (root_X_pow_sub_C_pow 3 (5 : ℚ_[5])).trans (map_ofNat (AdjoinRoot.of _) 5)

/-- $`\mathbb{Q}_5(\sqrt[3]{5})` is a cubic extension of $`\mathbb{Q}_5`. -/
theorem finrank_eq_three : Module.finrank ℚ_[5] NonGaloisCubic = 3 := by
  rw [powerBasis.finrank, powerBasis, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

/-- $`\mathbb{Q}_5(\sqrt[3]{5})` contains no nontrivial cube root of unity: such a root would
generate a quadratic subfield of a cubic extension. -/
theorem eq_one_of_pow_three_eq_one {ζ : NonGaloisCubic} (hζ : ζ ^ 3 = 1) : ζ = 1 := by
  by_contra hne
  have hq : ζ ^ 2 + ζ + 1 = 0 := by
    have h : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hmin : minpoly ℚ_[5] ζ = X ^ 2 + X + 1 :=
    (minpoly.eq_of_irreducible_of_monic Padic.irreducible_X_sq_add_X_add_one
      (by simpa using hq)
      (by monicity!)).symm
  have hdeg : Module.finrank ℚ_[5] ℚ_[5]⟮ζ⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ), hmin]
    compute_degree!
  have htower := Module.finrank_mul_finrank ℚ_[5] ℚ_[5]⟮ζ⟯ NonGaloisCubic
  rw [hdeg, finrank_eq_three] at htower
  omega

/-- Every $`\mathbb{Q}_5`-automorphism of $`\mathbb{Q}_5(\sqrt[3]{5})` fixes $`\sqrt[3]{5}`, since
the only cube root of unity in $`\mathbb{Q}_5(\sqrt[3]{5})` is $`1`. -/
theorem apply_cbrtFive (σ : NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic) : σ cbrtFive = cbrtFive := by
  have h5 : cbrtFive ≠ 0 := by
    intro h
    have := cbrtFive_pow_three
    rw [h, zero_pow three_ne_zero] at this
    exact (by norm_num : (0 : NonGaloisCubic) ≠ 5) this
  have hζ : (σ cbrtFive / cbrtFive) ^ 3 = 1 := by
    rw [div_pow, ← map_pow, cbrtFive_pow_three, map_ofNat, div_self (by norm_num)]
  exact (div_eq_one_iff_eq h5).mp (eq_one_of_pow_three_eq_one hζ)

/-- The automorphism group of $`\mathbb{Q}_5(\sqrt[3]{5})/\mathbb{Q}_5` is trivial. -/
instance subsingleton_algEquiv : Subsingleton (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic) :=
  ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ AlgHom.congr_fun
    (AdjoinRoot.algHom_ext (g₁ := (σ : NonGaloisCubic →ₐ[ℚ_[5]] NonGaloisCubic))
      (g₂ := (τ : NonGaloisCubic →ₐ[ℚ_[5]] NonGaloisCubic))
      ((apply_cbrtFive σ).trans (apply_cbrtFive τ).symm)) x⟩

/-- The automorphism group of $`\mathbb{Q}_5(\sqrt[3]{5})/\mathbb{Q}_5` has order $`1`, less than
the degree $`3`. -/
theorem natCard_algEquiv_lt_finrank :
    Nat.card (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic) < Module.finrank ℚ_[5] NonGaloisCubic := by
  rw [Nat.card_unique, finrank_eq_three]
  norm_num

/-- $`\mathbb{Q}_5(\sqrt[3]{5})/\mathbb{Q}_5` is not Galois. -/
theorem not_isGalois : ¬ IsGalois ℚ_[5] NonGaloisCubic := fun _ ↦
  natCard_algEquiv_lt_finrank.ne (IsGalois.card_aut_eq_finrank ℚ_[5] NonGaloisCubic)

open scoped TensorProduct in
/-- *The rational decomposition fails on the non-Galois cubic.*
$`A(\mathbb{Q}_5(\sqrt[3]{5})) \otimes \mathbb{Q}_5` is not
$`\mathbb{Z}_5[\operatorname{Aut}]`-isomorphic to
$`(\mathbb{Z}_5[\operatorname{Aut}]^1 \times \mathbb{Z}_5[\operatorname{Aut}] / I) \otimes \mathbb{Q}_5`,
for $`\operatorname{Aut}` the (trivial) automorphism group of
$`\mathbb{Q}_5(\sqrt[3]{5})/\mathbb{Q}_5` and $`I` its augmentation ideal: the two sides have
$`\mathbb{Q}_5`-dimensions $`3 + 1 = 4` and $`1 \cdot 1 + 1 = 2`. -/
theorem not_nonempty_padicCompletionUnits_tensorRat_linearEquiv :
    ¬ Nonempty ((Additive ↑(padicCompletionUnits 5 NonGaloisCubic) ⊗[ℤ_[5]] ℚ_[5])
      ≃ₗ[MonoidAlgebra ℤ_[5] (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic)]
      (((Fin 1 → MonoidAlgebra ℤ_[5] (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic)) ×
        (MonoidAlgebra ℤ_[5] (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic) ⧸
          RingHom.ker (MonoidAlgebra.augmentation ℤ_[5]
            (NonGaloisCubic ≃ₐ[ℚ_[5]] NonGaloisCubic)))) ⊗[ℤ_[5]] ℚ_[5])) := by
  have h := TauCeti.not_nonempty_padicCompletionUnits_tensorRat_linearEquiv_of_card_lt 5
    (K := ℚ_[5]) natCard_algEquiv_lt_finrank
  rwa [Module.finrank_self] at h

end NonGaloisCubic

end TauCeti
