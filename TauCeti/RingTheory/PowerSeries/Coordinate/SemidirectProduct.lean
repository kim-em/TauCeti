/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal coordinates as a semidirect product $`\mathbb{G}_m \ltimes \operatorname{Aut}^+(O)`

Over a commutative ring $`R`, the linear coefficient $`\varphi \mapsto \varphi'(0)` is a surjective
homomorphism from the group $`\operatorname{Aut}(O)(R)` of formal coordinates onto $`R^x`. Its
kernel is the group $`\operatorname{Aut}^+(O)(R)` of strict coordinates $`X + \sum b_i X^{i + 1}`,
and the homotheties $`X \mapsto u X` split it. Hence $`\operatorname{Aut}(O)(R)` is the semidirect
product $`\operatorname{Aut}^+(O)(R) \rtimes R^x`, in which $`u` acts on strict coordinates by
conjugation by its homothety, $`\varphi \mapsto u \varphi(u^{-1} X)`, multiplying $`b_i` by
$`u^{-i}`. The decomposition is natural in $`R`: base change of coefficients preserves strict
coordinates and homotheties.

This file packages the linear coefficient as a group extension
$`1 \to \operatorname{Aut}^+(O)(R) \to \operatorname{Aut}(O)(R) \to R^x \to 1` with the homothety
splitting, and obtains the semidirect product decomposition from Mathlib's
{name}`GroupExtension.Splitting.semidirectProductMulEquiv`.

## Main definitions

* {forward}`TauCeti.FormalCoordinate.linearCoeffGroupExtension` applied to $`R`: the extension of
  $`R^x` by the strict coordinates given by the linear coefficient.
* {forward}`TauCeti.FormalCoordinate.homothetySplitting` applied to $`R`: its splitting by the
  homotheties.
* {forward}`TauCeti.FormalCoordinate.homothetyConj` applied to $`R`: the action of $`R^x` on strict
  coordinates by conjugation by homotheties.
* {forward}`TauCeti.FormalCoordinate.semidirectProductMulEquiv` applied to $`R`: the isomorphism
  $`\operatorname{Aut}^+(O)(R) \rtimes R^x \simeq_{*} \operatorname{Aut}(O)(R)`, sending
  $`(\varphi, u)` to $`\varphi \circ (u X)`.

## Main results

* {forward}`TauCeti.FormalCoordinate.homothetyConj_strictCoeffsEquiv`: $`u` acts on the strict
  coordinate $`X + \sum b_i X^{i + 1}` by $`b_i \mapsto u^{-i} b_i`.
* {forward}`TauCeti.FormalCoordinate.map_semidirectProductMulEquiv`: the decomposition is natural in
  the coefficients.

## References

* E. Frenkel, _Langlands correspondence for loop groups_, Cambridge University Press (2007),
  §3.5.3.
-/

public section

open PowerSeries

namespace TauCeti.FormalCoordinate

variable (R : Type*) [CommRing R]

/-- The linear coefficient presents the formal coordinates over {lean}`R` as an extension of $`R^x`
by the strict coordinates $`X + \sum b_i X^{i + 1}`. -/
noncomputable def linearCoeffGroupExtension :
    GroupExtension (linearCoeff (R := R)).ker (FormalCoordinate R) Rˣ where
  inl := (linearCoeff (R := R)).ker.subtype
  rightHom := linearCoeff
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective u := ⟨homothety u, linearCoeff_homothety u⟩

@[simp]
theorem linearCoeffGroupExtension_inl_apply (φ : (linearCoeff (R := R)).ker) :
    (linearCoeffGroupExtension R).inl φ = φ :=
  (rfl)

@[simp]
theorem linearCoeffGroupExtension_rightHom :
    (linearCoeffGroupExtension R).rightHom = linearCoeff :=
  (rfl)

/-- The homotheties $`X \mapsto u X` split the linear coefficient. -/
noncomputable def homothetySplitting : (linearCoeffGroupExtension R).Splitting where
  __ := homothety
  rightInverse_rightHom := linearCoeff_homothety

@[simp]
theorem homothetySplitting_apply (u : Rˣ) : homothetySplitting R u = homothety u :=
  (rfl)

/-- The action of $`R^x` on the strict coordinates by conjugation by homotheties,
$`\varphi \mapsto \operatorname{homothety}(u) \cdot \varphi \cdot \operatorname{homothety}(u^{-1})`.
-/
noncomputable def homothetyConj : Rˣ →* MulAut (linearCoeff (R := R)).ker :=
  (homothetySplitting R).conjAct

variable {R}

/-- The action of {lean}`u` on a strict coordinate {lean}`φ` is the coordinate
$`u \varphi(u^{-1} X)`. -/
@[simp]
theorem coe_homothetyConj_apply (u : Rˣ) (φ : (linearCoeff (R := R)).ker) :
    (homothetyConj R u φ : FormalCoordinate R) = homothety u * φ * homothety u⁻¹ := by
  rw [map_inv]
  exact (linearCoeffGroupExtension R).inl_conjAct_comm (e := homothety u)

/-- The unit {lean}`u` acts on the strict coordinate $`X + \sum b_i X^{i + 1}` by multiplying $`b_i`
by $`u^{-i}`. -/
theorem homothetyConj_strictCoeffsEquiv (u : Rˣ) (b : ℕ+ → R) :
    homothetyConj R u (strictCoeffsEquiv b) =
      strictCoeffsEquiv fun i ↦ ((u⁻¹ : Rˣ) : R) ^ (i : ℕ) * b i := by
  refine Subtype.ext ?_
  rw [coe_homothetyConj_apply, coe_strictCoeffsEquiv_apply, coe_strictCoeffsEquiv_apply,
    ← homothety_inv_mul_ofStrictCoeffs_mul_homothety, inv_inv]

variable (R) in
/-- *Formal coordinates form a semidirect product $`\mathbb{G}_m \ltimes \operatorname{Aut}^+(O)`*:
the pair of a strict coordinate $`\varphi` and a unit $`u` corresponds to the coordinate
$`\varphi \circ (u X)`, and every formal coordinate decomposes uniquely in this way. -/
noncomputable def semidirectProductMulEquiv :
    (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ ≃* FormalCoordinate R :=
  (homothetySplitting R).semidirectProductMulEquiv

-- Mathlib has no `_apply` lemmas for `GroupExtension.Splitting.semidirectProductMulEquiv`, so the
-- next two lemmas unfold the `toFun` and `invFun` of
-- `GroupExtension.Splitting.semidirectProductToGroupExtensionEquiv` by `rfl`.
@[simp]
theorem semidirectProductMulEquiv_apply (x : (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ) :
    semidirectProductMulEquiv R x = x.left * homothety x.right :=
  (rfl)

/-- The unit component of a formal coordinate is its linear coefficient. -/
@[simp]
theorem semidirectProductMulEquiv_symm_apply_right (φ : FormalCoordinate R) :
    ((semidirectProductMulEquiv R).symm φ).right = linearCoeff φ :=
  (rfl)

/-- The strict component of a formal coordinate {lean}`φ` is $`\varphi \circ (u^{-1} X)`, where $`u`
is the linear coefficient of {lean}`φ`. -/
@[simp]
theorem coe_semidirectProductMulEquiv_symm_apply_left (φ : FormalCoordinate R) :
    (((semidirectProductMulEquiv R).symm φ).left : FormalCoordinate R) =
      φ * homothety (linearCoeff φ)⁻¹ := by
  have h := semidirectProductMulEquiv_apply ((semidirectProductMulEquiv R).symm φ)
  rw [MulEquiv.apply_symm_apply, semidirectProductMulEquiv_symm_apply_right] at h
  rw [map_inv, eq_mul_inv_iff_mul_eq, ← h]

/-- *The decomposition $`\operatorname{Aut}(O) = \mathbb{G}_m \ltimes \operatorname{Aut}^+(O)` is
natural in the coefficients*: base change along {lean}`f` sends the coordinate of a pair
$`(\varphi, u)` to the coordinate of $`(\operatorname{map}(f, \varphi), f(u))`. -/
theorem map_semidirectProductMulEquiv {S : Type*} [CommRing S] (f : R →+* S)
    (x : (linearCoeff (R := R)).ker ⋊[homothetyConj R] Rˣ) :
    map f (semidirectProductMulEquiv R x) =
      semidirectProductMulEquiv S
        ⟨⟨map f x.left, ker_linearCoeff_le_comap_map f x.left.property⟩, Units.map f x.right⟩ := by
  rw [semidirectProductMulEquiv_apply, semidirectProductMulEquiv_apply, map_mul, map_homothety]

end TauCeti.FormalCoordinate
