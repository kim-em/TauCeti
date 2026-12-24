/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.FieldTheory.Galois.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Character sums of relative norms

Let $`L/F` be a finite Galois extension with group $`\Delta = \operatorname{Gal}(L/F)`, let $`O` be
a commutative ring and $`\chi` (a monoid homomorphism from $`\Delta` to $`O^x`) a linear character.
The group $`\Delta` acts on $`L^x`, hence $`O`-linearly on $`O \otimes L^x`, the multiplicative
group written additively with coefficients extended to $`O`. For an element $`z` of an extension
$`M` of $`L`, put

$`\xi_{\chi}(z) = S_{\chi}(1 \otimes N_{M/L}(z)) = \sum_{\delta \in \Delta} \chi(\delta)^{-1} \otimes \delta(N_{M/L} z) \in O \otimes L^x`,

here {forward_lean}`TauCeti.charSumNorm χ z`, where $`S_{\chi}` is the character sum
{name}`Representation.charSum`. Multiplicatively it is the twisted product
$`\prod_{\delta} \delta(N_{M/L} z)^{\chi(\delta)^{-1}}`.

With $`F = \mathbb{Q}`, $`M = \mathbb{Q}(\mu_f)`, $`L` the field cut out by an even Dirichlet
character $`\chi` of conductor $`f` and $`z = 1 - \zeta_f`, this is Rubin's generator
$`\xi_{L,\chi}` of the $`\chi`-part of the cyclotomic units; over the layers $`F = \mathbb{Q}_n` of
the cyclotomic $`\mathbb{Z}_p`-extension, with $`L = L_n` and $`M = \mathbb{Q}_n(\mu_{f p^{n+1}})`,
it is $`\xi_{n,\chi}`. Taking the relative norm to $`L` first keeps the element in $`O \otimes L^x`,
with no descent from $`O \otimes M^x`.

The basic properties are:

* $`\xi_{\chi}(z)` lies in the $`\chi`-eigensubmodule of $`O \otimes L^x`, so
  $`\delta \xi_{\chi}(z) = \chi(\delta) \xi_{\chi}(z)`;
* $`\xi_{\chi}` turns products into sums;
* if $`O` is a domain and $`\chi` is nontrivial, then $`\xi_{\chi}(c z) = \xi_{\chi}(z)` for every
  $`c \in F^x`, because the norm of $`c` is fixed by $`\Delta` and
  $`\sum_{\delta} \chi(\delta)^{-1} = 0`. In particular $`\xi_{\chi}(-z) = \xi_{\chi}(z)`, so the
  normalizations $`1 - \zeta` and $`\zeta - 1` give the same element;
* if $`M/F` is also finite Galois, the image of $`\xi_{\chi}(z)` in $`O \otimes M^x` is the
  character sum
  $`S_{\chi \circ \operatorname{res}}(1 \otimes z) = \sum_{\delta \in \operatorname{Gal}(M/F)} \chi(\delta|_L)^{-1} \otimes \delta z`
  over the larger group, where $`\operatorname{res} \colon \operatorname{Gal}(M/F) \to \Delta` is
  restriction. This is Rubin's product
  $`\prod_{\delta \in \operatorname{Gal}(M/F)} (\delta z)^{\chi^{-1}(\delta)}`: grouping the
  automorphisms by their restriction to $`L`, each fibre is a coset of $`\operatorname{Gal}(M/L)`
  and its product of conjugates is a conjugate of $`N_{M/L} z`.

## Main definitions

* {forward_lean}`TauCeti.charSumNorm χ z`: the character sum $`S_{\chi}(1 \otimes N_{M/L} z)` in
  $`O \otimes L^x`.

## Main results

* {forward}`TauCeti.charSumNorm_eq_sum`:
  $`\xi_{\chi}(z) = \sum_{\delta} \chi(\delta)^{-1} \otimes \delta(N_{M/L} z)`.
* {forward}`TauCeti.charSumNorm_mem_charEigenspace`,
  {forward}`TauCeti.baseChange_ofMulDistribMulAction_apply_charSumNorm`: $`\xi_{\chi}(z)` is a
  $`\chi`-eigenvector of the Galois action.
* {forward}`TauCeti.charSumNorm_mul`, {forward}`TauCeti.charSumNorm_one`,
  {forward}`TauCeti.charSumNorm_inv`, {forward}`TauCeti.charSumNorm_div`:
  $`\xi_{\chi}(z w) = \xi_{\chi}(z) + \xi_{\chi}(w)`, $`\xi_{\chi}(1) = 0`,
  $`\xi_{\chi}(z^{-1}) = -\xi_{\chi}(z)` and $`\xi_{\chi}(z / w) = \xi_{\chi}(z) - \xi_{\chi}(w)`.
* {forward}`TauCeti.charSumNorm_eq_zero`, {forward}`TauCeti.charSumNorm_neg`,
  {forward}`TauCeti.charSumNorm_units_map_algebraMap_mul`: for a nontrivial character with values in
  a domain, $`\xi_{\chi}` vanishes when the norm is Galois invariant, and so is unchanged by the
  sign and by scalars from $`F`.
* {forward}`TauCeti.baseChange_units_map_charSumNorm` and
  {forward}`TauCeti.baseChange_units_map_charSumNorm_eq_sum`: for $`M/F` finite Galois, the image of
  $`\xi_{\chi}(z)` in $`O \otimes M^x` is the character sum of $`1 \otimes z` for the character
  $`\chi \circ \operatorname{res}` of $`\operatorname{Gal}(M/F)`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147 (2000), Chapter III, §2.2,
  display (4), and §2.4, Definition 2.2.
-/

public section

open TensorProduct Representation

namespace TauCeti

variable {O F L M : Type*} [CommRing O] [Field F] [Field L] [Field M] [Algebra F L]
  [FiniteDimensional F L] [Algebra L M]

/-- *The character sum of a relative norm* $`\xi_{\chi}(z) = S_{\chi}(1 \otimes N_{M/L} z)` in
$`O \otimes L^x`, for a linear character {lean}`χ : Gal(L/F) →* Oˣ` and a unit {lean}`z` of an
extension {lean}`M` of {lean}`L`: the sum
$`\sum_{\delta} \chi(\delta)^{-1} \otimes \delta(N_{M/L} z)`
({forward}`TauCeti.charSumNorm_eq_sum`), multiplicatively the twisted product
$`\prod_{\delta} \delta(N_{M/L} z)^{\chi(\delta)^{-1}}`. For $`F = \mathbb{Q}`,
$`M = \mathbb{Q}(\mu_f)` and $`z = 1 - \zeta_f` it is Rubin's cyclotomic generator $`\xi_{L,\chi}`.
-/
noncomputable def charSumNorm (χ : (L ≃ₐ[F] L) →* Oˣ) (z : Mˣ) : O ⊗[ℤ] Additive Lˣ :=
  ((ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ).baseChange O).charSum χ
    ((1 : O) ⊗ₜ Additive.ofMul (Units.map (Algebra.norm L) z))

variable (χ : (L ≃ₐ[F] L) →* Oˣ)

theorem charSumNorm_def (z : Mˣ) :
    charSumNorm χ z = ((ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ).baseChange O).charSum χ
      ((1 : O) ⊗ₜ Additive.ofMul (Units.map (Algebra.norm L) z)) :=
  (rfl)

/-- $`\xi_{\chi}(z)` is the $`\chi^{-1}`-weighted sum of the Galois conjugates of
$`1 \otimes N_{M/L} z`. -/
theorem charSumNorm_eq_sum (z : Mˣ) :
    charSumNorm χ z = ∑ σ : L ≃ₐ[F] L, (((χ σ)⁻¹ : Oˣ) : O) •
      ((1 : O) ⊗ₜ Additive.ofMul (σ • Units.map (Algebra.norm L) z)) := by
  simp [charSumNorm_def, charSum_apply]

/-- *$`\xi_{\chi}(z)` lies in the {lean}`χ`-eigensubmodule* of $`O \otimes L^x`. -/
theorem charSumNorm_mem_charEigenspace (z : Mˣ) :
    charSumNorm χ z ∈ ((ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ).baseChange O).charEigenspace χ :=
  charSum_apply_mem _ χ _

/-- *The Galois action on $`\xi_{\chi}(z)`*: $`\delta \xi_{\chi}(z) = \chi(\delta) \xi_{\chi}(z)`
for every $`\delta \in \operatorname{Gal}(L/F)`. -/
@[simp]
theorem baseChange_ofMulDistribMulAction_apply_charSumNorm (σ : L ≃ₐ[F] L) (z : Mˣ) :
    (ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ σ).baseChange O (charSumNorm χ z) =
      (χ σ : O) • charSumNorm χ z := by
  rw [← baseChange_apply]
  exact (mem_charEigenspace_iff _ χ).1 (charSumNorm_mem_charEigenspace χ z) σ

/-- $`\xi_{\chi}` turns products into sums: $`\xi_{\chi}(z w) = \xi_{\chi}(z) + \xi_{\chi}(w)`. -/
@[simp]
theorem charSumNorm_mul (z w : Mˣ) :
    charSumNorm χ (z * w) = charSumNorm χ z + charSumNorm χ w := by
  simp [charSumNorm_def, ofMul_mul, tmul_add]

/-- $`\xi_{\chi}(1) = 0`. -/
@[simp]
theorem charSumNorm_one : charSumNorm χ (1 : Mˣ) = 0 := by
  simp [charSumNorm_def]

/-- $`\xi_{\chi}(z^{-1}) = -\xi_{\chi}(z)`. -/
@[simp]
theorem charSumNorm_inv (z : Mˣ) : charSumNorm χ z⁻¹ = -charSumNorm χ z :=
  eq_neg_of_add_eq_zero_left (by rw [← charSumNorm_mul, inv_mul_cancel, charSumNorm_one])

/-- $`\xi_{\chi}(z / w) = \xi_{\chi}(z) - \xi_{\chi}(w)`. -/
@[simp]
theorem charSumNorm_div (z w : Mˣ) :
    charSumNorm χ (z / w) = charSumNorm χ z - charSumNorm χ w := by
  rw [div_eq_mul_inv, charSumNorm_mul, charSumNorm_inv, sub_eq_add_neg]

/-- *$`\xi_{\chi}` vanishes on elements whose norm is fixed by the Galois group*, when {lean}`χ` is
nontrivial with values in a domain: the nontrivial character sum kills
$`\operatorname{Gal}(L/F)`-invariant vectors. -/
theorem charSumNorm_eq_zero [IsDomain O] (hχ : χ ≠ 1) {w : Mˣ}
    (hw : ∀ σ : L ≃ₐ[F] L, σ • Units.map (Algebra.norm L) w = Units.map (Algebra.norm L) w) :
    charSumNorm χ w = 0 :=
  charSum_apply_eq_zero_of_mem_invariants _ χ hχ fun σ ↦ by simp [hw]

/-- *The sign does not change $`\xi_{\chi}`* when {lean}`χ` is nontrivial with values in a domain:
$`\xi_{\chi}(-z) = \xi_{\chi}(z)`. So the normalizations $`1 - \zeta` and $`\zeta - 1` of the
cyclotomic numbers give the same $`\xi_{\chi}`. -/
theorem charSumNorm_neg [IsDomain O] (hχ : χ ≠ 1) (z : Mˣ) :
    charSumNorm χ (-z) = charSumNorm χ z := by
  rw [← neg_one_mul, charSumNorm_mul, add_eq_right]
  refine charSumNorm_eq_zero χ hχ fun σ ↦ Units.ext ?_
  have h : Algebra.norm L (-1 : M) = (-1) ^ Module.finrank L M := by
    rw [← map_one (algebraMap L M), ← map_neg, Algebra.norm_algebraMap]
  simp [h]

/-- *Scalars from the base field do not change $`\xi_{\chi}`* when {lean}`χ` is nontrivial with
values in a domain: $`\xi_{\chi}(c z) = \xi_{\chi}(z)` for $`c \in F^x`, because the norm of
{lean}`c` lies in {lean}`F` and so is fixed by $`\operatorname{Gal}(L/F)`. For the trivial character
this fails, already for $`F = L = M = \mathbb{Q}`, $`O = \mathbb{Z}` and $`c = 2`: then
$`\xi_1(2 z) = (1 \otimes 2) + \xi_1(z)`. -/
theorem charSumNorm_units_map_algebraMap_mul [Algebra F M] [IsScalarTower F L M] [IsDomain O]
    (hχ : χ ≠ 1) (c : Fˣ) (z : Mˣ) :
    charSumNorm χ (Units.map (algebraMap F M : F →* M) c * z) = charSumNorm χ z := by
  rw [charSumNorm_mul, add_eq_right]
  refine charSumNorm_eq_zero χ hχ fun σ ↦ Units.ext ?_
  have h : Algebra.norm L (algebraMap F M c) = algebraMap F L c ^ Module.finrank L M := by
    rw [IsScalarTower.algebraMap_apply F L M, Algebra.norm_algebraMap]
  simp [h]

section Galois

variable [Algebra F M] [IsScalarTower F L M] [FiniteDimensional F M] [IsGalois F M] [Normal F L]

/-- *The image of $`\xi_{\chi}(z)` in $`O \otimes M^x`* is the character sum
$`S_{\chi \circ \operatorname{res}}(1 \otimes z)` over $`\operatorname{Gal}(M/F)`, for the character
$`\chi \circ \operatorname{res}` of $`\operatorname{Gal}(M/F)` obtained by restricting automorphisms
to {lean}`L`. -/
theorem baseChange_units_map_charSumNorm (z : Mˣ) :
    (Units.map (algebraMap L M : L →* M)).toAdditive.toIntLinearMap.baseChange O
        (charSumNorm χ z) =
      ((ofMulDistribMulAction (M ≃ₐ[F] M) Mˣ).baseChange O).charSum
        (χ.comp (AlgEquiv.restrictNormalHom L)) ((1 : O) ⊗ₜ Additive.ofMul z) := by
  classical
  rw [charSumNorm_eq_sum, map_sum, charSum_apply,
    ← Finset.sum_fiberwise Finset.univ (AlgEquiv.restrictNormalHom (K₁ := M) L)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  -- the conjugates `δ z` over the fibre above `σ` multiply to `σ (N_{M/L} z)`
  have h : Units.map (algebraMap L M : L →* M) (σ • Units.map (Algebra.norm L) z) =
      ∏ δ ∈ Finset.univ.filter (fun δ : M ≃ₐ[F] M ↦ AlgEquiv.restrictNormalHom L δ = σ),
        δ • z := by
    ext
    simp only [Units.coe_map, AlgEquiv.smul_units_def, Units.coe_prod]
    exact (MonoidHom.prod_fiber_apply_eq_algebraMap_norm _
      (fun δ x ↦ AlgEquiv.restrictNormal_commutes δ L x) σ (z : M)).symm
  simp only [map_smul, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]
  rw [h]
  simp only [ofMul_prod, tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  simp [(Finset.mem_filter.1 hδ).2]

/-- *Rubin's product description of $`\xi_{\chi}(z)`*: its image in $`O \otimes M^x` is
$`\sum_{\delta \in \operatorname{Gal}(M/F)} \chi(\delta|_L)^{-1} \otimes \delta z`, multiplicatively
$`\prod_{\delta} (\delta z)^{\chi^{-1}(\delta|_L)}`. -/
theorem baseChange_units_map_charSumNorm_eq_sum (z : Mˣ) :
    (Units.map (algebraMap L M : L →* M)).toAdditive.toIntLinearMap.baseChange O
        (charSumNorm χ z) =
      ∑ δ : M ≃ₐ[F] M, (((χ (AlgEquiv.restrictNormalHom L δ))⁻¹ : Oˣ) : O) •
        ((1 : O) ⊗ₜ Additive.ofMul (δ • z)) := by
  simp [baseChange_units_map_charSumNorm, charSum_apply]

end Galois

end TauCeti
