/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Conway.Aut
public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.StandardAut
public import TauCeti.RepresentationTheory.InvariantForm.Normalizer
import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# The group of shape $`2^{1+24}.\mathrm{Co}_1` on the module $`4096_x`

Conway's group $`Q_x`, the diagonal extension of the Parker loop, is an extraspecial group of order
$`2^{25}`, and its monomial representation $`\rho` on the functions on the extended binary Golay
code is the module $`4096_x`: a faithful absolutely irreducible representation of degree $`2^{12}`,
over any field $`k` of characteristic not two, preserving the standard bilinear form
$`\sum_c f_1(c) \, f_2(c)`. The automorphisms of $`Q_x` that induce on its quotient by the centre,
the Leech lattice modulo two, the action of an element of the first Conway group form the group
{name}`TauCeti.BinaryGolay.conwayAut` of shape $`2^{24}.\mathrm{Co}_1`.

This file studies the group {forward}`TauCeti.BinaryGolay.conwayNormalizer` of the invertible
operators $`T` on $`4096_x` that preserve the standard bilinear form, normalize the image of $`Q_x`,
and induce on $`Q_x` an automorphism $`\alpha` above $`\mathrm{Co}_1`, the one with
$`\rho(\alpha(g)) = T \rho(g) T^{-1}`. Throughout, $`k` is a field of characteristic not two.

* Every automorphism of $`Q_x` above $`\mathrm{Co}_1` is induced by such an operator
  ({forward}`TauCeti.BinaryGolay.conwayNormalizerAutHom_surjective`). Every automorphism of $`Q_x`
  is induced by a similitude of the form; that the similitude can be taken to be an isometry uses
  that $`\mathrm{Co}_1` is perfect.
* The operator is determined up to a sign
  ({forward}`TauCeti.BinaryGolay.ker_conwayNormalizerAutHom`), so the group is a double cover of the
  group of the automorphisms above $`\mathrm{Co}_1`, of order $`2^{25} \cdot |\mathrm{Co}_1|`
  ({forward}`TauCeti.BinaryGolay.natCard_conwayNormalizer`).
* The group maps onto $`\mathrm{Co}_1` ({forward}`TauCeti.BinaryGolay.conwayNormalizerHom`,
  {forward}`TauCeti.BinaryGolay.conwayNormalizerHom_surjective`), and the kernel is the image of
  $`Q_x` ({forward}`TauCeti.BinaryGolay.ker_conwayNormalizerHom`): the operator $`-1` is the image
  of the central element $`x_{-1}`. Hence the group is an extension of $`\mathrm{Co}_1` by the
  extraspecial group $`Q_x`, a group of shape $`2^{1+24}.\mathrm{Co}_1`.
* The group contains the operators of the standard automorphisms of the Parker loop
  ({forward}`TauCeti.BinaryGolay.asGroupHom_standardAutRepresentation_mem_conwayNormalizer`), which
  lie above the coordinate permutations in $`\mathrm{Co}_1`.

In Conway's construction of the Monster, the centralizer $`2^{1+24}.\mathrm{Co}_1` of an involution
acts on the tensor product of $`4096_x` with the $`24`-dimensional space of the Leech lattice, an
element acting through an operator of the group of this file paired with an isometry of the Leech
lattice above the same element of $`\mathrm{Co}_1`; the two signs cancel. That construction is not
carried out in this file.

## Main definitions

* {forward}`TauCeti.BinaryGolay.conwayNormalizer`: the group of the isometries of $`4096_x`
  normalizing the image of $`Q_x` above $`\mathrm{Co}_1`.
* {forward}`TauCeti.BinaryGolay.conwayNormalizerAutHom`: the homomorphism from that group to the
  group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1`.
* {forward}`TauCeti.BinaryGolay.conwayNormalizerHom`: the homomorphism from that group to
  $`\mathrm{Co}_1`.

## Main results

* {forward}`TauCeti.BinaryGolay.conwayNormalizerAutHom_surjective`: every automorphism of $`Q_x`
  above $`\mathrm{Co}_1` is induced by an isometry of $`4096_x`.
* {forward}`TauCeti.BinaryGolay.ker_conwayNormalizerAutHom`: the isometries inducing the trivial
  automorphism are $`1` and $`-1`.
* {forward}`TauCeti.BinaryGolay.natCard_conwayNormalizer`: the group has order
  $`2^{25} \cdot |\mathrm{Co}_1|`.
* {forward}`TauCeti.BinaryGolay.conwayNormalizerHom_surjective`,
  {forward}`TauCeti.BinaryGolay.ker_conwayNormalizerHom`: the homomorphism to $`\mathrm{Co}_1` is
  onto, with kernel the image of $`Q_x`.
* {forward}`TauCeti.BinaryGolay.conwayNormalizerHom_standardAutRepresentation`: the operator of a
  standard automorphism of the loop lies above the coordinate permutation in $`\mathrm{Co}_1`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math.
  *79* (1985), 513–540.
* G. Höhn and M. Seysen, _The order of the Monster finite simple group_, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop DiagonalExtension Sporadic Matrix

variable (k : Type*) [Field k] [NeZero (2 : k)] (θ : LoopFactorSet code)

/-- *The group of shape $`2^{1+24}.\mathrm{Co}_1` on the module $`4096_x`*: the invertible operators
on the functions on the extended binary Golay code that preserve the standard bilinear form,
normalize the image of Conway's group $`Q_x` under its monomial representation, and induce on $`Q_x`
an automorphism above the first Conway group
({forward}`TauCeti.BinaryGolay.mem_conwayNormalizer_iff`).
-/
noncomputable def conwayNormalizer : Subgroup ((code → k) →ₗ[k] (code → k))ˣ :=
  letI := Fintype.ofFinite code
  (representation k θ).isometryNormalizer
    (representation_injective k θ) (dotProductBilin k k) (conwayAut θ)

/-- The group {name}`TauCeti.BinaryGolay.conwayNormalizer` is the group of the isometries of the
standard bilinear form that normalize the image of the monomial representation of $`Q_x` above the
group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1`. -/
theorem conwayNormalizer_def :
    conwayNormalizer k θ =
      letI := Fintype.ofFinite code
      (representation k θ).isometryNormalizer
        (representation_injective k θ) (dotProductBilin k k) (conwayAut θ) :=
  (rfl)

variable {k θ}

/-- An invertible operator {lean}`T` on $`4096_x` lies in the group $`2^{1+24}.\mathrm{Co}_1`
exactly when it preserves the standard bilinear form and intertwines the monomial representation
$`\rho` of $`Q_x` with its twist $`\rho \circ \alpha` by an automorphism $`\alpha` of $`Q_x` above
$`\mathrm{Co}_1`. -/
theorem mem_conwayNormalizer_iff {T : ((code → k) →ₗ[k] (code → k))ˣ} :
    T ∈ conwayNormalizer k θ ↔
      letI := Fintype.ofFinite code
      (∀ f₁ f₂ : code → k, (T : (code → k) →ₗ[k] (code → k)) f₁ ⬝ᵥ
        (T : (code → k) →ₗ[k] (code → k)) f₂ = f₁ ⬝ᵥ f₂) ∧
      ∃ α ∈ conwayAut θ, ∀ g, representation k θ (α g) *
        (T : (code → k) →ₗ[k] (code → k)) =
          (T : (code → k) →ₗ[k] (code → k)) * representation k θ g := by
  rw [conwayNormalizer_def, Representation.mem_isometryNormalizer_iff, BilinForm.isIsometry_iff]
  simp only [dotProductBilin_apply_apply]

/-! ### The automorphism of $`Q_x` induced by an operator -/

variable (k θ) in
/-- *The automorphism of $`Q_x` induced by an operator of the group $`2^{1+24}.\mathrm{Co}_1`*: the
homomorphism to the group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1` sending an operator
$`T` to the automorphism $`\alpha` with $`\rho(\alpha(g)) = T \rho(g) T^{-1}`, for the monomial
representation $`\rho` of $`Q_x` ({forward}`TauCeti.BinaryGolay.conwayNormalizerAutHom_eq_iff`). -/
noncomputable def conwayNormalizerAutHom : conwayNormalizer k θ →* conwayAut θ :=
  letI := Fintype.ofFinite code
  (representation k θ).isometryNormalizerHom
    (representation_injective k θ) (dotProductBilin k k) (conwayAut θ)

/-- The automorphism of $`Q_x` induced by an operator {lean}`T` of the group
$`2^{1+24}.\mathrm{Co}_1` is the unique automorphism {lean}`α` such that {lean}`T` intertwines the
monomial representation $`\rho` with $`\rho \circ \alpha`. -/
theorem conwayNormalizerAutHom_eq_iff {T : conwayNormalizer k θ} {α : conwayAut θ} :
    conwayNormalizerAutHom k θ T = α ↔
      ∀ g, representation k θ ((α : MulAut (DiagonalExtension θ)) g) *
        ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) =
          ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) *
            representation k θ g :=
  Representation.isometryNormalizerHom_eq_iff

/-- The automorphism $`\alpha` of $`Q_x` induced by an operator {lean}`T` of the group
$`2^{1+24}.\mathrm{Co}_1` satisfies $`\rho(\alpha(g)) \, T = T \rho(g)`, for the monomial
representation $`\rho` of $`Q_x`. -/
@[simp]
theorem representation_conwayNormalizerAutHom_apply_mul (T : conwayNormalizer k θ)
    (g : DiagonalExtension θ) :
    representation k θ
        ((conwayNormalizerAutHom k θ T : MulAut (DiagonalExtension θ)) g) *
        ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) =
      ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) *
        representation k θ g :=
  conwayNormalizerAutHom_eq_iff.mp rfl g

variable (k θ) in
/-- *Every automorphism of $`Q_x` above $`\mathrm{Co}_1` is induced by an isometry of $`4096_x`*:
the homomorphism {name}`TauCeti.BinaryGolay.conwayNormalizerAutHom` is onto the group of the
automorphisms of $`Q_x` above $`\mathrm{Co}_1`. Every automorphism of $`Q_x` is induced by a
similitude of the standard bilinear form; the similitude can be taken to be an isometry because
$`\mathrm{Co}_1` is perfect. -/
theorem conwayNormalizerAutHom_surjective :
    Function.Surjective (conwayNormalizerAutHom k θ) :=
  letI := Fintype.ofFinite code
  (isInvariantForm_representation_dotProductBilin k θ).isometryNormalizerHom_surjective
      dotProductBilin_ne_zero
      (isAbsolutelyIrreducible_representation k θ)
      (fun α _ ↦ normalizerHom_representation_surjective k θ α)
      (conwayAut_le_commutator_sup_range_conj θ)

variable (k θ) in
/-- *An operator of the group $`2^{1+24}.\mathrm{Co}_1` is determined up to a sign by the
automorphism of $`Q_x` it induces*: the operators of the group inducing the trivial automorphism are
$`1` and $`-1`. -/
theorem ker_conwayNormalizerAutHom :
    (conwayNormalizerAutHom k θ).ker =
      (Subgroup.zpowers (-1 : ((code → k) →ₗ[k] (code → k))ˣ)).subgroupOf
        (conwayNormalizer k θ) :=
  letI := Fintype.ofFinite code
  (isInvariantForm_representation_dotProductBilin k θ).ker_isometryNormalizerHom
      dotProductBilin_ne_zero
      (isAbsolutelyIrreducible_representation k θ)

variable (k θ) in
/-- *The group of shape $`2^{1+24}.\mathrm{Co}_1` on $`4096_x` has order
$`2^{25} \cdot |\mathrm{Co}_1|`*, which is {lean}`139511839126336328171520000`: it is a double cover
of the group of the automorphisms of $`Q_x` above $`\mathrm{Co}_1`, of order
$`2^{24} \cdot |\mathrm{Co}_1|`. -/
theorem natCard_conwayNormalizer :
    Nat.card (conwayNormalizer k θ) = 139511839126336328171520000 :=
  letI := Fintype.ofFinite code
  ((isInvariantForm_representation_dotProductBilin k θ).natCard_isometryNormalizer
      dotProductBilin_ne_zero
      (isAbsolutelyIrreducible_representation k θ)
      (fun α _ ↦ normalizerHom_representation_surjective k θ α)
      (conwayAut_le_commutator_sup_range_conj θ)).trans (by rw [natCard_conwayAut])

/-! ### The operators of $`Q_x` -/

variable (k) in
/-- The operators of Conway's group $`Q_x` on $`4096_x` lie in the group $`2^{1+24}.\mathrm{Co}_1`.
-/
theorem asGroupHom_representation_mem_conwayNormalizer (g : DiagonalExtension θ) :
    (representation k θ).asGroupHom g ∈ conwayNormalizer k θ :=
  letI := Fintype.ofFinite code
  (isInvariantForm_representation_dotProductBilin k θ).asGroupHom_mem_isometryNormalizer
      (conj_mem_conwayAut θ g)

variable (k) in
/-- The operator of an element {lean}`g` of $`Q_x` induces on $`Q_x` the conjugation by {lean}`g`.
-/
@[simp]
theorem conwayNormalizerAutHom_asGroupHom_representation (g : DiagonalExtension θ) :
    conwayNormalizerAutHom k θ ⟨_, asGroupHom_representation_mem_conwayNormalizer k g⟩ =
      ⟨MulAut.conj g, conj_mem_conwayAut θ g⟩ :=
  letI := Fintype.ofFinite code
  (isInvariantForm_representation_dotProductBilin k θ).isometryNormalizerHom_asGroupHom
      (conj_mem_conwayAut θ g)

/-! ### The homomorphism onto $`\mathrm{Co}_1` -/

variable (k θ) in
/-- *The homomorphism from the group $`2^{1+24}.\mathrm{Co}_1` on $`4096_x` to $`\mathrm{Co}_1`*: an
operator $`T` is sent to the element of $`\mathrm{Co}_1` below the automorphism of $`Q_x` induced by
$`T`. -/
noncomputable def conwayNormalizerHom : conwayNormalizer k θ →* Co1 :=
  (conwayAutHom θ).comp (conwayNormalizerAutHom k θ)

/-- The element of $`\mathrm{Co}_1` below an operator of the group $`2^{1+24}.\mathrm{Co}_1` is the
element below the automorphism of $`Q_x` induced by the operator. -/
theorem conwayNormalizerHom_apply (T : conwayNormalizer k θ) :
    conwayNormalizerHom k θ T = conwayAutHom θ (conwayNormalizerAutHom k θ T) :=
  (rfl)

variable (k θ) in
/-- *Every element of $`\mathrm{Co}_1` is below an operator of the group $`2^{1+24}.\mathrm{Co}_1`
on $`4096_x`.* -/
theorem conwayNormalizerHom_surjective : Function.Surjective (conwayNormalizerHom k θ) :=
  (conwayAutHom_surjective θ).comp (conwayNormalizerAutHom_surjective k θ)

variable (k θ) in
/-- *The kernel of the homomorphism to $`\mathrm{Co}_1` is the image of $`Q_x`*: an operator of the
group $`2^{1+24}.\mathrm{Co}_1` on $`4096_x` is above the identity of $`\mathrm{Co}_1` exactly when
it is the operator of an element of $`Q_x`. Such an operator induces an inner automorphism of
$`Q_x`, so it is the operator of an element of $`Q_x` up to a sign, and $`-1` is the operator of the
central element $`x_{-1}`. -/
theorem ker_conwayNormalizerHom :
    (conwayNormalizerHom k θ).ker =
      (representation k θ).asGroupHom.range.subgroupOf
        (conwayNormalizer k θ) := by
  let _ : Fintype code := Fintype.ofFinite code
  have hz : representation k θ (ofLoop (-1)) = -1 :=
    LinearMap.ext fun f ↦ representation_ofLoop_neg_one k θ f
  ext T
  exact conwayAutHom_eq_one_iff.trans
    ((isInvariantForm_representation_dotProductBilin k θ).isometryNormalizerHom_mem_range_conj_iff
        dotProductBilin_ne_zero
        (isAbsolutelyIrreducible_representation k θ) hz)

/-! ### The operators of the standard automorphisms -/

variable (k) in
/-- *The operators of the standard automorphisms of the Parker loop lie in the group
$`2^{1+24}.\mathrm{Co}_1`*: Conway's elements $`x_{\pi}` act on $`4096_x` by isometries normalizing
the image of $`Q_x`. -/
theorem asGroupHom_standardAutRepresentation_mem_conwayNormalizer (p : standardAut θ) :
    (standardAutRepresentation k θ).asGroupHom p ∈ conwayNormalizer k θ :=
  letI := Fintype.ofFinite code
  mem_conwayNormalizer_iff.mpr
    ⟨standardAutRepresentation_dotProduct_standardAutRepresentation k p, _,
      toMulAut_mem_conwayAut p, fun g ↦ (standardAutRepresentation_mul_representation k p g).symm⟩

variable (k) in
/-- The operator of a standard automorphism {lean}`p` of the Parker loop induces on $`Q_x` the
automorphism given by {lean}`p`. -/
@[simp]
theorem conwayNormalizerAutHom_standardAutRepresentation (p : standardAut θ) :
    conwayNormalizerAutHom k θ
        ⟨_, asGroupHom_standardAutRepresentation_mem_conwayNormalizer k p⟩ =
      ⟨_, toMulAut_mem_conwayAut p⟩ :=
  conwayNormalizerAutHom_eq_iff.mpr
    fun g ↦ (standardAutRepresentation_mul_representation k p g).symm

variable (k) in
/-- The element of $`\mathrm{Co}_1` below the operator of a standard automorphism of the Parker loop
above the coordinate permutation $`\sigma` is the coordinate permutation $`\pi_{\sigma}`. -/
theorem conwayNormalizerHom_standardAutRepresentation (p : standardAut θ) :
    conwayNormalizerHom k θ ⟨_, asGroupHom_standardAutRepresentation_mem_conwayNormalizer k p⟩ =
      (Co0.coordPermHom ((AdditiveCode.permutationAutToAddSubgroupMulEquiv
        BinaryGolay.code).symm p.val.2) : Co1) := by
  rw [conwayNormalizerHom_apply, conwayNormalizerAutHom_standardAutRepresentation,
    conwayAutHom_toMulAut]

end TauCeti.BinaryGolay
