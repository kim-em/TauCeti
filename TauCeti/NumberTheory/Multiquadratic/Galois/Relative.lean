/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.RelativeDegree
import TauCeti.FieldTheory.Galois.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Galois group of a multiquadratic field

For square roots $`\operatorname{root}(i)` of radicands $`d(i)` over a field $`K` with $`2 \ne 0`,
square-class independence makes $`M = K(\operatorname{root}_i : i)` an abelian Galois extension of
$`K` with group $`(\mathbb{Z}/2)^n`, and
{module}`TauCeti.NumberTheory.Multiquadratic.Subfield.Lattice` matches each intermediate field $`F`
of $`M / K` with the $`\mathbb{F}_2`-subspace $`U` of $`\iota \to \mathbb{Z}/2` consisting of the
sign patterns of the automorphisms that fix $`F`.
{module}`TauCeti.NumberTheory.Multiquadratic.RelativeDegree` records the relative _degree_
$`[M : F] = 2^{\dim U}`; this file records the relative _group_.

Two things happen. First, a relative automorphism restricts to a $`K`-automorphism, and those are
involutions, so $`\operatorname{Gal}(M/F)` has exponent dividing two; commutativity comes for free,
since Mathlib's tower instances for {name}`IsAbelianGalois` already make both halves of the tower
abelian Galois once {name}`TauCeti.Multiquadratic.isAbelianGalois` supplies
$`\operatorname{IsAbelianGalois}(K, M)`. So $`\operatorname{Gal}(M/F)` is again elementary abelian,
exactly as $`\operatorname{Gal}(M/K)` is. Second, the sign pattern identifies
$`\operatorname{Gal}(M/F)` precisely: restriction of scalars embeds it into
$`\operatorname{Gal}(M/K) \simeq (\mathbb{Z}/2)^n`, its image is exactly the subspace $`U` attached
to $`F`, and the resulting map

$`\operatorname{Gal}(M/F) \simeq_{*} \operatorname{Multiplicative}(U)`

is an isomorphism. Nothing is proved bijective by hand for this: it is Mathlib's
{name}`IntermediateField.fixingSubgroupEquiv` composed with the restriction of
{name}`TauCeti.Multiquadratic.galoisGroupEquiv` to the fixing subgroup of $`F`, whose image the
subfield dictionary already identifies with $`U`. Cardinalities then come from
{name}`IsGalois.card_aut_eq_finrank` together with the relative degrees of
{module}`TauCeti.NumberTheory.Multiquadratic.RelativeDegree`:
$`|\operatorname{Gal}(M/F)| = 2^{\dim U}` in general, and $`|\operatorname{Gal}(M/F)| = 2^{n - 1}`
over a quadratic subfield, the reading the genus-field constructions consume.

This is the group-theoretic half of the relative picture the genus-field constructions consume: the
genus field is multiquadratic over $`\mathbb{Q}`, and the group the genus theory identifies with
$`\operatorname{Cl}/\operatorname{Cl}^2` is its Galois group over the quadratic base
$`\mathbb{Q}(\sqrt{d})`, a relative group of exactly this shape.

## Main results

* {forward}`TauCeti.Multiquadratic.aut_top_over_intermediateField_mul_self_eq_one`: every relative
  automorphism is an involution.
* {forward}`TauCeti.Multiquadratic.aut_top_over_intermediateField_exponent_dvd_two`:
  $`\operatorname{Gal}(M/F)` has exponent dividing two.
* {forward}`TauCeti.Multiquadratic.galoisGroupEquivIntermediateFieldSubmodule`: the isomorphism
  $`\operatorname{Gal}(M/F) \simeq_{*} \operatorname{Multiplicative}(U)` given by the sign pattern
  of the restricted automorphism.
* {forward}`TauCeti.Multiquadratic.card_aut_top_over_intermediateField`:
  $`|\operatorname{Gal}(M/F)| = 2^{\dim U}`.
* {forward}`TauCeti.Multiquadratic.card_aut_top_over_intermediateField_of_finrank_eq_two`: over a
  quadratic subfield, $`|\operatorname{Gal}(M/F)| = 2^{n - 1}`.

## Provenance

The multiquadratic Galois group and the subfield/subspace dictionary refined here are migrated from
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), the formalization of
L. Alpöge's disproof of the uniform-constant Erdős unit-distance conjecture. The relative reading
assembles that dictionary with Mathlib's Galois correspondence
({name}`IntermediateField.fixingSubgroupEquiv`) and its abelian-extension tower instances
({name}`IsAbelianGalois.tower_top`).
-/

public section

open IntermediateField Module

namespace TauCeti.Multiquadratic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
  {d : ι → K} {root : ι → L}

/-- *Relative automorphisms of a multiquadratic field are involutions.* An {lean}`F`-automorphism of
$`M = K(\operatorname{root}_i : i)` restricts to a {lean}`K`-automorphism, and those square to the
identity ({name}`TauCeti.Multiquadratic.aut_mul_self_eq_one`). -/
theorem aut_top_over_intermediateField_mul_self_eq_one
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (F : IntermediateField K (adjoin K (Set.range root)))
    (σ : adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) :
    σ * σ = 1 :=
  AlgEquiv.restrictScalars_injective K (aut_mul_self_eq_one hroot (σ.restrictScalars K))

/-- *The relative Galois group has exponent dividing two.* As stated this needs no finiteness or
characteristic hypothesis, just as
{name (scope := "TauCeti.NumberTheory.Multiquadratic.Galois.Exponent")}`TauCeti.Multiquadratic.aut_exponent_dvd_two`
does not for $`\operatorname{Gal}(M/K)`. Under the extra hypotheses {lean}`[Finite ι]` and
{lean}`[NeZero (2 : K)]` of {name}`TauCeti.Multiquadratic.isAbelianGalois`, Mathlib's
{name}`IsAbelianGalois.tower_top` supplies commutativity as well, and then this says
$`\operatorname{Gal}(M/F)` is elementary abelian, exactly as $`\operatorname{Gal}(M/K)` is. -/
theorem aut_top_over_intermediateField_exponent_dvd_two
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (F : IntermediateField K (adjoin K (Set.range root))) :
    Monoid.exponent (adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) ∣ 2 := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro σ
  rw [pow_two]
  exact aut_top_over_intermediateField_mul_self_eq_one hroot F σ

/-- The sign pattern of a relative automorphism lies in the $`\mathbb{F}_2`-subspace attached to the
base field: by definition that subspace collects the sign patterns of the automorphisms fixing
{lean}`F`. -/
theorem signPattern_restrictScalars_mem [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root)))
    (σ : adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) :
    signPattern root (σ.restrictScalars K) ∈
      (intermediateFieldEquivSubmodule hroot hindep F).ofDual :=
  (mem_intermediateFieldEquivSubmodule_apply_ofDual_iff hroot hindep F _).mpr
    ⟨σ.restrictScalars K, F.restrictScalars_mem_fixingSubgroup σ, rfl⟩

/-- The image of the fixing subgroup of {lean}`F` under the sign-pattern Galois-group equivalence is
the subgroup underlying the $`\mathbb{F}_2`-subspace attached to {lean}`F`. This is
{name}`TauCeti.Multiquadratic.intermediateFieldEquivSubmodule_apply_ofDual`, read as an equality of
subgroups of $`\operatorname{Multiplicative}(\iota \to \mathbb{Z}/2)`. -/
private theorem fixingSubgroup_map_galoisGroupEquiv [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) :
    F.fixingSubgroup.map (galoisGroupEquiv hroot hindep : _ →* _)
      = Subgroup.toAddSubgroup'.symm
          ((intermediateFieldEquivSubmodule hroot hindep F).ofDual.toAddSubgroup) := by
  ext σ
  simp [intermediateFieldEquivSubmodule_apply_ofDual hroot hindep F]

/-- *The relative Galois group of a multiquadratic field is the subspace attached to its base.*
Under square-class independence, restricting an {lean}`F`-automorphism of
$`M = K(\operatorname{root}_i : i)` to {lean}`K` and reading its sign pattern is an isomorphism of
$`\operatorname{Gal}(M/F)` onto the $`\mathbb{F}_2`-subspace $`U` of $`\iota \to \mathbb{Z}/2` that
the subfield dictionary attaches to {lean}`F`. For $`F = \bot` the subspace is everything and this
is {name}`TauCeti.Multiquadratic.galoisGroupEquiv`.

No bijection is proved here: this is the composite of Mathlib's
{name}`IntermediateField.fixingSubgroupEquiv`, which inverts restriction of scalars, with the
restriction of {name}`TauCeti.Multiquadratic.galoisGroupEquiv` to the fixing subgroup of {lean}`F`,
whose image is $`U` by {name}`TauCeti.Multiquadratic.intermediateFieldEquivSubmodule_apply_ofDual`.
-/
noncomputable def galoisGroupEquivIntermediateFieldSubmodule [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) :
    (adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) ≃*
      Multiplicative ↥(intermediateFieldEquivSubmodule hroot hindep F).ofDual :=
  (IntermediateField.fixingSubgroupEquiv F).symm.trans
    (((galoisGroupEquiv hroot hindep).subgroupMap F.fixingSubgroup).trans
      (MulEquiv.subgroupCongr (fixingSubgroup_map_galoisGroupEquiv hroot hindep F)))

/-- The relative Galois equivalence sends an automorphism to the sign pattern of its restriction. -/
@[simp] theorem galoisGroupEquivIntermediateFieldSubmodule_apply [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root)))
    (σ : adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) :
    galoisGroupEquivIntermediateFieldSubmodule hroot hindep F σ =
      Multiplicative.ofAdd
        ⟨signPattern root (σ.restrictScalars K),
          signPattern_restrictScalars_mem hroot hindep F σ⟩ :=
  -- Both transports act as the identity on underlying sign vectors, so the value is the one
  -- `galoisGroupEquiv` reads off the restricted automorphism.
  Subtype.ext ((MulEquiv.coe_subgroupMap_apply (galoisGroupEquiv hroot hindep)
    F.fixingSubgroup ((IntermediateField.fixingSubgroupEquiv F).symm σ)).trans
      (galoisGroupEquiv_apply hroot hindep (σ.restrictScalars K)))

/-- The inverse of the relative Galois equivalence realizes a sign pattern {lean}`v` in the subspace
attached to {lean}`F` as the {lean}`F`-automorphism sending each generator $`\operatorname{root}_i`
to $`(-1)^{v_i} \cdot \operatorname{root}_i`. This is the relative reading of
{name}`TauCeti.Multiquadratic.galoisGroupEquiv_symm_apply_gen`. -/
@[simp] theorem galoisGroupEquivIntermediateFieldSubmodule_symm_apply_gen [Finite ι]
    [NeZero (2 : K)] (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root)))
    (v : (intermediateFieldEquivSubmodule hroot hindep F).ofDual) (i : ι) :
    ((galoisGroupEquivIntermediateFieldSubmodule hroot hindep F).symm (Multiplicative.ofAdd v))
        (gen root i) = (-1) ^ ((v : ι → ZMod 2) i).val * gen root i := by
  set σ := (galoisGroupEquivIntermediateFieldSubmodule hroot hindep F).symm
    (Multiplicative.ofAdd v)
  have hsign : signPattern root (σ.restrictScalars K) = (v : ι → ZMod 2) := by
    have happ := (galoisGroupEquivIntermediateFieldSubmodule hroot hindep F).apply_symm_apply
      (Multiplicative.ofAdd v)
    rw [galoisGroupEquivIntermediateFieldSubmodule_apply] at happ
    exact congrArg Subtype.val (Multiplicative.ofAdd.injective happ)
  -- `σ` and its restriction of scalars have the same underlying function.
  exact (aut_gen_eq_signPattern hroot (σ.restrictScalars K) i).trans (by rw [hsign])

/-- *The order of the relative Galois group of a multiquadratic field.* Under square-class
independence, the relative Galois group $`\operatorname{Gal}(M/F)` of
$`M = K(\operatorname{root}_i : i)` over an intermediate field {lean}`F` has order $`2^{\dim U}`,
where $`U` is the $`\mathbb{F}_2`-subspace of $`\iota \to \mathbb{Z}/2` attached to {lean}`F`. This
is the cardinality reading of
{name}`TauCeti.Multiquadratic.galoisGroupEquivIntermediateFieldSubmodule`, taken here from the
relative degree {name}`TauCeti.Multiquadratic.finrank_top_over_intermediateField`, and it is to the
relative group what {name}`TauCeti.Multiquadratic.card_aut_adjoin_range` is to the absolute one. -/
theorem card_aut_top_over_intermediateField [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) :
    Nat.card (adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) =
      2 ^ finrank (ZMod 2) (intermediateFieldEquivSubmodule hroot hindep F).ofDual := by
  have := isAbelianGalois hroot
  have := finiteDimensional_top_over_intermediateField hroot F
  rw [IsGalois.card_aut_eq_finrank F (adjoin K (Set.range root)),
    finrank_top_over_intermediateField hroot hindep F]

/-- *The relative Galois group over a quadratic subfield has order $`2^{n - 1}`.* Under square-class
independence, over any quadratic subfield {lean}`F` of the degree-$`2^n` multiquadratic field
$`M = K(\operatorname{root}_i : i)`, the relative Galois group $`\operatorname{Gal}(M/F)` is
elementary abelian of order $`2^{|\iota| - 1}`: a quadratic subfield is a hyperplane, so its
subspace is a line's worth short of everything. This is the group the genus-field constructions read
off over the quadratic base. -/
theorem card_aut_top_over_intermediateField_of_finrank_eq_two [Finite ι] [NeZero (2 : K)]
    (hroot : ∀ i, root i ^ 2 = algebraMap K L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, d i))
    (F : IntermediateField K (adjoin K (Set.range root))) (hF : Module.finrank K F = 2) :
    Nat.card (adjoin K (Set.range root) ≃ₐ[F] adjoin K (Set.range root)) =
      2 ^ (Nat.card ι - 1) := by
  rw [card_aut_top_over_intermediateField hroot hindep F]
  congr 1
  have := (finrank_intermediateField_eq_two_iff hroot hindep F).mp hF
  omega

end TauCeti.Multiquadratic
