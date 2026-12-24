/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Discriminant.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.FieldTheory.GaloisGroups.Orbits
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.GroupTheory.Perm.PermCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# The discriminant field $`F(\sqrt{\operatorname{disc}(f)})`

Let $`f` be a polynomial over a field $`F` and let $`E` be an extension of $`F`. The *discriminant
field* of $`f` in $`E` is the subfield of $`E` generated over $`F` by the square roots of
$`\operatorname{discr}(f)` that lie in $`E`. It is {forward}`TauCeti.discrField` applied to $`f` and
$`E`, defined as the adjunction to $`F` of the root set of $`X^2 - C(\operatorname{discr}(f))` in
$`E`.

Whenever $`E` contains an element $`\delta` with $`\delta^2 = \operatorname{discr}(f)`, the
definition collapses to the simple extension $`F(\delta)`, because the only other square root of the
discriminant is $`-\delta`, and it is then a splitting field of $`X^2 - C(\operatorname{discr}(f))`
over $`F`. A degree-sized root numbering provides such a square root through
{name}`TauCeti.leadingCoeff_pow_mul_discrSqrt_sq`, with no monicity assumption. (When $`E` contains
no square root at all the root set is empty and the discriminant field is just $`F`.) In particular
the discriminant field does not depend on the numbering of the roots that
{name (full := TauCeti.discrSqrt)}`discrSqrt` is computed from, even though
{name (full := TauCeti.discrSqrt)}`discrSqrt` itself changes sign with it. From that description one
reads off the two possibilities: $`F(\delta)` is $`F` when $`\operatorname{discr}(f)` is a square in
$`F`, and a quadratic extension of $`F` otherwise. Away from characteristic $`2` it is moreover a
Galois extension of $`F`: when the discriminant is nonzero, $`X^2 - C(\operatorname{discr}(f))` is
separable, and when it is zero the discriminant field is $`F`.

The discriminant field is determined by the discriminant alone. The comparison theorem
{forward}`TauCeti.fixedField_evenAutSubgroup` characterizes it additionally through the action on
the roots of $`f`: in a Galois splitting extension and away from characteristic $`2`, the
discriminant field is exactly the field fixed by the automorphisms that permute the roots of $`f`
evenly. That subgroup is {forward}`TauCeti.evenAutSubgroup` of $`f` and $`E`. The transformation law
{name}`AlgEquiv.map_discrSqrt` makes both inclusions short: an even automorphism fixes $`\delta`,
and an odd one negates it, which is a genuine move because $`\delta \ne 0` and $`2 \ne 0`.

For separable $`f` of positive degree and away from characteristic $`2`, the comparison reads
factorizations over the discriminant field on the Galois image: in a splitting extension, $`f` stays
irreducible over its discriminant field exactly when the even permutations in the Galois image act
transitively on the roots ({forward}`TauCeti.irreducible_map_discrField_iff`). Since all
discriminant fields are splitting fields of $`X^2 - C(\operatorname{discr}(f))`, whether $`f` stays
irreducible over one does not depend on the extension $`E` in which it is taken
({forward}`TauCeti.irreducible_map_discrField_congr`). This is the datum that separates the cyclic
quartic group from the dihedral one, whose even parts are respectively intransitive and transitive.
The discriminant test of the previous file is recovered here as the statement that the discriminant
field is trivial exactly when the Galois image is contained in the alternating group.

## Main definitions

* {forward}`TauCeti.discrField`: the subfield of $`E` generated over $`F` by the square roots of
  $`\operatorname{discr}(f)`.
* {forward}`TauCeti.evenAutSubgroup`: the automorphisms of a splitting extension $`E` over $`F` that
  induce an even permutation of the roots of $`f`.

## Main results

* {forward}`TauCeti.discrField_eq_adjoin_simple`: a square root $`\delta` of the discriminant
  generates the discriminant field.
* {forward}`TauCeti.isSplittingField_discrField`: if $`E` contains a square root of the
  discriminant, the discriminant field is a splitting field of $`X^2 - C(\operatorname{discr}(f))`.
* {forward}`TauCeti.discrField_map`: it is natural in the extension.
* {forward}`TauCeti.discrField_baseChange`: after extending the base field, it is the compositum of
  the new base field with the original discriminant field.
* {forward}`TauCeti.discrField_eq_bot_iff`, {forward}`TauCeti.finrank_discrField_eq_two`: the
  discriminant field is $`F` exactly when the discriminant is a square, and has degree $`2`
  otherwise.
* {forward}`TauCeti.isGalois_discrField`: away from characteristic $`2`, it is a Galois extension of
  $`F`.
* {forward}`TauCeti.irreducible_map_discrField_congr`: irreducibility over the discriminant field
  does not depend on the extension in which the discriminant field is taken.
* {forward}`TauCeti.fixedField_evenAutSubgroup`: *the comparison theorem*, that the discriminant
  field is the fixed field of the even part of the Galois group, and
  {forward}`TauCeti.fixingSubgroup_discrField`: conversely, the even part of the Galois group is the
  subgroup fixing the discriminant field.
* {forward}`TauCeti.irreducible_map_discrField_iff`: $`f` stays irreducible over the discriminant
  field exactly when the even part of its Galois image is transitive on the roots.
* {forward}`TauCeti.discrField_eq_bot_iff_range_le_alternatingGroup`,
  {forward}`TauCeti.finrank_discrField_eq_two_iff`: the discriminant test, read on the discriminant
  field.

## References

* {cite "cohen1993"}[H. Cohen, _A Course in Computational Algebraic Number Theory_], §6.3.
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

universe u v w

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]

/-! ## The discriminant field -/

variable {f : F[X]}

/-- *The discriminant field of {lean}`f` in {lean}`E`*: the subfield of {lean}`E` generated over
{lean}`F` by the square roots of {lean}`Polynomial.discr f` that lie in {lean}`E`. If {lean}`E`
contains such a square root this is a splitting field of {lean}`X ^ 2 - C f.discr` over {lean}`F`
({forward}`TauCeti.isSplittingField_discrField`); if it contains none, the root set is empty and the
discriminant field is {lean}`F` itself.

{forward}`TauCeti.discrField_eq_adjoin_simple` describes it as $`F(\delta)` for any square root
$`\delta` of the discriminant in {lean}`E`. Stating it as an adjunction of the whole root set
instead of a simple extension keeps it independent of the choice of square root, hence of the
numbering of the roots of {lean}`f` that {name}`TauCeti.discrSqrt` is computed from. -/
noncomputable def discrField (f : F[X]) (E : Type v) [Field E] [Algebra F E] :
    IntermediateField F E :=
  IntermediateField.adjoin F ((X ^ 2 - C f.discr).rootSet E)

/-- The discriminant field is generated by the roots of the discriminant quadratic. -/
theorem discrField_def :
    discrField f E = IntermediateField.adjoin F ((X ^ 2 - C f.discr).rootSet E) :=
  (rfl)

/-- Any square root of the discriminant in {lean}`E` generates the discriminant field. -/
theorem discrField_eq_adjoin_simple {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr) :
    discrField f E = F⟮δ⟯ :=
  IntermediateField.adjoin_rootSet_X_pow_two_sub_C hδ

/-- If {lean}`E` contains a square root of the discriminant, then the discriminant field is a
splitting field of {lean}`X ^ 2 - C f.discr` over {lean}`F`;
{name}`Polynomial.IsSplittingField.algEquiv` therefore identifies it with the abstract splitting
field of that polynomial. -/
theorem isSplittingField_discrField {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr) :
    IsSplittingField F (discrField f E) (X ^ 2 - C f.discr) :=
  IntermediateField.adjoin_rootSet_isSplittingField (Polynomial.splits_map_X_pow_two_sub_C hδ)

/-- *Naturality in the extension.* An {lean}`F`-isomorphism of extensions carries the discriminant
field of {lean}`f` in one to the discriminant field of {lean}`f` in the other. Taking $`E' = E` it
says that every {lean}`F`-automorphism of {lean}`E` maps the discriminant field onto itself. -/
@[simp]
theorem discrField_map {E' : Type w} [Field E'] [Algebra F E'] (ψ : E ≃ₐ[F] E') :
    (discrField f E).map ψ.toAlgHom = discrField f E' := by
  rw [discrField, discrField, IntermediateField.adjoin_map]
  congr 1
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Polynomial.rootSet_mapsTo ψ.toAlgHom hx
  · exact ⟨ψ.symm y, Polynomial.rootSet_mapsTo ψ.symm.toAlgHom hy, ψ.apply_symm_apply y⟩

/-- *Base change of the discriminant field.* In a tower $`E / K / F`, the discriminant field of
{lean}`f` after extending scalars from {lean}`F` to {lean}`K` is the compositum in {lean}`E` of
{lean}`K` with the original discriminant field. Since a field extension preserves polynomial degree,
no hypothesis on {lean}`f` is needed. When {lean}`E` contains a square root of {lean}`f.discr` and
the image of {lean}`f.discr` remains a nonsquare in {lean}`K`, the base-changed field is still
quadratic over {lean}`K` by {forward}`TauCeti.finrank_discrField_baseChange_eq_two`. -/
theorem discrField_baseChange {K : Type w} [Field K] [Algebra F K] [Algebra K E]
    [IsScalarTower F K E] :
    discrField (f.map (algebraMap F K)) E =
      IntermediateField.adjoin K (discrField f E : Set E) := by
  have hdeg : (f.map (algebraMap F K)).natDegree = f.natDegree :=
    Polynomial.natDegree_map (algebraMap F K)
  have hroots :
      (X ^ 2 - C ((algebraMap F K) f.discr) : K[X]).rootSet E =
        (X ^ 2 - C f.discr : F[X]).rootSet E := by
    have hpoly : (X ^ 2 - C ((algebraMap F K) f.discr) : K[X]) =
        (X ^ 2 - C f.discr : F[X]).map (algebraMap F K) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rw [hpoly, Polynomial.rootSet_map E K]
  rw [discrField, discrField, Polynomial.discr_map_of_natDegree_eq _ hdeg, hroots,
    IntermediateField.adjoin_adjoin_right]

/-- *The trivial case.* Once {lean}`E` contains a square root of the discriminant, the discriminant
field is the base field exactly when the discriminant is a square in the base field. -/
theorem discrField_eq_bot_iff {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr) :
    discrField f E = ⊥ ↔ IsSquare f.discr := by
  rw [discrField_eq_adjoin_simple hδ, IntermediateField.adjoin_simple_eq_bot_iff,
    IntermediateField.mem_bot]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, (algebraMap F E).injective (by rw [map_mul, ← sq, hδ])⟩
  · rintro ⟨c, hc⟩
    have hc' : algebraMap F E f.discr = algebraMap F E c * algebraMap F E c := by
      rw [← map_mul, ← hc]
    have hfac : (δ - algebraMap F E c) * (δ + algebraMap F E c) = 0 := by
      linear_combination hδ + hc'
    rcases mul_eq_zero.mp hfac with h | h
    · exact ⟨c, (sub_eq_zero.mp h).symm⟩
    · exact ⟨-c, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩

/-- The discriminant field is trivial exactly when it has degree one over the base field. -/
theorem finrank_discrField_eq_one_iff {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr) :
    Module.finrank F (discrField f E) = 1 ↔ IsSquare f.discr :=
  IntermediateField.finrank_eq_one_iff.trans (discrField_eq_bot_iff hδ)

/-- *The quadratic case.* When the discriminant is not a square in the base field, the
discriminant field is a quadratic extension of it. -/
theorem finrank_discrField_eq_two {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr)
    (hsq : ¬ IsSquare f.discr) : Module.finrank F (discrField f E) = 2 := by
  have haeval : (aeval δ) ((X : F[X]) ^ 2 - C f.discr) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, hδ, sub_self]
  have hint : IsIntegral F δ := ⟨_, monic_X_pow_sub_C f.discr two_ne_zero, haeval⟩
  have hrank : Module.finrank F (discrField f E) = (minpoly F δ).natDegree := by
    rw [discrField_eq_adjoin_simple hδ, IntermediateField.adjoin.finrank hint]
  have hle : (minpoly F δ).natDegree ≤ 2 := by
    have hdvd := Polynomial.natDegree_le_of_dvd (minpoly.dvd F δ haeval)
      (monic_X_pow_sub_C f.discr two_ne_zero).ne_zero
    rwa [natDegree_X_pow_sub_C] at hdvd
  have hpos : 0 < (minpoly F δ).natDegree := minpoly.natDegree_pos hint
  have hne : (minpoly F δ).natDegree ≠ 1 := fun h1 ↦
    hsq ((finrank_discrField_eq_one_iff hδ).mp (hrank.trans h1))
  rw [hrank]
  omega

/-- If {lean}`E` contains a square root of the discriminant and the discriminant remains a nonsquare
after extending scalars from {lean}`F` to {lean}`K`, then the compositum of {lean}`K` with the
original discriminant field is quadratic over {lean}`K`. This is the quadratic, nonsplit case of
{name}`TauCeti.discrField_baseChange`. -/
theorem finrank_discrField_baseChange_eq_two {K : Type w} [Field K] [Algebra F K] [Algebra K E]
    [IsScalarTower F K E] {δ : E} (hδ : δ ^ 2 = algebraMap F E f.discr)
    (hsq : ¬ IsSquare ((algebraMap F K) f.discr)) :
    Module.finrank K (IntermediateField.adjoin K (discrField f E : Set E)) = 2 := by
  have hdeg : (f.map (algebraMap F K)).natDegree = f.natDegree :=
    Polynomial.natDegree_map (algebraMap F K)
  rw [← discrField_baseChange]
  apply finrank_discrField_eq_two (f := f.map (algebraMap F K)) (E := E) (δ := δ)
  · rw [Polynomial.discr_map_of_natDegree_eq _ hdeg,
      ← IsScalarTower.algebraMap_apply F K E]
    exact hδ
  · rwa [Polynomial.discr_map_of_natDegree_eq _ hdeg]

/-- Away from characteristic $`2`, the discriminant field of a polynomial is a Galois extension of
the base field. When {lean}`E` contains a square root of a nonzero discriminant, the discriminant
field is the splitting field of {lean}`X ^ 2 - C f.discr`, which is separable because the
discriminant is nonzero and $`2` is invertible. For zero discriminant it is the base field itself,
and so it is when the ambient extension contains no square root of the discriminant, since the root
set is then empty. For a monic polynomial, {name}`Polynomial.Monic.discr_ne_zero_iff` reads the
nonvanishing of the discriminant as separability of {lean}`f`. -/
theorem isGalois_discrField (hchar : ringChar F ≠ 2) : IsGalois F (discrField f E) := by
  by_cases hδ : ∃ δ : E, δ ^ 2 = algebraMap F E f.discr
  · obtain ⟨δ, hδ⟩ := hδ
    by_cases hdisc : f.discr = 0
    · rw [(discrField_eq_bot_iff hδ).mpr (by simp [hdisc])]
      infer_instance
    have hsep2 : ((X : F[X]) ^ 2 - C f.discr).Separable :=
      separable_X_pow_sub_C _ (by simpa using Ring.two_ne_zero hchar) hdisc
    have := isSplittingField_discrField hδ
    exact IsGalois.of_separable_splitting_field hsep2
  · have hempty : ((X : F[X]) ^ 2 - C f.discr).rootSet E = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ hδ ⟨x, ?_⟩
      have h := (mem_rootSet.mp hx).2
      simpa [sub_eq_zero] using h
    rw [discrField_def, hempty, IntermediateField.adjoin_empty]
    infer_instance

/-- *Irreducibility over the discriminant field does not depend on the ambient extension.* If
{lean}`E` and {lean}`E'` both contain a square root of the discriminant of {lean}`f`, then a
polynomial {lean}`g` is irreducible over the discriminant field of {lean}`f` in {lean}`E` exactly
when it is irreducible over the discriminant field of {lean}`f` in {lean}`E'`: both are splitting
fields of {lean}`X ^ 2 - C f.discr`, hence isomorphic over {lean}`F`. -/
theorem irreducible_map_discrField_congr {E' : Type w} [Field E'] [Algebra F E'] {δ : E}
    {δ' : E'} (hδ : δ ^ 2 = algebraMap F E f.discr) (hδ' : δ' ^ 2 = algebraMap F E' f.discr)
    (g : F[X]) :
    Irreducible (g.map (algebraMap F (discrField f E))) ↔
      Irreducible (g.map (algebraMap F (discrField f E'))) := by
  have := isSplittingField_discrField hδ
  have := isSplittingField_discrField hδ'
  exact irreducible_map_iff_of_algEquiv
    ((IsSplittingField.algEquiv _ (X ^ 2 - C f.discr)).trans
      (IsSplittingField.algEquiv _ (X ^ 2 - C f.discr)).symm) g

/-! ## The comparison with the even part of the Galois group -/

section Galois

variable [Fact ((f.map (algebraMap F E)).Splits)]

open scoped Classical in
/-- *The even part of the Galois group.* For a splitting extension {lean}`E` of {lean}`f` over
{lean}`F`, this is the subgroup of automorphisms of {lean}`E` over {lean}`F` that permute the roots
of {lean}`f` evenly. It is the kernel of the sign of the root action, hence a normal subgroup of
index at most two. -/
noncomputable def evenAutSubgroup (f : F[X]) (E : Type v) [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)] : Subgroup (E ≃ₐ[F] E) :=
  ((alternatingGroup (f.rootSet E)).comap (Gal.galActionHom f E)).comap (Gal.restrict f E)

open scoped Classical in
@[simp]
theorem mem_evenAutSubgroup {ϕ : E ≃ₐ[F] E} :
    ϕ ∈ evenAutSubgroup f E ↔
      Gal.sign f (Gal.restrict f E ϕ) = 1 := by
  simp only [evenAutSubgroup, Subgroup.mem_comap, Equiv.Perm.mem_alternatingGroup,
    Gal.sign_galActionHom]

open scoped Classical in
/-- The even part of the Galois group is the subgroup fixing the root-difference product. Both
inclusions are the transformation law {name}`AlgEquiv.map_discrSqrt`: an even automorphism fixes the
product, and an odd one negates it, which moves it because it is nonzero and $`2 \ne 0`. -/
theorem evenAutSubgroup_eq_fixingSubgroup (hchar : ringChar F ≠ 2)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    evenAutSubgroup f E = IntermediateField.fixingSubgroup F⟮discrSqrt e⟯ := by
  have h2 : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr (Ring.two_ne_zero hchar)
  refine le_antisymm ?_ fun ϕ hϕ ↦ ?_
  · rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.adjoin_simple_le_iff,
      IntermediateField.mem_fixedField_iff]
    intro ϕ hϕ
    rw [mem_evenAutSubgroup] at hϕ
    rw [AlgEquiv.map_discrSqrt, hϕ, one_smul]
  · have hfix : Gal.sign f (Gal.restrict f E ϕ) •
        discrSqrt (f := f) e = discrSqrt (f := f) e := by
      rw [← AlgEquiv.map_discrSqrt]
      exact (IntermediateField.mem_fixingSubgroup_iff _ ϕ).mp hϕ _
        (IntermediateField.mem_adjoin_simple_self F _)
    rw [mem_evenAutSubgroup]
    rcases Int.units_eq_one_or (Gal.sign f (Gal.restrict f E ϕ))
      with h1 | h1
    · exact h1
    -- An odd automorphism would negate the nonzero product and fix it, forcing `2 = 0`.
    · refine absurd ?_ (discrSqrt_ne_zero e)
      rw [h1] at hfix
      have hdouble : (2 : E) * discrSqrt (f := f) e = 0 := by
        simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hfix
        linear_combination -hfix
      exact (mul_eq_zero.mp hdouble).resolve_left h2

/-- *The comparison theorem, from the other side.* Away from characteristic $`2`, the
automorphisms of a splitting extension that fix the discriminant field of a separable
polynomial are exactly those acting on its roots by an even permutation. Unlike
{forward}`TauCeti.fixedField_evenAutSubgroup`, this needs no normality of the extension. -/
theorem fixingSubgroup_discrField (hsep : f.Separable) (hchar : ringChar F ≠ 2) :
    (discrField f E).fixingSubgroup = evenAutSubgroup f E := by
  obtain ⟨e⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
    ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep Fact.out)).symm⟩
  have hlc : f.leadingCoeff ^ (f.natDegree - 1) ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr hsep.ne_zero)
  -- Scaling the generator by a nonzero base-field element does not change the adjoined field.
  rw [discrField_eq_adjoin_simple (leadingCoeff_pow_mul_discrSqrt_sq e),
    mul_comm (algebraMap F E f.leadingCoeff ^ (f.natDegree - 1)) (discrSqrt e),
    ← map_pow, IntermediateField.adjoin_simple_mul_algebraMap _ _ hlc,
    evenAutSubgroup_eq_fixingSubgroup hchar e]

open scoped Classical in
/-- *The comparison theorem.* In a Galois splitting extension, and away from characteristic $`2`,
the discriminant field of a separable polynomial is the field fixed by the automorphisms
acting on the roots by an even permutation. -/
theorem fixedField_evenAutSubgroup [IsGalois F E] (hsep : f.Separable)
    (hchar : ringChar F ≠ 2) :
    IntermediateField.fixedField (evenAutSubgroup f E) = discrField f E := by
  rw [← fixingSubgroup_discrField hsep hchar, InfiniteGalois.fixedField_fixingSubgroup]

open scoped Classical in
/-- In a normal splitting extension, the even part of the automorphism group acts transitively on
the roots exactly when the even permutations in the Galois image do. The root action maps the former
onto the latter, because every element of {lean}`f.Gal` lifts to an automorphism of {lean}`E`. -/
theorem isPretransitive_evenAutSubgroup_iff [Normal F E] :
    MulAction.IsPretransitive (evenAutSubgroup f E) (f.rootSet E) ↔
      MulAction.IsPretransitive
        ((Gal.galActionHom f E).range ⊓ alternatingGroup (f.rootSet E) :
          Subgroup (Equiv.Perm (f.rootSet E))) (f.rootSet E) := by
  let φ : evenAutSubgroup f E →
      ((Gal.galActionHom f E).range ⊓ alternatingGroup (f.rootSet E) :
        Subgroup (Equiv.Perm (f.rootSet E))) :=
    fun σ ↦ ⟨Gal.galActionHom f E (Gal.restrict f E σ), ⟨_, rfl⟩, σ.property⟩
  refine MulAction.isPretransitive_congr (φ := φ)
    (f := ⟨id, fun σ x ↦ Subtype.ext ?_⟩) ?_ Function.bijective_id
  · simp [φ, Subgroup.smul_def, Equiv.Perm.smul_def, Gal.galActionHom_restrict, AlgEquiv.smul_def]
  · rintro ⟨π, ⟨g, rfl⟩, hπ⟩
    obtain ⟨σ, rfl⟩ := Gal.restrict_surjective f E g
    exact ⟨⟨σ, hπ⟩, rfl⟩

open scoped Classical in
/-- *Irreducibility over the discriminant field.* In a splitting extension, and away from
characteristic $`2`, a separable polynomial of positive degree stays irreducible over its
discriminant field exactly when the even permutations in its Galois image act transitively on its
roots.

By {name}`TauCeti.irreducible_map_discrField_congr`, the left-hand side is the same for the
discriminant field taken in any extension containing a square root of the discriminant. -/
theorem irreducible_map_discrField_iff (hsep : f.Separable)
    (hchar : ringChar F ≠ 2) (hdeg : 0 < f.natDegree) :
    Irreducible (f.map (algebraMap F (discrField f E))) ↔
      MulAction.IsPretransitive
        ((Gal.galActionHom f E).range ⊓ alternatingGroup (f.rootSet E) :
          Subgroup (Equiv.Perm (f.rootSet E))) (f.rootSet E) := by
  -- Read both sides in the splitting field `f.SplittingField`, which is normal over `F`.
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨IsSplittingField.splits _ f⟩
  obtain ⟨e⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
    ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep Fact.out)).symm⟩
  obtain ⟨e'⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet f.SplittingField) :=
    ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep Fact.out)).symm⟩
  rw [irreducible_map_discrField_congr (leadingCoeff_pow_mul_discrSqrt_sq e)
      (leadingCoeff_pow_mul_discrSqrt_sq e') f,
    irreducible_map_iff_isPretransitive_fixingSubgroup f.SplittingField _ hsep hdeg,
    fixingSubgroup_discrField hsep hchar, isPretransitive_evenAutSubgroup_iff]
  -- The root action in `E` is the transport of the root action in the splitting field.
  rw [← Gal.map_range_galActionHom f E f.SplittingField, MulEquiv.toMonoidHom_eq_coe,
    Equiv.isPretransitive_inf_alternatingGroup_map_permCongrHom_iff]

open scoped Classical in
/-- *The discriminant test, read on the discriminant field.* The discriminant field is trivial
exactly when the Galois image consists of even permutations of the roots. -/
theorem discrField_eq_bot_iff_range_le_alternatingGroup
    (hsep : f.Separable) (hchar : ringChar F ≠ 2) :
    discrField f E = ⊥ ↔ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  obtain ⟨e⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
    ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep Fact.out)).symm⟩
  rw [discrField_eq_bot_iff (leadingCoeff_pow_mul_discrSqrt_sq e),
    hsep.isSquare_discr_iff_sign_eq_one hchar, Gal.sign_eq_one_iff_range_le_alternatingGroup f E]

open scoped Classical in
/-- The discriminant field is a quadratic extension exactly when the Galois image contains an odd
permutation of the roots. This is the separation the quartic decision table reads. -/
theorem finrank_discrField_eq_two_iff (hsep : f.Separable)
    (hchar : ringChar F ≠ 2) :
    Module.finrank F (discrField f E) = 2 ↔
      ¬ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  obtain ⟨e⟩ : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
    ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hsep Fact.out)).symm⟩
  have hδ := leadingCoeff_pow_mul_discrSqrt_sq e
  rw [← Gal.sign_eq_one_iff_range_le_alternatingGroup f E,
    ← hsep.isSquare_discr_iff_sign_eq_one hchar]
  refine ⟨fun h hsq ↦ ?_, finrank_discrField_eq_two hδ⟩
  rw [← finrank_discrField_eq_one_iff hδ] at hsq
  omega

end Galois

end TauCeti
