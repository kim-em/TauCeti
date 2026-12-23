/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Gluing.Pushout
public import TauCeti.AlgebraicGeometry.Gluing.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# The double of a scheme along an open subscheme

Let $`f : U \longrightarrow X` be an open immersion. Gluing two copies of $`X` along $`U` gives the
pushout $`\operatorname{pushout}(f, f)`, the double of $`X` along $`U`, with its two inclusions
{name (full := CategoryTheory.Limits.pushout.inl)}`pushout.inl` $`f` $`f` and
{name (full := CategoryTheory.Limits.pushout.inr)}`pushout.inr` $`f` $`f` and the fold map
{name (full := CategoryTheory.Limits.pushout.codiagonal)}`pushout.codiagonal`
$`f : \operatorname{pushout}(f, f) \longrightarrow X`, of which both inclusions are sections. For
$`U` the complement of the origin in the affine or projective line, this is the line with a doubled
origin.

The fold map is locally of finite type, quasi-compact and universally closed, since each copy of
$`X` maps isomorphically onto $`X`; so the double is universally closed and locally of finite type
over any base over which $`X` is. But the fold map is separated only when $`U` is closed in $`X`
({forward}`AlgebraicGeometry.Scheme.isSeparated_pushout_codiagonal_iff`), and when $`U` is not all
of $`X` the two inclusions are distinct morphisms which agree on $`U`
({forward}`AlgebraicGeometry.Scheme.pushout_inl_ne_inr`). This makes the double the standard example
showing that separatedness of the target is needed for a morphism to be determined by its
restriction to a dense open subscheme: for the projective line with a doubled origin, the inclusion
of $`\mathbb{G}_m` extends to the projective line in two ways, one through each origin.

## Main results

* {forward}`AlgebraicGeometry.Scheme.pushout_inl_ne_inr`: if $`f` is not surjective, the two
  inclusions of $`X` into its double along $`U` are distinct.
* {forward}`AlgebraicGeometry.Scheme.isSeparated_pushout_codiagonal_iff`: the fold map of the double
  is separated if and only if $`f` is a closed immersion.
* The instances {name (full := AlgebraicGeometry.UniversallyClosed)}`UniversallyClosed` of
  {name (full := CategoryTheory.Limits.pushout.codiagonal)}`pushout.codiagonal` $`f`,
  {name (full := AlgebraicGeometry.LocallyOfFiniteType)}`LocallyOfFiniteType` of
  {name (full := CategoryTheory.Limits.pushout.codiagonal)}`pushout.codiagonal` $`f` and
  {name (full := AlgebraicGeometry.QuasiCompact)}`QuasiCompact` of
  {name (full := CategoryTheory.Limits.pushout.codiagonal)}`pushout.codiagonal` $`f`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Example II.4.0.1 (the affine line
  with a doubled origin) and Exercise II.2.12 (gluing).
* The Stacks Project, Section 26.14, _Gluing schemes_ (Tag 01JA).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]

/-- The fold map of the double of a scheme along an open subscheme is universally closed. -/
instance : UniversallyClosed (pushout.codiagonal f) :=
  UniversallyClosed.pushout_desc f f (𝟙 X) (𝟙 X) rfl

/-- The fold map of the double of a scheme along an open subscheme is locally of finite type. -/
instance : LocallyOfFiniteType (pushout.codiagonal f) :=
  LocallyOfFiniteType.pushout_desc f f (𝟙 X) (𝟙 X) rfl

/-- The fold map of the double of a scheme along an open subscheme is quasi-compact. -/
instance : QuasiCompact (pushout.codiagonal f) :=
  QuasiCompact.pushout_desc f f (𝟙 X) (𝟙 X) rfl

/-- *The two copies of {lean}`X` in its double along {lean}`U` are distinct* when {lean}`U` is not
all of {lean}`X`: a point of {lean}`X` outside the image of {lean}`f` has distinct images under the
two inclusions. The two inclusions agree on {lean}`U`
({name}`CategoryTheory.Limits.pushout.condition`), so morphisms into a non-separated scheme need not
be determined by their restriction to an open subscheme (dense when {lean}`X` is irreducible and
{lean}`U` is nonempty). -/
theorem pushout_inl_ne_inr (hf : ¬ Function.Surjective f) :
    pushout.inl f f ≠ pushout.inr f f := by
  intro h
  obtain ⟨x, hx⟩ := not_forall.mp hf
  obtain ⟨u, hu, -⟩ := (pushout_inl_eq_inr_iff f f x x).mp (by rw [h])
  exact hx ⟨u, hu⟩

/-- *The double of {lean}`X` along {lean}`U` is separated over {lean}`X` exactly when {lean}`U` is
closed in {lean}`X`*: the fold map is separated if and only if the open immersion {lean}`f` is also
a closed immersion. -/
theorem isSeparated_pushout_codiagonal_iff :
    IsSeparated (pushout.codiagonal f) ↔ IsClosedImmersion f := by
  rw [pushout.codiagonal, IsSeparated.pushout_desc_iff f f (𝟙 X) (𝟙 X) rfl,
    ← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
      (pullback.fst (𝟙 X) (𝟙 X)), pullback.lift_fst]

end AlgebraicGeometry.Scheme
