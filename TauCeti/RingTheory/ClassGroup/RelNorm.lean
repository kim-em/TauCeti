/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.GroupTheory.Congruence.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative norm on ideal class groups

For a finite extension $`S / R` of Dedekind domains, Mathlib's relative ideal norm
{name}`Ideal.relNorm` $`R`, a monoid-with-zero homomorphism from $`\operatorname{Ideal}(S)` to
$`\operatorname{Ideal}(R)`, is multiplicative and sends principal ideals to
principal ideals ({name}`Ideal.relNorm_singleton`), so it descends to a group homomorphism
{forward}`ClassGroup.relNorm` from $`\operatorname{ClassGroup}(S)` to
$`\operatorname{ClassGroup}(R)` on ideal class groups.

The descent is along {name}`ClassGroup.mk0`, a monoid homomorphism from
$`(\operatorname{Ideal} S)^0` to $`\operatorname{ClassGroup}(S)`, which is surjective. Since
$`(\operatorname{Ideal} S)^0` is a monoid rather than a group, {name}`MonoidHom.liftOfSurjective`
does not apply; the descent instead goes through the monoid congruence {name}`Con.ker` and
{name}`Con.quotientKerEquivOfSurjective`.

## Main definitions

* {forward}`Ideal.relNorm0`, a monoid homomorphism from $`(\operatorname{Ideal} S)^0` to
  $`(\operatorname{Ideal} R)^0`: the relative ideal norm on nonzero ideals.
* {forward}`ClassGroup.relNorm` $`R`, a monoid homomorphism from $`\operatorname{ClassGroup}(S)` to
  $`\operatorname{ClassGroup}(R)`.

## Main results

* {forward}`ClassGroup.relNorm_mk0`:
  $`\operatorname{relNorm}(R, \operatorname{mk0}(I)) = \operatorname{mk0}(\operatorname{relNorm0}(R, I))`,
  the defining computation on an integral representative.
* {forward}`ClassGroup.relNorm_extendedHom`: *extend then norm is the
  {name (full := Module.finrank)}`finrank`-th power*,
  $`\operatorname{relNorm}(R, \operatorname{extendedHom}(R, S, c)) = c^{\operatorname{finrank}(R, S)}`,
  with
  {forward}`ClassGroup.relNorm_comp_extendedHom` the same statement as an identity of monoid
  homomorphisms. The extension direction is Mathlib's {name}`ClassGroup.extendedHom`; the composite
  itself is the source's [ClassGroup.relNorm\_comp\_map][ClassGroupNorm-925], respelt against it.
* {forward}`ClassGroup.relNorm_relNorm`: the relative norm is transitive along a tower of
  extensions.

## Provenance

Ported from the AINTLIB HasseWeil project (Apache-2.0), revision 513e83879e2f, file
HasseWeil/Pic0/ClassGroupNorm.lean, declarations {forward (full := Ideal.relNorm0)}`relNorm0`,
[mk0CompRelNorm0][ClassGroupNorm-46], [mk0CompRelNorm0\_apply][ClassGroupNorm-50],
[mk0CompRelNorm0\_eq\_of\_mk0\_eq][ClassGroupNorm-61],
{forward}`ClassGroup.relNorm`, {forward}`ClassGroup.relNorm_mk0`,
[ClassGroup.relNorm\_mk0'][ClassGroupNorm-116],
[ClassGroup.relNorm\_comp\_map][ClassGroupNorm-925] and
[ClassGroup.relNorm\_comp\_map\_eq][ClassGroupNorm-936].

Deviations from the source. It descends by {name}`Function.surjInv` on
{name}`ClassGroup.mk0_surjective`, with {name}`Function.surjInv_eq` rewrites discharging
{name (full := OneHom.map_one')}`map_one'` and {name (full := MonoidHom.map_mul')}`map_mul'`; the
congruence route used here needs no choice plumbing in the proofs. It assumes {name}`IsDomain` and
{name}`IsIntegrallyClosed` alongside {name}`IsDedekindDomain` for both rings, which are implied. Its
intermediate [mk0CompRelNorm0][ClassGroupNorm-46] and its
[mk0CompRelNorm0\_apply][ClassGroupNorm-50] lemma are inlined, the well-definedness fact
being stated directly about $`\operatorname{mk0} \circ \operatorname{relNorm0}`. Finally its
[relNorm\_mk0'][ClassGroupNorm-116], a restatement of
{forward (full := ClassGroup.relNorm_mk0)}`relNorm_mk0` with the
membership proof spelled out inline, is not ported.

*The source's extension direction is not ported at all.* Its [map0][ClassGroupNorm-809],
[mk0CompMap0][ClassGroupNorm-823], {name}`ClassGroup.map`, {name}`ClassGroup.map_mk0`,
[ClassGroup.map\_one][ClassGroupNorm-887] and [ClassGroup.map\_mul][ClassGroupNorm-892] are
Mathlib's {name}`ClassGroup.extendedIdeal`, {name}`ClassGroup.extendedHom` and
{name}`ClassGroup.extendedHom_mk0` ({module}`Mathlib.RingTheory.ClassGroup.ExtendedHom`). Its
[Ideal.relNorm\_map\_algebraMap][ClassGroupNorm-904] is likewise not ported: it converts
{name}`Ideal.relNorm_algebraMap`'s exponent ({name}`Module.finrank`) from
$`\operatorname{finrank}(\operatorname{FractionRing}(R), \operatorname{FractionRing}(S))`
to $`\operatorname{finrank}(R, S)`, and Mathlib's {name}`Ideal.relNorm_algebraMap` already concludes
in the latter form.

*The composite is ported, not original.*
{forward (full := ClassGroup.relNorm_extendedHom)}`relNorm_extendedHom` and
{forward (full := ClassGroup.relNorm_comp_extendedHom)}`relNorm_comp_extendedHom` are the source's
[ClassGroup.relNorm\_comp\_map][ClassGroupNorm-925] and
[ClassGroup.relNorm\_comp\_map\_eq][ClassGroupNorm-936], respelt so that the extension
direction is Mathlib's {name}`ClassGroup.extendedHom` rather than the source's own
{name}`ClassGroup.map`. What is new here is only that respelling and the shape of the proof: the
source reaches the ideal level inline, by {name}`congrArg` applied to {name}`ClassGroup.mk0`,
{name}`Subtype.ext` and a {tactic}`change`, landing on its own
[Ideal.relNorm\_map\_algebraMap][ClassGroupNorm-904]; this
file names that step as {forward}`Ideal.relNorm0_extendedIdeal` and lands on Mathlib's
{name}`Ideal.relNorm_algebraMap` directly, no exponent conversion being needed. The composite is
nonetheless new _relative to Mathlib_, since it needs {forward}`ClassGroup.relNorm`, which Mathlib
does not carry.

[ClassGroupNorm-46]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L46
[ClassGroupNorm-50]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L50
[ClassGroupNorm-61]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L61
[ClassGroupNorm-116]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L116
[ClassGroupNorm-809]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L809
[ClassGroupNorm-823]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L823
[ClassGroupNorm-887]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L887
[ClassGroupNorm-892]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L892
[ClassGroupNorm-904]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L904
[ClassGroupNorm-925]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L925
[ClassGroupNorm-936]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L936
-/

public section

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

variable (R) in
/-- The relative ideal norm restricted to nonzero ideals, using that it reflects
{lean}`(⊥ : Ideal S)` ({name}`Ideal.relNorm_eq_bot_iff`). -/
noncomputable def Ideal.relNorm0 : (Ideal S)⁰ →* (Ideal R)⁰ :=
  ((Ideal.relNorm R).toMonoidHom.domRestrict (Ideal S)⁰).codRestrict (Ideal R)⁰ fun I =>
    mem_nonZeroDivisors_iff_ne_zero.mpr <|
      Ideal.relNorm_eq_bot_iff.not.mpr <| mem_nonZeroDivisors_iff_ne_zero.mp I.property

@[simp]
theorem Ideal.coe_relNorm0 (I : (Ideal S)⁰) :
    (Ideal.relNorm0 R I : Ideal R) = Ideal.relNorm R (I : Ideal S) :=
  (rfl)

/-- *Norm of an extended ideal is the {name (full := Module.finrank)}`finrank`-th power*, on nonzero
ideals: the {lean}`(Ideal R)⁰`-level form of Mathlib's {name}`Ideal.relNorm_algebraMap`, against
Mathlib's {name}`ClassGroup.extendedIdeal`. -/
@[simp]
theorem Ideal.relNorm0_extendedIdeal (I : (Ideal R)⁰) :
    Ideal.relNorm0 R (ClassGroup.extendedIdeal R S I) = I ^ Module.finrank R S :=
  Subtype.ext <| by simpa using Ideal.relNorm_algebraMap S (I : Ideal R)

namespace ClassGroup

/-- *Well-definedness of the class-group relative norm*: integral ideals with the same class have
relative norms with the same class.

By {name}`ClassGroup.mk0_eq_mk0_iff` the hypothesis says
$`\operatorname{span}\{x\} \cdot I = \operatorname{span}\{y\} \cdot J` for nonzero $`x, y \in S`;
applying {name}`Ideal.relNorm` and using {name}`Ideal.relNorm_singleton` turns this into the same
relation between the norms, with the elements $`\operatorname{intNorm}(R, S, x)` and
$`\operatorname{intNorm}(R, S, y)`
({name}`Algebra.intNorm`),
which are nonzero because {name}`Ideal.relNorm` reflects {lean}`(⊥ : Ideal S)`. -/
private theorem mk0_relNorm0_eq_of_mk0_eq {I J : (Ideal S)⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (Ideal.relNorm0 R I) = ClassGroup.mk0 (Ideal.relNorm0 R J) := by
  have hn {x : S} (hx : x ≠ 0) : Algebra.intNorm R S x ≠ 0 := by
    simpa only [Ideal.relNorm_singleton, Ideal.span_singleton_eq_bot] using
      Ideal.relNorm_eq_bot_iff (R := R).not.mpr (Ideal.span_singleton_eq_bot.not.mpr hx)
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨_, _, hn hx, hn hy, ?_⟩
  rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, ← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton,
    ← map_mul, ← map_mul, hxy]

variable (R) in
/-- The *relative norm on class groups*, induced by {name}`Ideal.relNorm`.

Every class has an integral representative, since {name}`ClassGroup.mk0` is surjective, and the
class of the norm does not depend on the representative; {forward}`ClassGroup.relNorm_mk0` is the
resulting computation. -/
noncomputable def relNorm : ClassGroup S →* ClassGroup R :=
  ((Con.ker (ClassGroup.mk0 (R := S))).lift ((ClassGroup.mk0 (R := R)).comp (Ideal.relNorm0 R))
      fun _ _ h => Con.ker_apply.mpr <| mk0_relNorm0_eq_of_mk0_eq <| Con.ker_apply.mp h).comp
    (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm.toMonoidHom

/-- The relative norm of the class represented by a nonzero ideal {lean}`I` is the class represented
by {lean}`I`'s relative norm. This is the computation rule for {name}`ClassGroup.relNorm`. -/
@[simp]
theorem relNorm_mk0 (I : (Ideal S)⁰) :
    relNorm R (ClassGroup.mk0 I) = ClassGroup.mk0 (Ideal.relNorm0 R I) := by
  -- `Con.quotientKerEquivOfSurjective` acts on classes by `Con.kerLift`, so this is `kerLift_mk`
  have h : (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm
      (ClassGroup.mk0 (R := S) I) = (I : (Con.ker (ClassGroup.mk0 (R := S))).Quotient) :=
    (MulEquiv.symm_apply_eq _).mpr (Con.kerLift_mk (f := ClassGroup.mk0) I).symm
  rw [relNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, Con.lift_coe,
    MonoidHom.comp_apply]

/-- *Extending a class and taking its relative norm raises it to the
{name (full := Module.finrank)}`finrank`-th power.*

The extension direction is Mathlib's {name}`ClassGroup.extendedHom`; the arithmetic is Mathlib's
{name}`Ideal.relNorm_algebraMap`, which needs no separability, Galois or perfect-field hypothesis,
so neither does this. The composite is the source's
[ClassGroup.relNorm\_comp\_map][ClassGroupNorm-925]; see the module's Provenance.

[ClassGroupNorm-925]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Pic0/ClassGroupNorm.lean#L925 -/
@[simp]
theorem relNorm_extendedHom (c : ClassGroup R) :
    relNorm R (ClassGroup.extendedHom R S c) = c ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, relNorm_mk0, Ideal.relNorm0_extendedIdeal, map_pow]

/-- {name}`ClassGroup.relNorm_extendedHom` as an identity of monoid homomorphisms: the composite
{lean}`relNorm R ∘ extendedHom R S` is the {name (full := Module.finrank)}`finrank`-th power map on
{lean}`ClassGroup R`. -/
theorem relNorm_comp_extendedHom :
    (relNorm R).comp (ClassGroup.extendedHom R S) = powMonoidHom (Module.finrank R S) := by
  ext c
  rw [MonoidHom.comp_apply, powMonoidHom_apply, relNorm_extendedHom]

/-- *Transitivity of the relative norm on class groups*: for a tower $`R \to T \to S` of finite
torsion-free extensions of Dedekind domains, norming from {lean}`S` to {lean}`T` and then from
{lean}`T` to {lean}`R` is norming from {lean}`S` to {lean}`R`. This is Mathlib's
{name}`Ideal.relNorm_relNorm` on ideal classes. -/
@[simp]
theorem relNorm_relNorm (T : Type*) [CommRing T] [IsDedekindDomain T] [Algebra R T] [Algebra T S]
    [IsScalarTower R T S] [Module.Finite R T] [Module.Finite T S] [Module.IsTorsionFree R T]
    [Module.IsTorsionFree T S] (c : ClassGroup S) :
    relNorm R (relNorm T c) = relNorm R c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  simp only [relNorm_mk0]
  congr 1
  ext1
  simp only [Ideal.coe_relNorm0, Ideal.relNorm_relNorm]

end ClassGroup
