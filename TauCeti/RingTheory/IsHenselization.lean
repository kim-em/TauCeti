/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.Henselian.IndEtale
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Henselian.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognising a henselization at a field-valued point

Let $`R` be a commutative ring and $`L` a field equipped with an $`R`-algebra structure, determining
the prime $`\mathfrak{p} = \ker (R \to L)` of $`R`. An $`R`-algebra $`A` (in the universe of $`R`)
together with an $`R`-algebra map $`\psi` from $`A` to $`L` is a _henselization_ of $`R` at
$`R \to L` ({forward}`TauCeti.IsHenselization` for $`\psi`) if:

1. $`A` is a Henselian local ring
   ({forward (full := TauCeti.IsHenselization.henselianLocalRing)}`henselianLocalRing`),
2. $`A` is ind-étale over $`R` ({forward (full := TauCeti.IsHenselization.indEtale)}`indEtale`), and
3. $`\psi` is surjective ({forward (full := TauCeti.IsHenselization.surjective)}`surjective`), so
   its kernel is the maximal ideal of $`A` and $`\psi` identifies the residue field of $`A` with
   $`L` ({forward (full := TauCeti.IsHenselization.residueFieldEquiv)}`residueFieldEquiv`).

No local-ring hypothesis is placed on $`R`: when $`R` is local with residue field $`\kappa`, taking
$`L = \kappa` recognises the ordinary henselization of $`R`, while taking $`L` to be a separable
closure of $`\kappa` recognises the strict henselization (Stacks, Definition 10.155.3 (04GQ)). Every
model — whether a colimit of pointed étale neighbourhoods or a stalk in the étale topology — can
then be compared through this predicate without reference to its construction.

The comparison rests on two theorems:

* {forward}`TauCeti.IsHenselization.existsUnique_comp_eq` (Stacks, Lemma 10.154.6 (08HR)): if $`A`
  is any ind-étale $`R`-algebra with an $`R`-algebra map $`\psi` from $`A` to $`L` and $`\chi` from
  $`B` to $`L` is a surjective $`R`-algebra map out of a Henselian local $`R`-algebra $`B`, there is
  a unique $`R`-algebra map $`f` from $`A` to $`B` satisfying $`\chi \circ f = \psi`. Neither
  Henselianity of $`A` nor surjectivity of $`\psi` is used, so this applies both to a henselization
  and to each étale stage of a colimit presentation.
* {forward}`TauCeti.IsHenselization.bijective_of_comp_eq` (Stacks, Lemma 10.154.7 (08HT)): when both
  $`\psi` and $`\chi` satisfy {forward (full := TauCeti.IsHenselization)}`IsHenselization`, every
  $`R`-algebra map $`f` from $`A` to $`B` with $`\chi \circ f = \psi` is bijective. Assembling the
  unique compatible map ({forward (full := TauCeti.IsHenselization.lift)}`lift`) into an isomorphism
  via {name}`AlgEquiv.ofBijective` produces the canonical $`R`-algebra isomorphism
  {forward}`TauCeti.IsHenselization.algEquiv` of $`\psi` and $`\chi`, from $`A` to $`B` over $`L`.

## Implementation notes

Neither
{forward (full := TauCeti.IsHenselization.henselianLocalRing)}`IsHenselization.henselianLocalRing`
nor {forward (full := TauCeti.IsHenselization.indEtale)}`IsHenselization.indEtale` can be registered
as a global typeclass instance, because $`L` and $`\psi` (and $`R` in the first case) do not appear
in the target type. Helper lemmas whose statements mention local-ring operations such as
$`\operatorname{maximalIdeal}(A)` or {name (full := IsLocalRing.ResidueField)}`ResidueField` of $`A`
take {name}`IsLocalRing` of $`A` as a typeclass argument so callers that already carry a local-ring
instance on $`A` find it automatically, while callers working with an abstract instance $`h` of
{forward}`TauCeti.IsHenselization` for $`\psi` obtain {name}`IsLocalRing` of $`A` from
{forward}`TauCeti.IsHenselization.isLocalRing` applied to $`h`. By contrast,
{name}`IsLocalHom` of $`\psi` mentions $`\psi` directly and is registered as a global instance
({forward (full := TauCeti.IsHenselization.isLocalHom)}`IsHenselization.isLocalHom`).

## Main declarations

* {forward}`TauCeti.IsHenselization`: recognition predicate for a henselization of $`R` at a
  field-valued point $`\psi` from $`A` to $`L`.
* {forward}`TauCeti.IsHenselization.residueFieldEquiv`: the $`R`-algebra isomorphism from
  $`\kappa(A)` to $`L` induced by $`\psi`.
* {forward}`TauCeti.IsHenselization.existsUnique_comp_eq`, {forward}`TauCeti.IsHenselization.lift`:
  existence and uniqueness of compatible $`R`-algebra maps from an ind-étale algebra into a
  Henselian local ring.
* {forward}`TauCeti.IsHenselization.bijective_of_comp_eq`,
  {forward}`TauCeti.IsHenselization.algEquiv`: uniqueness up to unique compatible isomorphism of
  henselizations at the same point.
* {forward}`TauCeti.IsHenselization.restrictScalars`: transitivity along an ind-étale base change
  $`R \to S`.

## References

* [Stacks Project, Definition 10.155.3 (04GQ)](https://stacks.math.columbia.edu/tag/04GQ)
* [Stacks Project, Lemma 10.154.6 (08HR)](https://stacks.math.columbia.edu/tag/08HR)
* [Stacks Project, Lemma 10.154.7 (08HT)](https://stacks.math.columbia.edu/tag/08HT)
-/

public section

open IsLocalRing

universe u v w

namespace TauCeti

/-- A _henselization_ of the ring {lean}`R` at the field-valued point $`R \to L`, recognised by its
properties: {lean}`A` is a Henselian local ring, ind-étale over {lean}`R` (a small filtered colimit
of étale {lean}`R`-algebras), and $`\psi : A \to L` is surjective, so that it identifies {lean}`L`
with the residue field of {lean}`A`. Nothing is assumed of {lean}`R`: {lean}`A` is a henselization
of {lean}`R` at the prime $`\ker (R \to L)`. For {lean}`R` local with residue field $`\kappa`,
$`L = \kappa` gives the henselization and a separable closure {lean}`L` of $`\kappa` the strict
henselization, Stacks, Definition 10.155.3 (04GQ); any two henselizations at the same point are
uniquely isomorphic over {lean}`L`, Stacks, Lemma 10.154.7 (08HT)
({forward}`IsHenselization.existsUnique_comp_eq` with
{forward}`IsHenselization.bijective_of_comp_eq`). -/
@[stacks 04GQ "recognised by the properties of 08HT, at any field-valued point"]
class IsHenselization {R A : Type u} {L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field L] [Algebra R L] (ψ : A →ₐ[R] L) : Prop where
  /-- {lean}`A` is a Henselian local ring. -/
  henselianLocalRing : HenselianLocalRing A
  /-- {lean}`A` is a small filtered colimit of étale {lean}`R`-algebras. -/
  indEtale : Algebra.IndEtale R A
  /-- {lean}`ψ` is surjective, hence identifies {lean}`L` with the residue field of {lean}`A`. -/
  surjective : Function.Surjective ψ

namespace IsHenselization

section Basic

variable {R A : Type u} {L : Type w} [CommRing R] [CommRing A] [Algebra R A]
  [Field L] [Algebra R L]

/-- The underlying ring of a henselization is a local ring. -/
theorem isLocalRing (ψ : A →ₐ[R] L) [h : IsHenselization ψ] : IsLocalRing A :=
  h.henselianLocalRing.toIsLocalRing

/-- A henselization of {lean}`R` is flat over {lean}`R`, since it is ind-étale over {lean}`R`. -/
theorem flat (ψ : A →ₐ[R] L) [h : IsHenselization ψ] : Module.Flat R A := by
  have := h.indEtale
  infer_instance

/-- The pointing map of a henselization is a local homomorphism: its kernel is the maximal ideal
of {lean}`A`. -/
instance isLocalHom (ψ : A →ₐ[R] L) [h : IsHenselization ψ] : IsLocalHom ψ := by
  have := h.isLocalRing
  refine ⟨fun a ha ↦ notMem_maximalIdeal.mp ?_⟩
  rw [← IsLocalRing.ker_eq_maximalIdeal ψ.toRingHom h.surjective, RingHom.mem_ker]
  exact ha.ne_zero

/-- An element of a henselization is a unit if and only if its image in the residue field {lean}`L`
is nonzero. -/
theorem isUnit_iff (ψ : A →ₐ[R] L) [IsHenselization ψ] (a : A) :
    IsUnit a ↔ ψ a ≠ 0 :=
  ⟨fun ha ↦ (ha.map ψ).ne_zero,
    fun ha ↦ isUnit_of_map_unit ψ a (isUnit_iff_ne_zero.mpr ha)⟩

/-- Over a ring {lean}`R` with a local point $`R \to L` (which forces {lean}`R` to be local), every
henselization at $`R \to L` is faithfully flat over {lean}`R`. -/
theorem faithfullyFlat (ψ : A →ₐ[R] L) [IsHenselization ψ]
    [hRL : IsLocalHom (algebraMap R L)] : Module.FaithfullyFlat R A := by
  have := (algebraMap R L).domain_isLocalRing
  have := isLocalRing ψ
  have := flat ψ
  have : IsLocalHom (ψ.toRingHom.comp (algebraMap R A)) := ψ.comp_algebraMap.symm ▸ hRL
  have := isLocalHom_of_comp (algebraMap R A) ψ.toRingHom
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

section IsLocalRing

variable [IsLocalRing A]

/-- The kernel of the pointing map {lean}`ψ : A →ₐ[R] L` is the maximal ideal of {lean}`A`. -/
theorem ker_eq_maximalIdeal (ψ : A →ₐ[R] L) [h : IsHenselization ψ] :
    RingHom.ker (ψ : A →+* L) = maximalIdeal A :=
  IsLocalRing.ker_eq_maximalIdeal ψ.toRingHom h.surjective

/-- The maximal ideal of {lean}`A` contracts in {lean}`R` to the prime ideal $`\ker (R \to L)`
determined by the point. -/
theorem comap_maximalIdeal (ψ : A →ₐ[R] L) [IsHenselization ψ] :
    (maximalIdeal A).comap (algebraMap R A) = RingHom.ker (algebraMap R L) := by
  rw [← ker_eq_maximalIdeal ψ]
  ext r
  simp

/-- The {lean}`R`-algebra isomorphism from $`\kappa(A)` to $`L` induced by the surjective map
{lean}`ψ : A →ₐ[R] L`. -/
noncomputable def residueFieldEquiv (ψ : A →ₐ[R] L) [h : IsHenselization ψ] :
    ResidueField A ≃ₐ[R] L :=
  residueFieldAlgEquivOfSurjective h.surjective

/-- {lean}`residueFieldEquiv ψ` unfolds to {name}`residueFieldAlgEquivOfSurjective` applied to
{name}`IsHenselization.surjective`. -/
theorem residueFieldEquiv_def (ψ : A →ₐ[R] L) [h : IsHenselization ψ] :
    residueFieldEquiv ψ = residueFieldAlgEquivOfSurjective h.surjective :=
  (rfl)

/-- {lean}`residueFieldEquiv ψ` sends the residue of {lean}`a` to {lean}`ψ a`. -/
@[simp]
theorem residueFieldEquiv_residue (ψ : A →ₐ[R] L) [h : IsHenselization ψ] (a : A) :
    residueFieldEquiv ψ (residue A a) = ψ a :=
  residueFieldAlgEquivOfSurjective_residue h.surjective a

/-- The inverse of {lean}`residueFieldEquiv ψ` sends {lean}`ψ a` to the residue of {lean}`a`. -/
@[simp]
theorem residueFieldEquiv_symm_apply (ψ : A →ₐ[R] L) [h : IsHenselization ψ] (a : A) :
    (residueFieldEquiv ψ).symm (ψ a) = residue A a :=
  residueFieldAlgEquivOfSurjective_symm_apply h.surjective a

end IsLocalRing

end Basic

section Lift

/-- *Maps out of an ind-étale algebra into a Henselian local ring.* If {lean}`A` is ind-étale over
{lean}`R`, $`\psi : A \to L` is an {lean}`R`-algebra map to a field, and $`\chi : B \to L` is a
surjective {lean}`R`-algebra map from a Henselian local ring, there is a unique {lean}`R`-algebra
map $`f : A \to B` with $`\chi \circ f = \psi` ({forward}`IsHenselization.lift`), Stacks, Lemma
10.154.6 (08HR). Neither Henselianity of {lean}`A` nor surjectivity of {lean}`ψ` is needed, so the
theorem applies to every étale stage $`A_i` of a henselization as well as to the henselization
itself. Without surjectivity of {lean}`χ` there is in general no such map, as {lean}`L` need not
embed in $`\kappa(B)` over {lean}`R`. -/
@[stacks 08HR "for an ind-étale algebra and the residue map induced by ψ and χ"]
theorem existsUnique_comp_eq {R A : Type u} {B L : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Algebra.IndEtale R A] [CommRing B] [Algebra R B]
    [HenselianLocalRing B] [Field L] [Algebra R L] (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    (hχ : Function.Surjective χ) : ∃! f : A →ₐ[R] B, χ.comp f = ψ :=
  (HenselianLocalRing.comp_bijective_of_surjective χ hχ).existsUnique ψ

variable {R A : Type u} {B : Type v} {L : Type w} [CommRing R]
  [CommRing A] [Algebra R A] [Algebra.IndEtale R A] [CommRing B] [Algebra R B]
  [HenselianLocalRing B] [Field L] [Algebra R L]

/-- The unique {lean}`R`-algebra map {lean}`A →ₐ[R] B` from an ind-étale {lean}`R`-algebra {lean}`A`
to a Henselian local {lean}`R`-algebra {lean}`B` lifting {lean}`ψ : A →ₐ[R] L` along a surjective
{lean}`R`-algebra map {lean}`χ : B →ₐ[R] L`. -/
noncomputable def lift (ψ : A →ₐ[R] L) {χ : B →ₐ[R] L} (hχ : Function.Surjective χ) :
    A →ₐ[R] B :=
  Function.surjInv (HenselianLocalRing.comp_bijective_of_surjective χ hχ).2 ψ

/-- Composing {lean}`lift ψ hχ` with {lean}`χ` recovers {lean}`ψ`. -/
@[simp]
theorem comp_lift (ψ : A →ₐ[R] L) {χ : B →ₐ[R] L} (hχ : Function.Surjective χ) :
    χ.comp (lift ψ hχ) = ψ :=
  Function.surjInv_eq (HenselianLocalRing.comp_bijective_of_surjective χ hχ).2 ψ

/-- Elementwise form of {name}`comp_lift`. -/
@[simp]
theorem apply_lift (ψ : A →ₐ[R] L) {χ : B →ₐ[R] L} (hχ : Function.Surjective χ) (a : A) :
    χ (lift ψ hχ a) = ψ a :=
  DFunLike.congr_fun (comp_lift ψ hχ) a

/-- Every {lean}`R`-algebra map {lean}`f : A →ₐ[R] B` satisfying $`\chi \circ f = \psi` agrees with
{lean}`lift ψ hχ`. -/
theorem eq_lift {ψ : A →ₐ[R] L} {χ : B →ₐ[R] L} (hχ : Function.Surjective χ)
    {f : A →ₐ[R] B} (hf : χ.comp f = ψ) : f = lift ψ hχ :=
  (HenselianLocalRing.comp_bijective_of_surjective χ hχ).1 (hf.trans (comp_lift ψ hχ).symm)

/-- Lifting {lean}`ψ` along itself gives the identity map. -/
@[simp]
theorem lift_self [HenselianLocalRing A] (ψ : A →ₐ[R] L) (hψ : Function.Surjective ψ) :
    lift ψ hψ = AlgHom.id R A :=
  (eq_lift hψ (AlgHom.comp_id ψ)).symm

/-- Compatible lifts compose: lifting {lean}`ψ` to {lean}`B'` and then {lean}`χ` to {lean}`C` equals
lifting {lean}`ψ` directly to {lean}`C`. -/
@[simp]
theorem lift_comp_lift {B' : Type u} {C : Type v} [CommRing B'] [Algebra R B']
    [Algebra.IndEtale R B'] [HenselianLocalRing B'] [CommRing C] [Algebra R C]
    [HenselianLocalRing C] (ψ : A →ₐ[R] L) {χ : B' →ₐ[R] L} (hχ : Function.Surjective χ)
    {ω : C →ₐ[R] L} (hω : Function.Surjective ω) :
    (lift χ hω).comp (lift ψ hχ) = lift ψ hω :=
  eq_lift hω (by rw [← AlgHom.comp_assoc, comp_lift, comp_lift])

/-- Elementwise form of {name}`lift_comp_lift`. -/
@[simp]
theorem lift_apply_lift {B' : Type u} {C : Type v} [CommRing B'] [Algebra R B']
    [Algebra.IndEtale R B'] [HenselianLocalRing B'] [CommRing C] [Algebra R C]
    [HenselianLocalRing C] (ψ : A →ₐ[R] L) {χ : B' →ₐ[R] L} (hχ : Function.Surjective χ)
    {ω : C →ₐ[R] L} (hω : Function.Surjective ω) (a : A) :
    lift χ hω (lift ψ hχ a) = lift ψ hω a :=
  DFunLike.congr_fun (lift_comp_lift ψ hχ hω) a

/-- When {lean}`ψ` is a local homomorphism (in particular whenever {lean}`IsHenselization ψ` holds),
the lift {lean}`lift ψ hχ` is a local homomorphism. -/
instance isLocalHom_lift (ψ : A →ₐ[R] L) [IsLocalHom ψ] {χ : B →ₐ[R] L}
    (hχ : Function.Surjective χ) : IsLocalHom (lift ψ hχ) where
  map_nonunit a ha := isUnit_of_map_unit ψ a (by simpa using ha.map χ)

end Lift

section Uniqueness

/-- *Uniqueness of henselizations.* If $`\psi : A \to L` and $`\chi : B \to L` are henselizations of
{lean}`R` at the same point, every {lean}`R`-algebra map $`f : A \to B` with $`\chi \circ f = \psi`
is bijective. Together with {name}`existsUnique_comp_eq`, which supplies the unique compatible map
{name}`lift` applied to {lean}`ψ` and {lean}`hχ.surjective`, this is Stacks, Lemma 10.154.7
(08HT); {forward}`IsHenselization.algEquiv` packages that map into an {lean}`R`-algebra isomorphism
{lean}`A ≃ₐ[R] B`. -/
@[stacks 08HT "bijectivity of every compatible map"]
theorem bijective_of_comp_eq {R A B : Type u} {L : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Field L] [Algebra R L]
    (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L) [hψ : IsHenselization ψ] [hχ : IsHenselization χ]
    (f : A →ₐ[R] B) (hf : χ.comp f = ψ) : Function.Bijective f := by
  have := hψ.henselianLocalRing
  have := hψ.indEtale
  have := hχ.henselianLocalRing
  have := hχ.indEtale
  rw [eq_lift hχ.surjective hf]
  exact (AlgEquiv.ofAlgHom (lift ψ hχ.surjective) (lift χ hψ.surjective)
    (by simp) (by simp)).bijective

variable {R A B C : Type u} {L : Type w} [CommRing R]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
  [Field L] [Algebra R L]

/-- The canonical {lean}`R`-algebra isomorphism {lean}`A ≃ₐ[R] B` between two henselizations of
{lean}`R` at the same field-valued point $`R \to L`, obtained by promoting the unique compatible map
{name}`lift` via {name}`AlgEquiv.ofBijective`. -/
@[stacks 08HT "unique isomorphism of henselizations at the same point"]
noncomputable def algEquiv (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    [hψ : IsHenselization ψ] [hχ : IsHenselization χ] : A ≃ₐ[R] B :=
  have := hψ.indEtale
  have := hχ.henselianLocalRing
  AlgEquiv.ofBijective (lift ψ hχ.surjective)
    (bijective_of_comp_eq ψ χ _ (comp_lift ψ hχ.surjective))

/-- The underlying {lean}`R`-algebra map of {lean}`algEquiv ψ χ` is {name}`lift` applied to
{lean}`ψ` and {lean}`hχ.surjective`. -/
theorem toAlgHom_algEquiv (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    [hψ : IsHenselization ψ] [hχ : IsHenselization χ] :
    have := hψ.indEtale
    have := hχ.henselianLocalRing
    (algEquiv ψ χ).toAlgHom = lift ψ hχ.surjective :=
  (rfl)

/-- Composing {lean}`algEquiv ψ χ` with {lean}`χ` gives {lean}`ψ`. -/
@[simp]
theorem comp_algEquiv (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    [hψ : IsHenselization ψ] [hχ : IsHenselization χ] :
    χ.comp (algEquiv ψ χ : A →ₐ[R] B) = ψ := by
  have := hψ.indEtale
  have := hχ.henselianLocalRing
  exact comp_lift ψ hχ.surjective

/-- Elementwise form of {name}`comp_algEquiv`. -/
@[simp]
theorem apply_algEquiv (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    [IsHenselization ψ] [IsHenselization χ] (a : A) :
    χ (algEquiv ψ χ a) = ψ a :=
  DFunLike.congr_fun (comp_algEquiv ψ χ) a

/-- Any {lean}`R`-algebra map {lean}`f : A →ₐ[R] B` satisfying $`\chi \circ f = \psi` agrees with
{lean}`algEquiv ψ χ`. -/
theorem eq_algEquiv_toAlgHom {ψ : A →ₐ[R] L} {χ : B →ₐ[R] L}
    [hψ : IsHenselization ψ] [hχ : IsHenselization χ] {f : A →ₐ[R] B} (hf : χ.comp f = ψ) :
    f = (algEquiv ψ χ).toAlgHom := by
  have := hψ.indEtale
  have := hχ.henselianLocalRing
  exact eq_lift hχ.surjective hf

/-- Any {lean}`R`-algebra isomorphism {lean}`e : A ≃ₐ[R] B` satisfying $`\chi \circ e = \psi` equals
{lean}`algEquiv ψ χ`. -/
theorem eq_algEquiv {ψ : A →ₐ[R] L} {χ : B →ₐ[R] L}
    [IsHenselization ψ] [IsHenselization χ] {e : A ≃ₐ[R] B} (he : χ.comp e.toAlgHom = ψ) :
    e = algEquiv ψ χ :=
  AlgEquiv.ext fun a ↦ DFunLike.congr_fun (eq_algEquiv_toAlgHom he) a

/-- Comparing a henselization with itself gives the identity isomorphism. -/
@[simp]
theorem algEquiv_refl (ψ : A →ₐ[R] L) [IsHenselization ψ] :
    algEquiv ψ ψ = AlgEquiv.refl :=
  (eq_algEquiv (AlgHom.comp_id ψ)).symm

/-- Reversing the order of two henselizations inverts their comparison isomorphism. -/
@[simp]
theorem algEquiv_symm (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L)
    [IsHenselization ψ] [IsHenselization χ] :
    (algEquiv ψ χ).symm = algEquiv χ ψ :=
  eq_algEquiv (AlgHom.ext fun b ↦ by
    simpa using (apply_algEquiv ψ χ ((algEquiv ψ χ).symm b)).symm)

/-- Comparison isomorphisms of henselizations compose transitively. -/
@[simp]
theorem algEquiv_trans (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L) (ω : C →ₐ[R] L)
    [IsHenselization ψ] [IsHenselization χ] [IsHenselization ω] :
    (algEquiv ψ χ).trans (algEquiv χ ω) = algEquiv ψ ω :=
  eq_algEquiv (AlgHom.ext fun a ↦ by simp)

/-- Elementwise form of {name}`algEquiv_trans`. -/
@[simp]
theorem algEquiv_apply_algEquiv (ψ : A →ₐ[R] L) (χ : B →ₐ[R] L) (ω : C →ₐ[R] L)
    [IsHenselization ψ] [IsHenselization χ] [IsHenselization ω] (a : A) :
    algEquiv χ ω (algEquiv ψ χ a) = algEquiv ψ ω a := by
  rw [← AlgEquiv.trans_apply, algEquiv_trans]

end Uniqueness

section Permanence

/-- A Henselian local ring {lean}`R` equipped with a surjective {lean}`R`-algebra map
{lean}`ψ : R →ₐ[R] L` onto a field is already its own henselization at {lean}`ψ`. -/
theorem of_surjective_of_henselianLocalRing {R : Type u} {L : Type*} [CommRing R]
    [HenselianLocalRing R] [Field L] [Algebra R L] (ψ : R →ₐ[R] L) (hψ : Function.Surjective ψ) :
    IsHenselization ψ where
  henselianLocalRing := inferInstance
  indEtale := inferInstance
  surjective := hψ

/-- A Henselian local ring {lean}`R` is its own henselization at the residue map $`R \to \kappa(R)`.
-/
instance ofId_residueField (R : Type u) [CommRing R] [HenselianLocalRing R] :
    IsHenselization (Algebra.ofId R (ResidueField R)) :=
  of_surjective_of_henselianLocalRing _ residue_surjective

/-- An ind-étale field {lean}`R`-algebra {lean}`L` (in particular a field over itself) is its own
henselization at the identity map {lean}`AlgHom.id R L`. -/
instance id (R L : Type u) [CommRing R] [Field L] [Algebra R L] [Algebra.IndEtale R L] :
    IsHenselization (AlgHom.id R L) :=
  ⟨inferInstance, inferInstance, Function.surjective_id⟩

/-- Transport {name}`IsHenselization` along an {lean}`R`-algebra isomorphism {lean}`e : A ≃ₐ[R] B`.
-/
theorem of_algEquiv {R A B : Type u} {L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Field L] [Algebra R L] (ψ : A →ₐ[R] L) [h : IsHenselization ψ]
    (e : A ≃ₐ[R] B) : IsHenselization (ψ.comp e.symm.toAlgHom) := by
  have := h.henselianLocalRing
  have := h.indEtale
  have : Nontrivial B := e.symm.toEquiv.nontrivial
  exact
    { henselianLocalRing := e.toRingEquiv.toRingHom.henselianLocalRing_of_surjective e.surjective
      indEtale := Algebra.IndEtale.of_equiv e
      surjective := h.surjective.comp e.symm.surjective }

/-- Pre-composing the pointing map with an {lean}`R`-algebra isomorphism preserves
{name}`IsHenselization`. -/
@[simp]
theorem comp_algEquiv_iff {R A B : Type u} {L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Field L] [Algebra R L] (ψ : B →ₐ[R] L) (e : A ≃ₐ[R] B) :
    IsHenselization (ψ.comp e.toAlgHom) ↔ IsHenselization ψ := by
  have hEq : (ψ.comp e.toAlgHom).comp e.symm.toAlgHom = ψ := AlgHom.ext fun b ↦ by simp
  exact ⟨fun _ ↦ hEq ▸ of_algEquiv (ψ.comp e.toAlgHom) e, fun _ ↦ of_algEquiv ψ e.symm⟩

/-- Post-composing the pointing map with an {lean}`R`-algebra isomorphism of fields preserves
{name}`IsHenselization`. -/
@[simp]
theorem algEquiv_comp_iff {R A : Type u} {L L' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Field L] [Algebra R L] [Field L'] [Algebra R L'] (e : L ≃ₐ[R] L') (ψ : A →ₐ[R] L) :
    IsHenselization (e.toAlgHom.comp ψ) ↔ IsHenselization ψ :=
  ⟨fun h ↦ ⟨h.henselianLocalRing, h.indEtale, fun x ↦ by
      obtain ⟨a, ha⟩ := h.surjective (e x)
      exact ⟨a, e.injective ha⟩⟩,
    fun h ↦ ⟨h.henselianLocalRing, h.indEtale, e.surjective.comp h.surjective⟩⟩

/-- *Transitivity along ind-étale extensions.* If {lean}`S` is ind-étale over {lean}`R` (for
instance a localization of {lean}`R` at a prime) and {lean}`ψ : A →ₐ[S] L` is a henselization of
{lean}`S`, then {lean}`ψ` restricted to {lean}`R` is a henselization of {lean}`R`. -/
theorem restrictScalars (R : Type u) {S A : Type u} {L : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IndEtale R S] [CommRing A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] [Field L] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    (ψ : A →ₐ[S] L) [h : IsHenselization ψ] :
    IsHenselization (ψ.restrictScalars R) := by
  have := h.indEtale
  exact
    { henselianLocalRing := h.henselianLocalRing
      indEtale := Algebra.IndEtale.comp (R := R) (S := S) A
      surjective := h.surjective }

end Permanence

-- Sanity check: an ind-étale field algebra (in particular a field over itself) is its own
-- henselization at the identity map.
example (K : Type u) [Field K] : IsHenselization (AlgHom.id K K) := inferInstance
example (R L : Type u) [CommRing R] [Field L] [Algebra R L] [Algebra.IndEtale R L] :
    IsHenselization (AlgHom.id R L) := inferInstance

-- Sanity check: for a prime `p`, `ZMod p` is a Henselian local ring and `ZMod p → ZMod p` is
-- surjective, yet it is not a henselization of `ℤ` because `ZMod p` is not flat over `ℤ`.
example (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsHenselization (IsScalarTower.toAlgHom ℤ (ZMod p) (ZMod p)) := by
  intro h
  have := h.flat
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod p)
    (mem_nonZeroDivisors_of_ne_zero hp0)
  exact one_ne_zero (hreg (by simp))

end IsHenselization

end TauCeti
