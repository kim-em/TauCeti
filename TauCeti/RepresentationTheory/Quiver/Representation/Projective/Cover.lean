/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Projective.Cover
public import TauCeti.RepresentationTheory.Quiver.Representation.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertex projective is the projective cover of the vertex simple

For a vertex $`i` of a quiver $`Q` the surjection $`P_i \twoheadrightarrow S_i` of
{module}`TauCeti.RepresentationTheory.Quiver.Representation.Comparison` exhibits the vertex simple
as a quotient of the vertex projective. This file proves that as soon as the trivial path is the
only path $`i \to i`, that surjection is a _projective cover_: it is an essential epimorphism, so
nothing smaller than $`P_i` maps onto $`S_i`.

Some such hypothesis is genuinely needed. For the quiver with one vertex and one loop the path
algebra is $`k[X]`, the kernel of $`P_i \twoheadrightarrow S_i` is the ideal $`(X)`, and
$`(X) + (X - 1) = k[X]` with $`(X - 1)` proper, so that kernel is not superfluous and
$`P_i \twoheadrightarrow S_i` is not a cover. The hypothesis used below is the _local_ one, that
every path $`p` of type {name}`Quiver.Path` from $`i` to $`i` equals {name}`Quiver.Path.nil`: what
it buys is that the vertex space $`(P_i)_i` is the _line_ through the basis vector of the trivial
path ({name}`TauCeti.exists_eq_smul_indecProjRepBasis_nil`), and a morphism
$`g : X \longrightarrow P_i` whose composite with $`P_i \twoheadrightarrow S_i` is onto must then
hit that basis vector exactly, not merely up to the kernel. Cycles elsewhere in $`Q` are irrelevant
to the cover at $`i`, so acyclicity of the whole quiver is a sufficient uniform hypothesis rather
than a necessary one: a proof carrying $`hQ` : {name}`TauCeti.Quiver.IsAcyclic` $`Q` instantiates
every result below by passing {name}`TauCeti.Quiver.IsAcyclic.eq_nil` of $`hQ`.

Hitting it is already enough, with no hypothesis on $`Q` at all: $`P_i` is _generated_ by the basis
vector of the trivial path, so a morphism into $`P_i` whose image contains it is a *split*
epimorphism. That half of the argument is quiver-independent structure theory of $`P_i` and lives
upstream, beside the universal property it is a corollary of, in
{module}`TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic`
({name}`TauCeti.isSplitEpi_of_app_eq_indecProjRepBasis_nil`, together with the line lemma and
{name}`TauCeti.eq_id_of_app_indecProjRepBasis_nil_eq_self`). The essential-epimorphism statement
below is the composite of that generation lemma with the line lemma.

Two consequences package the cover: the comparison morphism admits no endomorphism of $`P_i` over
$`S_i` other than the identity (rigidity), and every projective representation mapping onto $`S_i`
has $`P_i` as a direct summand (minimality). They stand in different relations to the general
theory. Rigidity _sharpens_ it: {name}`TauCeti.IsEssentialEpi.isIso_of_comp_eq` concludes only that
such an endomorphism is an isomorphism, while here it is the identity. Minimality is an
instantiation rather than a sharpening — the general split-factorization statement
{name}`TauCeti.IsEssentialEpi.exists_comp_eq_and_isSplitEpi` read at $`P_i \twoheadrightarrow S_i`.
Uniqueness — that any two projective covers of $`S_i` are isomorphic over $`S_i`, so $`P_i` is _the_
projective cover of $`S_i` — is the general categorical statement
{name}`TauCeti.IsEssentialEpi.exists_iso`, instantiated here at $`P_i \twoheadrightarrow S_i`.

The cover is stated in the category of representations, not through the module-level
{name (scope := "TauCeti.Algebra.Module.ProjectiveCover.Basic")}`TauCeti.IsProjectiveCover`. It is
the categorical reading of the _same_ condition: over an additive group
{name (scope := "TauCeti.Algebra.Module.ProjectiveCover.Basic")}`TauCeti.isProjectiveCover_iff_forall_surjective`
says that the projective covers of a module are exactly the essential epimorphisms onto it from a
projective module, and that is what is proved here for $`P_i \twoheadrightarrow S_i`. Transporting
the statement across
{name (scope := "TauCeti.RepresentationTheory.Quiver.Representation.AsModule")}`TauCeti.quiverRepEquivalence`
to a literal
{name (scope := "TauCeti.Algebra.Module.ProjectiveCover.Basic")}`TauCeti.IsProjectiveCover` of
$`kQ`-modules would need two further bridges — the identification of the image of $`P_i` with the
left ideal $`kQ \cdot e_i`, and the comparison of an essential epimorphism of {name}`ModuleCat` with
a superfluous kernel — and neither is built here.

Every statement here compares $`P_i` with $`S_i`, so every statement here takes the field in the
universe $`\max(v, w)` of the vertices and the arrows: that is the restriction under which the two
objects lie in a common category at all, and the implementation notes of
{module}`TauCeti.RepresentationTheory.Quiver.Representation.Comparison` document it. The generation
lemmas mention only $`P_i` and carry no such restriction, which is a second reason they live
upstream in {module}`TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic` rather
than here.

## Main results

* {forward}`TauCeti.eq_indecProjRepBasis_nil_of_app_eq_simpleRepGenerator` and
  {forward}`TauCeti.exists_app_eq_indecProjRepBasis_nil`: with no nontrivial path $`i \to i`,
  $`P_i \twoheadrightarrow S_i` separates that basis vector from the rest of $`(P_i)_i`, so a
  morphism into $`P_i` that is onto $`S_i` after composing with it hits the basis vector.
* {forward}`TauCeti.isSplitEpi_of_epi_comp_indecProjRepToSimpleRep` and
  {forward}`TauCeti.epi_of_epi_comp_indecProjRepToSimpleRep`: *$`P_i \twoheadrightarrow S_i` is an
  essential epimorphism* — in the sharper form that every $`g : X \longrightarrow P_i` whose
  composite with it is an epimorphism is already a _split_ epimorphism — so $`P_i` is the projective
  cover of $`S_i`.
* {forward}`TauCeti.eq_id_of_comp_indecProjRepToSimpleRep_eq_self`: the cover is rigid — an
  endomorphism of $`P_i` commuting with it is the identity.
* {forward}`TauCeti.isEssentialEpi_indecProjRepToSimpleRep`: the cover packaged as a
  {name}`TauCeti.IsEssentialEpi`, the form the general theory consumes.
* {forward}`TauCeti.exists_comp_indecProjRepToSimpleRep_eq_and_isSplitEpi`: the cover is minimal —
  every projective representation mapping onto $`S_i` retracts onto $`P_i`, by a retraction that
  factors the given map through the cover.
* {forward}`TauCeti.exists_iso_indecProjRep`: *the cover is unique* — every projective cover of
  $`S_i` is isomorphic to $`P_i` over $`S_i`.

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, LMS Student Texts 65, CUP (2006), I.5 and III.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w

variable (k : Type (max v w)) {Q : Type v} [Field k] [Quiver.{w} Q]

/-- *$`P_i \twoheadrightarrow S_i` pins down the basis vector of the trivial path*: with no
nontrivial path $`i \to i`, it is the only vector of $`(P_i)_i` sent to the generator of the line
$`(S_i)_i`. With a cycle at {lean}`i` this fails: any vector differing from it by a path of positive
length $`i \to i` has the same image. -/
theorem eq_indecProjRepBasis_nil_of_app_eq_simpleRepGenerator {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    {v : (indecProjRep k Q i).obj i}
    (hv : (indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i) v = simpleRepGenerator k i) :
    v = indecProjRepBasis k i i Quiver.Path.nil := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_indecProjRepBasis_nil k i h v
  -- The component is a `ModuleCat` morphism read through `ConcreteCategory.hom`, which `rw` alone
  -- cannot see past, so the scalar is pulled out by hand.
  have hsmul : (indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i)
        (c • indecProjRepBasis k i i Quiver.Path.nil)
      = c • (indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i)
        (indecProjRepBasis k i i Quiver.Path.nil) :=
    map_smul _ c _
  rw [hsmul, indecProjRepToSimpleRep_app_nil] at hv
  have hc : c = 1 := by
    have hval := congrArg (simpleRepSelfEquiv k i) hv
    rwa [map_smul, simpleRepSelfEquiv_apply_generator, smul_eq_mul, mul_one] at hval
  rw [hc, one_smul]

/-- With no nontrivial path $`i \to i`, a morphism $`g : X \longrightarrow P_i` whose composite with
$`P_i \twoheadrightarrow S_i` is an epimorphism hits the basis vector of the trivial path.
Epimorphisms of representations are surjective vertex by vertex, so the generator of $`(S_i)_i` has
a preimage, and {name}`TauCeti.eq_indecProjRepBasis_nil_of_app_eq_simpleRepGenerator` identifies its
image in $`(P_i)_i`. -/
theorem exists_app_eq_indecProjRepBasis_nil {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil) {X : QuiverRep k Q}
    (g : X ⟶ indecProjRep k Q i) (hg : Epi (g ≫ indecProjRepToSimpleRep k i)) :
    ∃ x : X.obj ((Paths.of Q).obj i),
      g.app ((Paths.of Q).obj i) x = indecProjRepBasis k i i Quiver.Path.nil := by
  have hepi : Epi ((g ≫ indecProjRepToSimpleRep k i).app ((Paths.of Q).obj i)) :=
    (NatTrans.epi_iff_epi_app _).1 hg _
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 hepi (simpleRepGenerator k i)
  exact ⟨y, eq_indecProjRepBasis_nil_of_app_eq_simpleRepGenerator k h hy⟩

/-- *$`P_i \twoheadrightarrow S_i` is an essential epimorphism, in the strong split form*: with no
nontrivial path $`i \to i`, a morphism into $`P_i` that becomes an epimorphism after composing with
it is already a split epimorphism. This is the projective-cover property of $`P_i` in its sharpest
form: the composite already being onto $`S_i` forces {lean}`g` to have a section, so $`P_i` is a
direct summand of every source that covers $`S_i` through it. -/
theorem isSplitEpi_of_epi_comp_indecProjRepToSimpleRep {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    {X : QuiverRep k Q} (g : X ⟶ indecProjRep k Q i)
    (hg : Epi (g ≫ indecProjRepToSimpleRep k i)) : IsSplitEpi g := by
  obtain ⟨x, hx⟩ := exists_app_eq_indecProjRepBasis_nil k h g hg
  exact isSplitEpi_of_app_eq_indecProjRepBasis_nil k g hx

/-- *$`P_i` is the projective cover of $`S_i` when the trivial path is the only path $`i \to i`*:
$`P_i \twoheadrightarrow S_i` is an epimorphism from a projective object
({name}`TauCeti.epi_indecProjRepToSimpleRep`, {name}`TauCeti.projective_indecProjRep`) that is
_essential_, a morphism into $`P_i` being an epimorphism as soon as its composite with the cover is.
-/
theorem epi_of_epi_comp_indecProjRepToSimpleRep {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    {X : QuiverRep k Q} (g : X ⟶ indecProjRep k Q i)
    (hg : Epi (g ≫ indecProjRepToSimpleRep k i)) : Epi g := by
  have hsplit : IsSplitEpi g := isSplitEpi_of_epi_comp_indecProjRepToSimpleRep k h g hg
  infer_instance

/-- *The cover is rigid*: with no nontrivial path $`i \to i`, an endomorphism of $`P_i` commuting
with $`P_i \twoheadrightarrow S_i` is the identity, not merely an isomorphism; in particular
$`P_i \twoheadrightarrow S_i` admits no automorphism over $`S_i` other than the identity. This is
sharper than what an arbitrary projective cover gives,
{name}`TauCeti.IsEssentialEpi.isIso_of_comp_eq` concluding only that such an endomorphism is an
isomorphism. -/
theorem eq_id_of_comp_indecProjRepToSimpleRep_eq_self {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    (f : indecProjRep k Q i ⟶ indecProjRep k Q i)
    (hf : f ≫ indecProjRepToSimpleRep k i = indecProjRepToSimpleRep k i) :
    f = 𝟙 (indecProjRep k Q i) := by
  refine eq_id_of_app_indecProjRepBasis_nil_eq_self k f
    (eq_indecProjRepBasis_nil_of_app_eq_simpleRepGenerator k h ?_)
  rw [← indecProjRepHomEquiv_apply, ← indecProjRepHomEquiv_comp, hf,
    indecProjRepHomEquiv_apply, indecProjRepToSimpleRep_app_nil]

/-- *$`P_i \twoheadrightarrow S_i` is a projective cover*, packaged as a
{name}`TauCeti.IsEssentialEpi`: it is an epimorphism ({name}`TauCeti.epi_indecProjRepToSimpleRep`)
and essential ({name}`TauCeti.epi_of_epi_comp_indecProjRepToSimpleRep`). Together with
{name}`TauCeti.projective_indecProjRep` this is the hypothesis the general theory of projective
covers consumes. -/
theorem isEssentialEpi_indecProjRepToSimpleRep {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil) :
    IsEssentialEpi (indecProjRepToSimpleRep k i) where
  epi := inferInstance
  epi_of_epi_comp g hg := epi_of_epi_comp_indecProjRepToSimpleRep k h g hg

/-- *The cover is minimal*: with no nontrivial path $`i \to i`, every projective representation
mapping onto $`S_i` retracts onto $`P_i`, so $`P_i` is a direct summand of it. The retraction is
produced over the given map, factoring it through the cover. This is the general minimality
statement {name}`TauCeti.IsEssentialEpi.exists_comp_eq_and_isSplitEpi` read at
$`P_i \twoheadrightarrow S_i`. -/
theorem exists_comp_indecProjRepToSimpleRep_eq_and_isSplitEpi {i : Q}
    (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    {X : QuiverRep k Q} [Projective X] (f : X ⟶ simpleRep k Q i) (hf : Epi f) :
    ∃ g : X ⟶ indecProjRep k Q i, g ≫ indecProjRepToSimpleRep k i = f ∧ IsSplitEpi g :=
  (isEssentialEpi_indecProjRepToSimpleRep k h).exists_comp_eq_and_isSplitEpi hf

/-- *The projective cover of $`S_i` is $`P_i`, uniquely.* With no nontrivial path $`i \to i`, every
projective cover of the vertex simple $`S_i` — every essential epimorphism onto it from a projective
representation — is isomorphic to $`P_i \twoheadrightarrow S_i` by an isomorphism over $`S_i`. This
is what makes $`P_i` _the_ projective cover of $`S_i`, and it is the general uniqueness statement
{name}`TauCeti.IsEssentialEpi.exists_iso` read at the vertex cover. -/
theorem exists_iso_indecProjRep {i : Q} (h : ∀ p : Quiver.Path i i, p = Quiver.Path.nil)
    {X : QuiverRep k Q} [Projective X] {π : X ⟶ simpleRep k Q i} (hπ : IsEssentialEpi π) :
    ∃ e : indecProjRep k Q i ≅ X, e.hom ≫ π = indecProjRepToSimpleRep k i :=
  (isEssentialEpi_indecProjRepToSimpleRep k h).exists_iso hπ

end TauCeti
