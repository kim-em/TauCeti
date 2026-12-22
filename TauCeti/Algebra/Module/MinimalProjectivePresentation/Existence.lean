/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of minimal projective presentations over a semiprimary ring

{module}`TauCeti.Algebra.Module.MinimalProjectivePresentation.Basic` develops a minimal projective
presentation $`P_1 \to P_0 \to M \to 0` as a _given_ datum: it is a quotient of every projective
presentation, and it is unique up to isomorphism of the whole diagram, but nothing there produces
one. This file supplies the existence theorem, over the same class of rings that carries projective
covers: over a *semiprimary* ring — Mathlib's {name}`IsSemiprimaryRing`, as a finite-dimensional
algebra is — *every* module has a minimal projective presentation
({forward}`TauCeti.exists_isMinimalProjectivePresentation`), with no finiteness hypothesis on the
module.

## The construction

A minimal projective presentation is two projective covers stacked, and
{name}`TauCeti.IsProjectiveCover.isMinimalProjectivePresentation` is the step that stacks them: a
cover $`p_0 : P_0 \twoheadrightarrow M`, followed by a cover of the syzygy $`\ker p_0` pushed back
into $`P_0` along the inclusion of the syzygy. So there is nothing to prove beyond applying
{name}`TauCeti.exists_isProjectiveCover` twice, and the only thing worth saying is why the second
application is available. Over a semiperfect ring it would not be, at least not in this generality:
semiperfectness guarantees a projective cover only for the finitely generated modules, so the syzygy
would have to be proved finitely generated before a cover of it could be produced, and that is a
noetherian hypothesis on $`P_0`, hence on the ring. A semiprimary ring covers _every_ module, so the
second step is the first step again and the presented module may be arbitrary.

Finite generation is therefore not part of the existence statements, and a consumer that needs it
reads it off the presentation they produce: {name}`TauCeti.IsProjectiveCover.finite` makes the
middle term finitely generated as soon as $`M` is, with no hypothesis on the ring at all, and
{name}`TauCeti.IsMinimalProjectivePresentation.finite` makes the left-hand source finitely generated
as soon as the middle term is noetherian, noetherianity being what makes the syzygy cut out of the
middle term finitely generated. So {tactic}`obtain`ing a presentation of a finitely generated module
over a semiprimary noetherian ring, reading off {name}`Module.Finite` for P₀ over R by
{name}`TauCeti.IsProjectiveCover.finite` applied to
{name}`TauCeti.IsMinimalProjectivePresentation.isProjectiveCover` of h — which makes $`P_0`
noetherian over a noetherian ring — and applying
{name}`TauCeti.IsMinimalProjectivePresentation.finite` applied to h gives a minimal presentation by
finitely generated projectives, which is the form the Auslander-Reiten transpose consumes, its
vanishing criterion asking for a finitely generated left-hand source. A finite-dimensional algebra
is Artinian, hence both semiprimary and noetherian, so a consumer working over one installs
{name}`IsArtinianRing.of_finite` and {name}`IsNoetherianRing.of_finite` and applies these statements
as they stand.

## The shape of the statements

The carriers of the two projective modules are quantified over, together with their module
structures, rather than named. They _could_ be named: the covers produced by
{name}`TauCeti.exists_isProjectiveCover` are submodules of free modules on the underlying set of the
module covered, which is how that theorem states its conclusion. But a submodule carries its own
additive structure rather than the one an {forward_lean}`[AddCommGroup P]` binder builds, and the
cover API is stated over such binders — a covering module has to be an additive group for minimality
to be usable at all — so a statement naming the submodule would force every consumer to pin
instances by hand before applying a single lemma about covers. Quantifying over the structures hands
the consumer exactly the binders the API is written against. The universe is then forced rather than
chosen: the free module on the underlying set of a module in {forward_lean}`Type v` over a ring in
{forward_lean}`Type u` lives in {forward_lean}`Type (max u v)`.

## Main statements

* {forward}`TauCeti.IsProjectiveCover.exists_isMinimalProjectivePresentation`: over a semiprimary
  ring *every projective cover extends to a minimal projective presentation*, by a cover of its
  syzygy.
* {forward}`TauCeti.exists_isMinimalProjectivePresentation`: *every module over a semiprimary ring
  has a minimal projective presentation.*

## References

The Auslander-Reiten transpose $`\operatorname{Tr}` and the translate $`\tau = D \operatorname{Tr}`
are read off a minimal projective presentation of the module, so they are defined at all only where
one exists; that is what the statements here supply, and what makes those constructions
unconditional over a finite-dimensional algebra.

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Section I.2.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Cambridge University Press (2006), Section I.5.
-/

public section

namespace TauCeti

universe u v w

section Semiprimary

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- *Every projective cover extends to a minimal projective presentation*, over a semiprimary
ring. The left-hand source is a projective cover of the syzygy $`\ker p_0`, which exists because a
semiprimary ring covers every module, the syzygy among them, and the left-hand map is that cover
followed by the inclusion of the syzygy, as in
{name}`TauCeti.IsProjectiveCover.isMinimalProjectivePresentation`.

By uniqueness of a minimal projective presentation
({name}`TauCeti.IsMinimalProjectivePresentation.exists_linearEquiv`) the extension is unique up to
isomorphism, so the given cover already determines the whole presentation. -/
theorem IsProjectiveCover.exists_isMinimalProjectivePresentation [IsSemiprimaryRing R]
    {P₀ : Type w} [AddCommGroup P₀] [Module R P₀] {p₀ : P₀ →ₗ[R] M}
    (h₀ : IsProjectiveCover p₀) :
    ∃ (P₁ : Type max u w) (_ : AddCommGroup P₁) (_ : Module R P₁) (p₁ : P₁ →ₗ[R] P₀),
      IsMinimalProjectivePresentation p₁ p₀ := by
  obtain ⟨P₁, h₁⟩ := exists_isProjectiveCover R ↥(LinearMap.ker p₀)
  exact ⟨↥P₁, inferInstance, inferInstance,
    (LinearMap.ker p₀).subtype ∘ₗ (Finsupp.linearCombination R id ∘ₗ P₁.subtype),
    h₀.isMinimalProjectivePresentation h₁⟩

variable (R M) in
/-- *Every module over a semiprimary ring has a minimal projective presentation.*

The middle term is the projective cover of {lean}`M` supplied by
{name}`TauCeti.exists_isProjectiveCover`, and the left-hand source is a projective cover of the
syzygy that cover cuts out. No finiteness is assumed of {lean}`M`: a semiprimary ring is left
perfect, so it covers every module, and the two covers making up a presentation are available for
the same reason. -/
theorem exists_isMinimalProjectivePresentation [IsSemiprimaryRing R] :
    ∃ (P₀ : Type max u v) (_ : AddCommGroup P₀) (_ : Module R P₀) (p₀ : P₀ →ₗ[R] M)
      (P₁ : Type max u v) (_ : AddCommGroup P₁) (_ : Module R P₁) (p₁ : P₁ →ₗ[R] P₀),
      IsMinimalProjectivePresentation p₁ p₀ := by
  obtain ⟨P₀, h₀⟩ := exists_isProjectiveCover R M
  -- The covering module is a submodule, so its additive group structure is pinned by hand here:
  -- read off the submodule, it is not the structure the binders of the cover API build.
  obtain ⟨P₁, _, _, p₁, h⟩ := IsProjectiveCover.exists_isMinimalProjectivePresentation
    (P₀ := ↥P₀) (p₀ := Finsupp.linearCombination R id ∘ₗ P₀.subtype) h₀
  exact ⟨↥P₀, inferInstance, inferInstance, _, P₁, inferInstance, inferInstance, p₁, h⟩

end Semiprimary

end TauCeti
