/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The inclusion of a subrepresentation as a morphism of {name}`Rep` over $`k` and $`G`

The inclusion {name}`Subrepresentation.subtype` of a subrepresentation $`W` of $`\rho` is an
intertwining map, so {name}`Rep.ofHom` applied to {name}`Subrepresentation.subtype` of $`W` is a
morphism of {name}`Rep` over $`k` and $`G` into {name}`Rep.of` applied to $`\rho`. This file
records how the categorical properties of that morphism read off $`W`: it is always a monomorphism,
it is zero exactly when $`W = \bot`, and it is an isomorphism exactly when $`W = \top`. These are
the facts through which simplicity of an object of {name}`Rep` over $`k` and $`G` or of
{name (scope := "Mathlib.RepresentationTheory.FDRep")}`FDRep`
over $`k` and $`G` is compared with irreducibility of the representation it carries. It also
identifies the underlying functions of Mathlib's inclusion {name}`Rep.subtype` and projection
{name}`Rep.mkQ` for an invariant submodule with {name}`Submodule.subtype` and {name}`Submodule.mkQ`.

## Main results

* {forward}`Subrepresentation.mono_ofHom_subtype`: the inclusion of a subrepresentation is a
  monomorphism.
* {forward}`Subrepresentation.ofHom_subtype_eq_zero_iff`: the inclusion is zero exactly when the
  subrepresentation is $`\bot`.
* {forward}`Subrepresentation.isIso_ofHom_subtype_iff`: the inclusion is an isomorphism exactly when
  the subrepresentation is $`\top`.
* {forward}`Rep.coe_subtype_hom`, {forward}`Rep.coe_mkQ_hom`: the inclusion of and projection onto
  the quotient by an invariant submodule are {name}`Submodule.subtype` and {name}`Submodule.mkQ` as
  functions.

## Implementation notes

Although {name}`Rep` over $`k` and $`G` is defined over a {forward_lean}`Semiring k`, forming
{name}`Rep.of` applied to {name}`Subrepresentation.toRepresentation` of $`W` requires the carrier
(the type of {name}`Subrepresentation.toSubmodule` of $`W`) to carry an {name}`AddCommGroup`
instance. For submodules over a general semiring, subsets need not be closed under negation
(e.g. $`\mathbb{N} \subseteq \mathbb{Z}` as an $`\mathbb{N}`-submodule), so
{name}`Submodule.addCommGroup` and these inclusion morphisms require {forward_lean}`[Ring k]`.
-/

public section

open CategoryTheory

universe u v w

namespace Subrepresentation

variable {k : Type u} {G : Type v} [Ring k] [Monoid G] {V : Type w} [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} (W : Subrepresentation ρ)

/-- The inclusion of a subrepresentation is a monomorphism of {lean}`Rep k G`. -/
instance mono_ofHom_subtype : Mono (Rep.ofHom W.subtype) :=
  (Rep.mono_iff_injective _).mpr W.subtype_injective

/-- The inclusion of a subrepresentation is the zero morphism of {lean}`Rep k G` exactly when the
subrepresentation is $`\bot`. -/
@[simp]
theorem ofHom_subtype_eq_zero_iff : Rep.ofHom W.subtype = 0 ↔ W = ⊥ := by
  rw [Rep.hom_ext_iff, Rep.hom_ofHom, Rep.zero_hom, W.subtype_eq_zero_iff]

/-- The inclusion of a subrepresentation is an isomorphism of {lean}`Rep k G` exactly when the
subrepresentation is $`\top`. -/
theorem isIso_ofHom_subtype_iff : IsIso (Rep.ofHom W.subtype) ↔ W = ⊤ := by
  rw [isIso_iff_mono_and_epi, Rep.epi_iff_surjective, Rep.hom_ofHom, W.subtype_surjective_iff]
  exact and_iff_right inferInstance

end Subrepresentation

namespace Rep

variable {k : Type u} {G : Type v} [Ring k] [Monoid G] (A : Rep k G) (W : Submodule k A)
  (le_comap : ∀ g, W ≤ W.comap (A.ρ g))

/-- The inclusion {name}`Rep.subtype` of an invariant submodule is {name}`Submodule.subtype` as a
function. -/
@[simp]
theorem coe_subtype_hom : ⇑(Rep.subtype A W le_comap).hom = W.subtype := rfl

/-- The projection {name}`Rep.mkQ` onto the quotient by an invariant submodule is
{name}`Submodule.mkQ` as a function. -/
@[simp]
theorem coe_mkQ_hom : ⇑(Rep.mkQ A W le_comap).hom = W.mkQ := rfl

end Rep

