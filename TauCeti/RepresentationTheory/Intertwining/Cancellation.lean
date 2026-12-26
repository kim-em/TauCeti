/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RingTheory.KrullSchmidt.Cancellation
import scripts.DocRoles

set_option doc.verso true

/-!
# Cancelling a common summand from an equivalence of representations

Let $`\rho`, $`\sigma` and $`\tau` be representations of a monoid $`G` over a commutative ring $`k`,
with $`\tau` on a $`k`-module of finite length, for instance a finite-dimensional vector space. If
$`\tau \oplus \rho` and $`\tau \oplus \sigma` are equivalent, then so are $`\rho` and $`\sigma`
({forward}`Representation.nonempty_prod_equiv_prod_iff`). No finiteness is needed of $`\rho` and
$`\sigma`.

This is Krull–Schmidt cancellation for the $`k[G]`-modules of the representations
({name}`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength`), read through the
identification of equivalences of representations with isomorphisms of their modules
({name}`TauCeti.Representation.nonempty_equiv_iff`): the module of $`\tau` has finite length over
$`k[G]` because it has finite length over $`k`.

The main use is with $`\tau` the trivial representation on the line $`k`: an isomorphism of the
eight-dimensional octonion representations of two homomorphisms into $`G_2`, each the trivial line
plus a seven-dimensional representation, gives an isomorphism of the seven-dimensional ones.

## Main results

* {forward}`Representation.nonempty_prod_equiv_prod_iff`: $`\tau \oplus \rho` and
  $`\tau \oplus \sigma` are equivalent exactly when $`\rho` and $`\sigma` are.
-/

public section

namespace Representation

variable {k G U V W : Type*} [CommRing k] [Monoid G] [AddCommGroup U] [Module k U]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- *Cancellation of a common summand of finite length.* If {lean}`τ` is a representation on a
Noetherian and Artinian {lean}`k`-module, for instance a finite-dimensional vector space, then
$`\tau \oplus \rho` and $`\tau \oplus \sigma` are equivalent exactly when {lean}`ρ` and {lean}`σ`
are. No finiteness is assumed of {lean}`ρ` and {lean}`σ`. -/
theorem nonempty_prod_equiv_prod_iff [IsNoetherian k U] [IsArtinian k U]
    (τ : Representation k G U) :
    Nonempty ((τ.prod ρ).Equiv (τ.prod σ)) ↔ Nonempty (ρ.Equiv σ) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => ⟨(Equiv.refl τ).prodCongr e⟩⟩
  obtain ⟨e⟩ := TauCeti.Representation.nonempty_equiv_iff.1 h
  refine TauCeti.Representation.nonempty_equiv_iff.2 <|
    TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength (P := τ.asModule)
      (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩) ⟨?_⟩
  exact (LinearEquiv.prodComm _ _ _).trans <| (τ.prodAsModuleEquiv ρ).symm.trans <|
    e.trans <| (τ.prodAsModuleEquiv σ).trans (LinearEquiv.prodComm _ _ _)

end Representation
