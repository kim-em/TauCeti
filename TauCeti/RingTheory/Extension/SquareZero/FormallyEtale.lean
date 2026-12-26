/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Lifting
public import TauCeti.RingTheory.Extension.SquareZero.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unique natural lifts of formally étale algebras along square-zero extensions

Unique natural lifts of $`A`-algebra maps $`K \to B` ({name}`AlgHom`) from a formally étale
$`A`-algebra $`K` along square-zero extensions ({name}`TauCeti.SquareZeroExtension`), built
directly on {name}`Algebra.FormallySmooth.liftOfSurjective`,
{name}`Algebra.FormallyUnramified.ext'`, and
{name}`Algebra.FormallyEtale.existsUnique_lift_of_surjective`.

## Main definitions and results

* {forward}`TauCeti.SquareZeroExtension.existsUnique_lift_of_formallyEtale`,
  {forward (full := TauCeti.SquareZeroExtension.liftOfFormallyEtale)}`liftOfFormallyEtale`,
  {forward (full := TauCeti.SquareZeroExtension.π_comp_liftOfFormallyEtale)}`π_comp_liftOfFormallyEtale`,
  {forward (full := TauCeti.SquareZeroExtension.π_liftOfFormallyEtale)}`π_liftOfFormallyEtale`,
  {forward (full := TauCeti.SquareZeroExtension.liftOfFormallyEtale_unique)}`liftOfFormallyEtale_unique`,
  {forward (full := TauCeti.SquareZeroExtension.comp_liftOfFormallyEtale)}`comp_liftOfFormallyEtale`:
  unique natural lifts along a
  {forward_lean (ns := TauCeti.SquareZeroExtension)}`SquareZeroExtension`.
* {forward}`TauCeti.SquareZeroExtension.existsUnique_lift_of_isSeparable`: specialization to a
  separable field extension $`K / F` over a localization $`F` of $`A` (such as
  $`\mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p^{\mathrm{alg}}`).

## References

* grh-lean, https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
  [src/Lib/PadicComparison/HodgeTate/GenericFibre.lean][GenericFibre] (the source's theorem on
  existence and uniqueness of lifts along thickenings, the source's definition of the unique lift,
  the source's lemma on the naturality of the unique lift under maps of thickenings); Apache 2.0,
  Copyright 2026 Anthropic, PBC.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[GenericFibre]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean
-/

public section

noncomputable section

namespace TauCeti.SquareZeroExtension

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]

section CommRing

variable {K : Type*} [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]

/-- Unique lift of {lean}`s : K →ₐ[A] B` along {lean}`E.π : E.Ring →ₐ[A] B` for formally étale
{lean}`K`. -/
theorem existsUnique_lift_of_formallyEtale
    (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_surjective E.π E.π_surjective ⟨2, E.sq_ker_π⟩ s

/-- The unique lift {lean}`K →ₐ[A] E.Ring` of {lean}`s : K →ₐ[A] B` along a square-zero extension
{lean}`E`. -/
def liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) : K →ₐ[A] E.Ring :=
  Algebra.FormallySmooth.liftOfSurjective s E.π E.π_surjective ⟨2, E.sq_ker_π⟩

/-- Composing {lean}`E.liftOfFormallyEtale s` with {lean}`E.π` recovers {lean}`s`. -/
@[simp] theorem π_comp_liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) :
    E.π.comp (E.liftOfFormallyEtale s) = s :=
  AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply s E.π E.π_surjective ⟨2, E.sq_ker_π⟩)

/-- Evaluation of {lean}`E.π` on {lean}`E.liftOfFormallyEtale s x`. -/
@[simp] theorem π_liftOfFormallyEtale (E : SquareZeroExtension A B M) (s : K →ₐ[A] B) (x : K) :
    E.π (E.liftOfFormallyEtale s x) = s x :=
  Algebra.FormallySmooth.liftOfSurjective_apply s E.π E.π_surjective ⟨2, E.sq_ker_π⟩ x

/-- Any {lean}`A`-algebra map {lean}`ρ : K →ₐ[A] E.Ring` lifting {lean}`s` equals
{lean}`E.liftOfFormallyEtale s`. -/
theorem liftOfFormallyEtale_unique (E : SquareZeroExtension A B M)
    {s : K →ₐ[A] B} {ρ : K →ₐ[A] E.Ring} (hρ : E.π.comp ρ = s) :
    ρ = E.liftOfFormallyEtale s :=
  Algebra.FormallyUnramified.ext' (E.π : E.Ring →+* B) ⟨2, E.sq_ker_π⟩ ρ
    (E.liftOfFormallyEtale s) fun z ↦
      (AlgHom.congr_fun hρ z).trans (E.π_liftOfFormallyEtale s z).symm

/-- *Naturality of formally étale lifts.* A commutative square {lean}`(fE, fB)` between square-zero
extensions carries {lean}`E₁.liftOfFormallyEtale s` to {lean}`E₂.liftOfFormallyEtale (fB.comp s)`.
-/
theorem comp_liftOfFormallyEtale {B₂ M₂ : Type*} [CommRing B₂] [Algebra A B₂]
    [AddCommGroup M₂] [Module B₂ M₂] (E₁ : SquareZeroExtension A B M)
    (E₂ : SquareZeroExtension A B₂ M₂) (fE : E₁.Ring →ₐ[A] E₂.Ring) (fB : B →ₐ[A] B₂)
    (hsq : E₂.π.comp fE = fB.comp E₁.π) (s : K →ₐ[A] B) :
    fE.comp (E₁.liftOfFormallyEtale s) = E₂.liftOfFormallyEtale (fB.comp s) :=
  E₂.liftOfFormallyEtale_unique <| by
    rw [← AlgHom.comp_assoc, hsq, AlgHom.comp_assoc, E₁.π_comp_liftOfFormallyEtale]

end CommRing

/-- Specialization to a separable field extension $`K / F` where {lean}`F` is a localization of
{lean}`A` (for example $`\mathbb{Z}_p \to \mathbb{Q}_p \to \mathbb{Q}_p^{\mathrm{alg}}`): every
{lean}`s : K →ₐ[A] B` lifts uniquely along {lean}`E.π`. -/
theorem existsUnique_lift_of_isSeparable {F K : Type*} [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K] {S : Submonoid A}
    [IsLocalization S F] [Algebra.IsSeparable F K] (E : SquareZeroExtension A B M)
    (s : K →ₐ[A] B) : ∃! ρ : K →ₐ[A] E.Ring, E.π.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_isSeparable (F := F) (S := S)
    E.π E.π_surjective ⟨2, E.sq_ker_π⟩ s

end TauCeti.SquareZeroExtension
