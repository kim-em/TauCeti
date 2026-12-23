/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.SmashPow
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Module
public import TauCeti.CategoryTheory.Monoidal.Mod.Closed
public import TauCeti.CategoryTheory.Monoidal.Mod.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere symmetric sequence and symmetric spectra

The sphere sequence $`n \mapsto S^n = (S^1)^{\land n}`, with the coordinate-permutation actions of
$`\Sigma_n` and the block-concatenation maps $`S^p \land S^q \to S^{p+q}`, is a braided monoidal
functor out of the finite-bijection groupoid
({forward_lean (ns := TauCeti.SymmetricSequence)}`PointedSSet.smashPowFunctor PointedSSet.circle`).
Regarded as a symmetric sequence, it is the monoid
{forward_lean (ns := TauCeti.SymmetricSequence)}`SymmetricSequence.smashPow PointedSSet.circle` of
smash powers of the circle, and so a commutative monoid for the Day convolution product: its
multiplication $`S \otimes S \longrightarrow S` is induced by block concatenation of sphere
coordinates
({name (full := TauCeti.SymmetricSequence.smashPow_mul_app_smashMk)}`SymmetricSequence.smashPow_mul_app_smashMk`)
and its unit by $`S^0 \cong S^0`. Following Hovey, Shipley and Smith, a symmetric spectrum is a
module over this commutative monoid.

Unwinding the universal property of the Day convolution, a symmetric spectrum $`X` amounts to a
symmetric sequence of pointed simplicial sets $`X_n` with based
$`\Sigma_p \times \Sigma_q`-equivariant structure maps $`S^p \land X_q \to X_{p+q}`, compatible with
the unit $`S^0 \cong S^0` and with block concatenation of spheres. These iterated structure maps and
their laws are developed in {module}`TauCeti.CategoryTheory.Monoidal.DayConvolution.Module`, through
the generic {name}`CategoryTheory.Mod.dayStructureMap` API.

As the sphere monoid is commutative and Day convolution is closed, symmetric spectra have internal
function spectra $`\operatorname{Hom}_S(X, Y)`, given by
{forward_lean (ns := TauCeti)}`(CategoryTheory.Mod.internalHom (X : SymmetricSpectrum)).obj Y`: the
equalizer of the two maps
$`\operatorname{Hom}(X, Y) \rightrightarrows \operatorname{Hom}(S \otimes X, Y)` of internal homs of
symmetric sequences given by the actions on $`X` and on $`Y`, with the sphere acting through $`X`.
Spectrum maps $`X \otimes K \longrightarrow Y` out of the Day convolution of $`X` with a symmetric
sequence $`K` are the maps of symmetric sequences $`K \longrightarrow \operatorname{Hom}_S(X, Y)`
({name (full := CategoryTheory.Mod.ihomAdjunction)}`Mod.ihomAdjunction`).

The commutative sphere action also gives a native sphere bimodule via
{name}`CategoryTheory.Mod.toBimod`: the right action is obtained by swapping the sphere and
spectrum factors before applying the left action. This adapter is fully faithful.

Through this adapter, symmetric spectra carry the smash product $`X \land Y`, the balanced tensor
product over the sphere: the coequalizer of the two actions of $`S` on the Day convolution
$`X \otimes Y`, with $`S` acting through $`X`. This is the generic monoidal structure
{name}`CategoryTheory.Mod.monoidalCategory` on modules over a commutative monoid object, with
quotient map {name}`CategoryTheory.Mod.tensorπ` $`: X \otimes Y \longrightarrow X \land Y`. Its unit
is the sphere spectrum
{forward_lean (ns := TauCeti)}`CategoryTheory.Mod.regular SymmetricSequence.sphere`. As symmetric
sequences form a symmetric monoidal category, the smash product is symmetric monoidal
({name}`CategoryTheory.Mod.symmetricCategory`), with the twist $`X \land Y \cong Y \land X` induced
by the symmetry of the Day convolution; commutative monoids for it are commutative symmetric ring
spectra. This is the point-set smash product; deriving it requires a model structure. It is monoidal
closed: {name (full := CategoryTheory.Mod.internalHomAdjunction)}`Mod.internalHomAdjunction` applied
to $`X` identifies spectrum maps $`X \land Y \longrightarrow Z` with spectrum maps
$`Y \longrightarrow \operatorname{Hom}_S(X, Z)`. Its counit evaluates function spectra on
representatives of the balanced smash product.

## Main definitions

* {forward (full := TauCeti.SymmetricSequence.sphere)}`SymmetricSequence.sphere`: the sphere
  symmetric sequence. Its commutative monoid structure is the instance
  {name (full := CategoryTheory.MonoidalCategory.DayFunctor.monObj)}`DayFunctor.monObj`, with
  commutativity
  {name (full := CategoryTheory.MonoidalCategory.DayFunctor.isCommMonObj)}`DayFunctor.isCommMonObj`.
* {forward (full := TauCeti.SymmetricSpectrum)}`SymmetricSpectrum`: symmetric spectra of pointed
  simplicial sets, the modules over
  {forward (full := TauCeti.SymmetricSequence.sphere)}`SymmetricSequence.sphere`.

## References

* M. Hovey, B. Shipley and J. Smith, _Symmetric spectra_, J. Amer. Math. Soc. 13 (2000),
  Sections 1 and 2.
* S. Schwede, _Symmetric spectra_, book project, Chapter I.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

open scoped DayFunctor

/-- The sphere symmetric sequence $`n \mapsto S^n = (S^1)^{\land n}`, with the
coordinate-permutation actions. Block concatenation $`S^p \land S^q \to S^{p+q}` and
$`S^0 \cong S^0` make it a commutative monoid for the Day convolution product, through the instances
{name}`DayFunctor.monObj` and {name}`DayFunctor.isCommMonObj`. -/
-- An abbreviation, so that the instances for lax braided functors apply to it.
noncomputable abbrev SymmetricSequence.sphere : SymmetricSequence.{0} :=
  smashPow PointedSSet.circle

/- The sphere symmetric sequence is a commutative monoid for the Day convolution product. -/
noncomputable example : IsCommMonObj SymmetricSequence.sphere := inferInstance

/-- Symmetric spectra of pointed simplicial sets: the modules over the commutative monoid
{name}`SymmetricSequence.sphere` of symmetric sequences. A symmetric spectrum is a symmetric
sequence $`X` with an action $`S \otimes X \longrightarrow X` for the Day convolution product,
satisfying the unit and associativity laws. -/
abbrev SymmetricSpectrum := Mod SymmetricSequence.{0} SymmetricSequence.sphere

/- The function spectrum `Hom_S(X, Y)` of symmetric spectra, through `Mod.internalHom`. -/
noncomputable example (X Y : SymmetricSpectrum) : SymmetricSpectrum := (Mod.internalHom X).obj Y

/- Spectrum maps `X ⊗ K ⟶ Y` are the maps of symmetric sequences `K ⟶ Hom_S(X, Y)`. -/
noncomputable example (X : SymmetricSpectrum) : Mod.tensorLeft X ⊣ Mod.ihom X :=
  Mod.ihomAdjunction X

/- Symmetric spectra form a monoidal category under the smash product over the sphere. Day
convolution of symmetric sequences preserves colimits on both sides, so the balanced coequalizer
exists and is preserved by smashing. -/
noncomputable example : MonoidalCategory SymmetricSpectrum := inferInstance

/- Function spectra are right adjoint to smashing with a spectrum. -/
noncomputable example (X : SymmetricSpectrum) : tensorLeft X ⊣ Mod.internalHom X :=
  Mod.internalHomAdjunction X

/- The point-set smash and function spectra give the native closed structure. -/
noncomputable example : MonoidalClosed SymmetricSpectrum := inferInstance

/- The unit of the smash product is the sphere spectrum. -/
example : 𝟙_ SymmetricSpectrum = Mod.regular SymmetricSequence.sphere := rfl

/- The smash product of symmetric spectra is symmetric monoidal. -/
noncomputable example : SymmetricCategory SymmetricSpectrum := inferInstance

/- The native bimodule adapter applies to the actual sphere-module carrier. -/
noncomputable example :
    (Mod.toBimod (C := SymmetricSequence.{0}) (A := SymmetricSequence.sphere)).FullyFaithful :=
  Mod.fullyFaithfulToBimod

end TauCeti
