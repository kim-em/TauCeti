/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine.Basic
public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
import TauCeti.RingTheory.Algebraic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of the normalized projective line over its charts

Let $`R` be a Noetherian domain with fraction field $`K`, let $`B` be a field containing $`K`, and
let $`u \in B` be transcendental over $`R`. The normalization
$`\operatorname{projectiveLineNormalization}(R, u)` of $`\mathbb{P}^1_R` in $`B` is glued from the
spectra of the integral closures $`A_0` of $`R[u]` and $`A_\infty` of $`R[u^{-1}]` in $`B`. Its
normalization map to $`\mathbb{P}^1_R` is finite exactly when $`A_0` is a finite $`R[u]`-module and
$`A_\infty` is a finite $`R[u^{-1}]`-module. This file proves both finiteness statements in the two
classical cases:

* $`R` is Japanese and $`B` is a finite (or just finitely generated) extension of
  $`K(u) = K\langle u \rangle`, with no separability assumed. Nagata domains, in particular
  excellent ones such as $`\mathbb{Z}`, rings of integers of number fields and their localizations,
  are Noetherian and Japanese; so are fields.
* $`R` is integrally closed and $`B` is a finite separable extension of $`K(u)`.

For a one-variable function field $`B = F` over $`K` and a transcendental $`u = t \in F`, this is
the finiteness of the normalization map of the model $`X_{F,t}` over $`\operatorname{Spec} R`, the
input from which its properness over $`\operatorname{Spec} R` follows. The chart at infinity reduces
to the finite chart for $`u^{-1}`, which is transcendental as well and generates the same field
$`K(u^{-1}) = K(u)`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_finiteChart_of_isJapanese`
  and
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_infinityChart_of_isJapanese`:
  over a Noetherian Japanese domain, $`A_0` is finite over $`R[u]` and $`A_\infty` over
  $`R[u^{-1}]`.
* {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_finiteChart_of_isSeparable`
  and
  {forward}`TauCeti.AlgebraicGeometry.projectiveLineNormalization.finite_infinityChart_of_isSeparable`:
  the same over a Noetherian integrally closed domain when $`B / K(u)` is finite separable.

## References

* The Stacks Project, Section 29.54 (0BAK), in particular Lemma 29.54.14 (0AVK): finiteness of
  normalization over a Nagata base.
* The Stacks Project, Lemma 10.161.8 (032L): the integral closure of a Noetherian normal domain in
  a finite separable extension of its fraction field is finite.
-/

public section

open scoped _root_.IntermediateField
open _root_.TauCeti.IntermediateField.algebraAdjoinAdjoin
open Algebra

namespace TauCeti.AlgebraicGeometry.projectiveLineNormalization

universe u v

variable {R : Type u} {B : Type u} [CommRing R] [Field B] [Algebra R B] (K : Type v) [Field K]
  [Algebra K B] {u : Bˣ} [IsDomain R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K]
  [IsScalarTower R K B]

/-- *The normalization of $`\mathbb{P}^1_R` is finite over the finite chart* when {lean}`R` is a
Noetherian Japanese domain (for instance a Nagata domain) with fraction field {lean}`K`, {lean}`u`
is transcendental over {lean}`R` and {lean}`B` is finitely generated over $`K(u)`: the chart ring
$`A_0` is a finite $`R[u]`-module. -/
theorem finite_finiteChart_of_isJapanese [Ring.IsJapanese R] (hu : Transcendental R (u : B))
    [EssFiniteType K⟮(u : B)⟯ B] : Module.Finite (adjoin R {(u : B)}) (finiteChart R u) :=
  IsIntegralClosure.finite_adjoin_of_isJapanese K hu B _

/-- *The normalization of $`\mathbb{P}^1_R` is finite over the chart at infinity* when {lean}`R` is
a Noetherian Japanese domain (for instance a Nagata domain) with fraction field {lean}`K`, {lean}`u`
is transcendental over {lean}`R` and {lean}`B` is finitely generated over $`K(u)`: the chart ring
$`A_\infty` is a finite $`R[u^{-1}]`-module. -/
theorem finite_infinityChart_of_isJapanese [Ring.IsJapanese R] (hu : Transcendental R (u : B))
    [EssFiniteType K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {((u⁻¹ : Bˣ) : B)}) (infinityChart R u) :=
  -- `K⟮u⁻¹⟯ = K⟮u⟯` by `TauCeti.IntermediateField.adjoin_simple_inv`.
  have h : K⟮((u⁻¹ : Bˣ) : B)⟯ = K⟮(u : B)⟯ := by simp
  have : EssFiniteType K⟮((u⁻¹ : Bˣ) : B)⟯ B := h ▸ ‹_›
  IsIntegralClosure.finite_adjoin_of_isJapanese K (by simpa using hu.inv) B _

/-- *The normalization of $`\mathbb{P}^1_R` is finite over the finite chart* when {lean}`R` is a
Noetherian integrally closed domain with fraction field {lean}`K`, {lean}`u` is transcendental over
{lean}`R` and {lean}`B` is a finite separable extension of $`K(u)`: the chart ring $`A_0` is a
finite $`R[u]`-module. -/
theorem finite_finiteChart_of_isSeparable [IsIntegrallyClosed R] (hu : Transcendental R (u : B))
    [FiniteDimensional K⟮(u : B)⟯ B] [Algebra.IsSeparable K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {(u : B)}) (finiteChart R u) :=
  IsIntegralClosure.finite_adjoin_of_isSeparable K hu B _

/-- *The normalization of $`\mathbb{P}^1_R` is finite over the chart at infinity* when {lean}`R` is
a Noetherian integrally closed domain with fraction field {lean}`K`, {lean}`u` is transcendental
over {lean}`R` and {lean}`B` is a finite separable extension of $`K(u)`: the chart ring $`A_\infty`
is a finite $`R[u^{-1}]`-module. -/
theorem finite_infinityChart_of_isSeparable [IsIntegrallyClosed R]
    (hu : Transcendental R (u : B)) [FiniteDimensional K⟮(u : B)⟯ B]
    [Algebra.IsSeparable K⟮(u : B)⟯ B] :
    Module.Finite (adjoin R {((u⁻¹ : Bˣ) : B)}) (infinityChart R u) :=
  -- `K⟮u⁻¹⟯ = K⟮u⟯` by `TauCeti.IntermediateField.adjoin_simple_inv`.
  have h : K⟮((u⁻¹ : Bˣ) : B)⟯ = K⟮(u : B)⟯ := by simp
  have : FiniteDimensional K⟮((u⁻¹ : Bˣ) : B)⟯ B := h ▸ ‹_›
  have : Algebra.IsSeparable K⟮((u⁻¹ : Bˣ) : B)⟯ B := h ▸ ‹_›
  IsIntegralClosure.finite_adjoin_of_isSeparable K (by simpa using hu.inv) B _

end TauCeti.AlgebraicGeometry.projectiveLineNormalization
