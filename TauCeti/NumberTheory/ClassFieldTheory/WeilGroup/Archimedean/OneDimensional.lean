/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Character
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The one-dimensional representations of the archimedean Weil groups

The irreducible finite-dimensional complex representations of $`W_{\mathbb{C}} = \mathbb{C}^x` are
one-dimensional, and a continuous one-dimensional representation of $`W_{\mathbb{C}}` is
multiplication by a character $`z \mapsto |z|^s \cdot (z / |z|)^k`
({forward_lean}`TauCeti.complexUnitsCharacter s k`). The one-dimensional continuous representations
of $`W_{\mathbb{R}}` are multiplication by the characters through the norm,
{forward_lean}`TauCeti.ClassFieldTheory.WeilGroupReal.character s ε`. This is the one-dimensional
half of the classification of the irreducible continuous representations of the archimedean Weil
groups; the irreducible representations of $`W_{\mathbb{R}}` of dimension two are the inductions of
characters of $`\mathbb{C}^x`.

The representations are continuous representations {name}`TauCeti.ContinuousRep` on a space with its
module topology; on a line, $`\rho w` is multiplication by its determinant
({name}`LinearMap.apply_eq_det_smul_of_finrank_eq_one`), so $`W` acts by the determinant character
{name (full := TauCeti.ContinuousRep.det)}`ContinuousRep.det`, which is continuous. Both statements
are also given for parameters monoid homomorphisms from $`G` to $`\mathrm{GL}_n(\mathbb{C})` with
$`n` a singleton index type, which are then the scalar matrices of a character.

## Main results

* {forward}`TauCeti.ClassFieldTheory.WeilGroupComplex.exists_eq_complexUnitsCharacter_smul`: a
  continuous one-dimensional representation of $`W_{\mathbb{C}}` is multiplication by
  {forward_lean (ns := TauCeti.ClassFieldTheory.WeilGroupComplex)}`complexUnitsCharacter s k`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupComplex.exists_eq_complexUnitsCharacter_smul_of_isIrreducible`:
  the same for every continuous irreducible finite-dimensional representation of $`W_{\mathbb{C}}`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.exists_eq_character_smul`: a continuous
  one-dimensional representation of $`W_{\mathbb{R}}` is multiplication by
  {forward_lean (ns := TauCeti.ClassFieldTheory.WeilGroupReal)}`character s ε`.
* {forward}`TauCeti.ClassFieldTheory.WeilGroupComplex.exists_eq_scalar_complexUnitsCharacter`,
  {forward}`TauCeti.ClassFieldTheory.WeilGroupReal.exists_eq_scalar_character`: the same for
  continuous one-dimensional parameters.

## References

* A. W. Knapp, _Local Langlands correspondence: the archimedean case_, §3, pp.401–403.
-/

public section

open Matrix Module

namespace TauCeti.ClassFieldTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsModuleTopology ℂ V]

namespace WeilGroupComplex

/-- *The continuous one-dimensional representations of $`W_{\mathbb{C}}`*: $`\mathbb{C}^x` acts by a
character $`z \mapsto |z|^s \cdot (z / |z|)^k`. -/
theorem exists_eq_complexUnitsCharacter_smul (ρ : ContinuousRep WeilGroupComplex ℂ V)
    (h : finrank ℂ V = 1) :
    ∃ (s : ℂ) (k : ℤ), ∀ z v, ρ z v = (complexUnitsCharacter s k z : ℂ) • v := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ h
  obtain ⟨s, k, hsk⟩ := exists_eq_complexUnitsCharacter ρ.continuousDet
  refine ⟨s, k, fun z v ↦ ?_⟩
  have hz : ρ.continuousDet z = complexUnitsCharacter s k z := DFunLike.congr_fun hsk z
  rw [LinearMap.apply_eq_det_smul_of_finrank_eq_one h, ← ρ.coe_det_apply_eq_linearMap_det,
    ← ContinuousRep.coe_continuousDet, hz]

/-- *The continuous irreducible finite-dimensional representations of $`W_{\mathbb{C}}`* are
one-dimensional, and $`\mathbb{C}^x` acts on them by a character
$`z \mapsto |z|^s \cdot (z / |z|)^k`. -/
theorem exists_eq_complexUnitsCharacter_smul_of_isIrreducible [FiniteDimensional ℂ V]
    (ρ : ContinuousRep WeilGroupComplex ℂ V) [ρ.toRepresentation.IsIrreducible] :
    finrank ℂ V = 1 ∧ ∃ (s : ℂ) (k : ℤ), ∀ z v, ρ z v = (complexUnitsCharacter s k z : ℂ) • v :=
  have h := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ.toRepresentation
  ⟨h, exists_eq_complexUnitsCharacter_smul ρ h⟩

/-- *The continuous one-dimensional parameters of $`W_{\mathbb{C}}`* are the scalar matrices of the
characters $`z \mapsto |z|^s \cdot (z / |z|)^k`. -/
theorem exists_eq_scalar_complexUnitsCharacter {n : Type*} [Fintype n] [DecidableEq n] [Unique n]
    (r : WeilGroupComplex →* GL n ℂ) (hr : Continuous r) :
    ∃ (s : ℂ) (k : ℤ), ∀ z, r z = GeneralLinearGroup.scalar n (complexUnitsCharacter s k z) := by
  obtain ⟨s, k, hsk⟩ := exists_eq_complexUnitsCharacter
    ⟨GeneralLinearGroup.det.comp r, GeneralLinearGroup.continuous_det.comp hr⟩
  refine ⟨s, k, fun z ↦ ?_⟩
  have hz : (r z).det = complexUnitsCharacter s k z := DFunLike.congr_fun hsk z
  rw [GeneralLinearGroup.eq_scalar_det (r z), hz]

end WeilGroupComplex

namespace WeilGroupReal

/-- *The continuous one-dimensional representations of $`W_{\mathbb{R}}`*: $`W_{\mathbb{R}}` acts by
a character through the norm, {forward_lean}`character s ε`, which is $`|z|^{2 \cdot s}` on
$`z \in \mathbb{C}^x` and $`(-1)^{\varepsilon}` at {name}`j`. -/
theorem exists_eq_character_smul (ρ : ContinuousRep WeilGroupReal ℂ V) (h : finrank ℂ V = 1) :
    ∃ (s : ℂ) (ε : ZMod 2), ∀ w v, ρ w v = (character s ε w : ℂ) • v := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ h
  obtain ⟨s, ε, hsε⟩ := exists_eq_character ρ.continuousDet
  refine ⟨s, ε, fun w v ↦ ?_⟩
  have hw : ρ.continuousDet w = character s ε w := DFunLike.congr_fun hsε w
  rw [LinearMap.apply_eq_det_smul_of_finrank_eq_one h, ← ρ.coe_det_apply_eq_linearMap_det,
    ← ContinuousRep.coe_continuousDet, hw]

/-- *The continuous one-dimensional parameters of $`W_{\mathbb{R}}`* are the scalar matrices of the
characters {forward_lean}`character s ε` through the norm. -/
theorem exists_eq_scalar_character {n : Type*} [Fintype n] [DecidableEq n] [Unique n]
    (r : WeilGroupReal →* GL n ℂ) (hr : Continuous r) :
    ∃ (s : ℂ) (ε : ZMod 2), ∀ w, r w = GeneralLinearGroup.scalar n (character s ε w) := by
  obtain ⟨s, ε, hsε⟩ := exists_eq_character
    ⟨GeneralLinearGroup.det.comp r, GeneralLinearGroup.continuous_det.comp hr⟩
  refine ⟨s, ε, fun w ↦ ?_⟩
  have hw : (r w).det = character s ε w := DFunLike.congr_fun hsε w
  rw [GeneralLinearGroup.eq_scalar_det (r w), hw]

end WeilGroupReal

end TauCeti.ClassFieldTheory
