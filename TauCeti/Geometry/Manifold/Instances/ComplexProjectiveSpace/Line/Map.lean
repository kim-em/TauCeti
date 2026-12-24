/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

import TauCeti.Geometry.Manifold.Projectivization.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The line of an injective linear map

A line of $`CP^{n+1}`, parametrized by the Riemann sphere, is the map $`[x] \mapsto [A x]` of an
injective linear map $`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`, read through the identifications
{name}`OnePoint.equivProjectivization` of the Riemann sphere with $`\mathbb{P}(\mathbb{C}^2)` and
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of $`CP^{n+1}` with
$`\mathbb{P}(\mathbb{C}^{n+2})`. The results on lines elsewhere take such a map as a sphere $`u`
together with the identity $`\forall x`,
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` $`(n + 1)` applied to $`u(x)`
equals {name}`Projectivization.map` $`A` $`hA` applied to $`x`, as in
{name (scope := "TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere")}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`.
This file constructs the sphere of a given $`A`, {forward}`TauCeti.ComplexProjectiveSpace.line` of
$`A` and $`hA`, so that these results can be applied to every injective $`A`, and records that it is
holomorphic and injective.

## Main definitions

* {forward}`TauCeti.ComplexProjectiveSpace.line`: the line $`[x] \mapsto [A x]` of an injective
  linear map $`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`, as a continuous map from the Riemann sphere
  to $`CP^{n+1}`.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_line`: read in
  $`\mathbb{P}(\mathbb{C}^{n+2})`, the line of $`A` is the map {name}`Projectivization.map` of $`A`.
* {forward}`TauCeti.ComplexProjectiveSpace.mdifferentiable_line`: the line is holomorphic.
* {forward}`TauCeti.ComplexProjectiveSpace.line_injective`: the line is injective.
* {forward}`TauCeti.ComplexProjectiveSpace.mem_range_line_iff`: the points of the line of $`A` are
  the lines of $`\mathbb{C}^{n+2}` in the plane {name}`LinearMap.range` of $`A`; so two lines have
  the same points exactly when their planes agree
  ({forward}`TauCeti.ComplexProjectiveSpace.range_line_eq_range_line_iff`).
* {forward}`TauCeti.ComplexProjectiveSpace.line_apply_smul`: reparametrizing the line of $`A` by a
  Möbius transformation $`g` gives the line of $`A \circ g`.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the lines of
  projective space).
-/

public section

open Function Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ}

/-- *The line of an injective linear map* $`A : \mathbb{C}^2 \to \mathbb{C}^{n+2}`: the map
$`[x] \mapsto [A x]` from the Riemann sphere to $`CP^{n+1}`, read through the identifications
{name}`OnePoint.equivProjectivization` of the Riemann sphere with {lean}`ℙ ℂ (Fin 2 → ℂ)` and
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of $`CP^{n+1}` with
{lean}`ℙ ℂ (Fin (n + 2) → ℂ)`. -/
noncomputable def line (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A) :
    C(OnePoint ℂ, ComplexProjectiveSpace (n + 1)) where
  toFun x := (homeomorphProjectivization (n + 1)).symm
    (Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
  continuous_toFun := (homeomorphProjectivization (n + 1)).symm.continuous.comp
    ((Projectivization.continuous_map hA A.continuous_of_finiteDimensional).comp
      OnePoint.continuous_equivProjectivization)

/-- *The line of {lean}`A` is the map of projective spaces induced by {lean}`A`*, read in
{lean}`ℙ ℂ (Fin (n + 2) → ℂ)`. This is the form in which the results on lines take a line. -/
@[simp]
theorem homeomorphProjectivization_line (hA : Injective A) (x : OnePoint ℂ) :
    homeomorphProjectivization (n + 1) (line A hA x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  simp [line]

/-- The line of {lean}`A` at {lean}`x` is the point of $`CP^{n+1}` corresponding to $`[A x]`. -/
theorem line_apply (hA : Injective A) (x : OnePoint ℂ) :
    line A hA x = (homeomorphProjectivization (n + 1)).symm
      (Projectivization.map A hA (OnePoint.equivProjectivization ℂ x)) :=
  (rfl)

/-- *The line of an injective linear map is holomorphic*, of every order {lean}`r`, including the
analytic order $`\omega`. -/
theorem contMDiff_line (hA : Injective A) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r (line A hA) :=
  (contMDiff_homeomorphProjectivization_symm r).comp
    ((Projectivization.contMDiff_map (m := 1) A hA r).comp
      (OnePoint.contMDiff_equivProjectivization.of_le le_top))

/-- *The line of an injective linear map is holomorphic.* -/
theorem mdifferentiable_line (hA : Injective A) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (line A hA) :=
  (contMDiff_line hA 1).mdifferentiable one_ne_zero

/-- *The line of an injective linear map is injective.* -/
theorem line_injective (hA : Injective A) : Injective (line A hA) :=
  (homeomorphProjectivization (n + 1)).symm.injective.comp
    ((Projectivization.map_injective A hA).comp (OnePoint.equivProjectivization ℂ).injective)

/-- *The points of a line.* A point {lean}`p` of $`CP^{n+1}` lies on the line of {lean}`A` exactly
when it is a line of the plane {lean}`range A` of $`\mathbb{C}^{n+2}`. -/
theorem mem_range_line_iff (hA : Injective A) (p : ComplexProjectiveSpace (n + 1)) :
    p ∈ range (line A hA) ↔
      (homeomorphProjectivization (n + 1) p).submodule ≤ LinearMap.range A := by
  rw [← Projectivization.mem_range_map_iff hA]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (homeomorphProjectivization_line hA x).symm⟩
  refine ⟨(OnePoint.equivProjectivization ℂ).symm q,
    (homeomorphProjectivization (n + 1)).injective ?_⟩
  rw [homeomorphProjectivization_line, Equiv.apply_symm_apply, hq]

/-- *Reparametrizing a line by a Möbius transformation gives a line.* Precomposing the line of
{lean}`A` with $`g \in \operatorname{GL}(2, \mathbb{C})` acting on the Riemann sphere gives the line
of $`A \circ g`. -/
theorem line_apply_smul (hA : Injective A) (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) :
    line A hA (g • x) = line (A ∘ₗ Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℂ))
      (hA.comp (Matrix.mulVec_injective_of_isUnit (Units.isUnit g))) x := by
  apply (homeomorphProjectivization (n + 1)).injective
  rw [homeomorphProjectivization_line, homeomorphProjectivization_line,
    OnePoint.equivProjectivization_smul]
  generalize OnePoint.equivProjectivization ℂ x = q
  induction q using Projectivization.ind with | h v hv => ?_
  simp [Projectivization.map_mk]

/-- *Two lines have the same points exactly when their planes agree.* -/
theorem range_line_eq_range_line_iff {B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A)
    (hB : Injective B) :
    range (line A hA) = range (line B hB) ↔ LinearMap.range A = LinearMap.range B := by
  -- The image of a line is the preimage of the image of the induced map of projective spaces.
  have key (C : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hC : Injective C) :
      range (line C hC) =
        homeomorphProjectivization (n + 1) ⁻¹' range (Projectivization.map C hC) :=
    Set.ext fun p ↦ (mem_range_line_iff hC p).trans (Projectivization.mem_range_map_iff hC _).symm
  rw [key, key, preimage_eq_preimage (homeomorphProjectivization (n + 1)).surjective,
    Projectivization.range_map_eq_range_map_iff]

end TauCeti.ComplexProjectiveSpace
