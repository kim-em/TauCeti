/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.Monoid
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.AlexandrovDiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Integration of continuous characters and pushforward along homomorphisms

For a locally compact topological monoid $`G` and a topological commutative ring $`R`, Mathlib makes
the measures $`D(G, R)` into an $`R`-algebra under the right-handed convolution
$`(\mu * \nu)(f) = \mu(x \mapsto \nu(y \mapsto f(x * y)))`. This file constructs the two basic
families of $`R`-algebra homomorphisms out of this convolution algebra.

A continuous character $`\kappa` from $`G` to $`R` is an eigenfunction of convolution: convolving it
on the right with $`\nu` multiplies it by the scalar $`\nu \kappa`
({forward (full := AbstractMeasure.convolveFunRight_continuousMonoidHom)}`convolveFunRight_continuousMonoidHom`).
Hence $`\mu \mapsto \mu \kappa` is multiplicative for convolution, and it is bundled as the
$`R`-algebra homomorphism $`\operatorname{characterIntegralAlgHom}(\kappa)` from $`D(G, R)` to $`R`.
For the trivial character this is the total mass $`\mu \mapsto \mu 1`, so the total mass of a
convolution is the product of the total masses
({forward (full := AbstractMeasure.mul_apply_one)}`mul_apply_one`). These character integrals are
what pseudo-measures are evaluated against.

Pushforward of measures along a continuous monoid homomorphism $`\varphi` from $`G` to $`H` is
multiplicative for convolution, and is bundled as $`\operatorname{mapAlgHom}(\varphi)` from
$`D(G, R)` to $`D(H, R)`; character integration is natural for it
({forward (full := ContinuousMonoidHom.characterIntegralAlgHom_comp_mapAlgHom)}`characterIntegralAlgHom_comp_mapAlgHom`).

## Main definitions

* {forward}`ContinuousMonoidHom.characterIntegralAlgHom` $`\kappa`: the $`R`-algebra homomorphism
  $`\mu \mapsto \mu \kappa` attached to a continuous character $`\kappa` from $`G` to $`R`.
* {forward}`ContinuousMonoidHom.mapAlgHom` $`\varphi`: pushforward along a continuous monoid
  homomorphism $`\varphi` from $`G` to $`H`, as an $`R`-algebra homomorphism.

## Main results

* {forward}`AbstractMeasure.algebraMap_apply`: the scalar measure $`r` integrates $`f` to
  $`r \cdot f(1)`.
* {forward}`AbstractMeasure.convolveFunRight_continuousMonoidHom`: convolution against a character.
* {forward}`AbstractMeasure.mul_apply_one`: the total mass of a convolution.
* {forward}`AbstractMeasure.dirac_mul`: convolution with a Dirac measure is pushforward by
  translation.
* {forward}`ContinuousMonoidHom.characterIntegralAlgHom_diracHom`: the character integral recovers
  the character on Dirac measures.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.6,
  Definition 3.34 and Lemma 3.36.
-/

public noncomputable section

open scoped AbstractMeasure

variable {G H R : Type*} [TopologicalSpace G] [TopologicalSpace H]
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

namespace AbstractMeasure

variable [Monoid G] [ContinuousMul G]

/-- A continuous character is an eigenfunction of right convolution by any measure {lean}`ν`, with
eigenvalue $`\nu \kappa`. -/
@[simp]
theorem convolveFunRight_continuousMonoidHom (ν : D(G, R)) (κ : G →ₜ* R) :
    convolveFunRight ν κ.toContinuousMap = ν κ.toContinuousMap • κ.toContinuousMap := by
  simpa using convolveFunRight_eq_sum (s := {()}) ν (f := κ.toContinuousMap)
    (g := fun _ ↦ κ.toContinuousMap) (h := fun _ ↦ κ.toContinuousMap)
    (by simp)

variable [LocallyCompactSpace G]

/-- The scalar measure $`r \in R` is {lean}`r` times the Dirac measure at $`1`: it integrates
{lean}`f` to {lean}`r * f 1`. -/
@[simp]
theorem algebraMap_apply (r : R) (f : C(G, R)) : algebraMap R D(G, R) r f = r * f 1 := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The total mass of a convolution is the product of the total masses. -/
@[simp]
theorem mul_apply_one (μ ν : D(G, R)) : (μ * ν) 1 = μ 1 * ν 1 := by
  simpa using mul_apply_eq_sum (s := {()}) μ ν (f := 1) (g := fun _ ↦ 1) (h := fun _ ↦ 1)
    (by simp)

/-- Convolving on the left with the Dirac measure at {lean}`g` is pushforward by left multiplication
by {lean}`g`. -/
theorem dirac_mul (g : G) (μ : D(G, R)) : dirac R g * μ = map (ContinuousMap.mulLeft g) μ := by
  ext f
  simp only [mul_apply, dirac_apply, convolveFunRight_apply, map_apply]
  -- both sides integrate `y ↦ f (g * y)`
  exact congrArg μ (ContinuousMap.ext fun y ↦ by simp)

end AbstractMeasure

namespace ContinuousMonoidHom

section Monoid

variable [Monoid G] [ContinuousMul G] [LocallyCompactSpace G]

/-- Integration against a continuous character {lean}`κ : G →ₜ* R`, $`\mu \mapsto \mu \kappa`, as an
{lean}`R`-algebra homomorphism from the convolution algebra $`D(G, R)` to {lean}`R`. -/
def characterIntegralAlgHom (κ : G →ₜ* R) : D(G, R) →ₐ[R] R where
  toFun μ := μ κ.toContinuousMap
  map_one' := by simp
  map_mul' μ ν := by simp [AbstractMeasure.mul_apply, mul_comm]
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp

/-- The character integral {lean}`characterIntegralAlgHom κ` evaluates a measure {lean}`μ` at
{lean}`κ`. -/
@[simp]
theorem characterIntegralAlgHom_apply (κ : G →ₜ* R) (μ : D(G, R)) :
    characterIntegralAlgHom κ μ = μ κ.toContinuousMap :=
  (rfl)

/-- The character integral of the Dirac measure at {lean}`g` is the value {lean}`κ g`. -/
theorem characterIntegralAlgHom_dirac (κ : G →ₜ* R) (g : G) :
    characterIntegralAlgHom κ (AbstractMeasure.dirac R g) = κ g := by
  simp

/-- The integral of the trivial character is the total mass {lean}`μ 1`. It has high priority so
that {tactic}`simp` reaches {lean}`μ 1` rather than unfolding by
{name}`characterIntegralAlgHom_apply` to {lean}`μ ↑1`. -/
@[simp high]
theorem characterIntegralAlgHom_one_apply (μ : D(G, R)) :
    characterIntegralAlgHom 1 μ = μ 1 :=
  congrArg μ (ContinuousMap.ext fun _ ↦ by simp)

/-- On Dirac measures, the character integral recovers the character. -/
@[simp]
theorem characterIntegralAlgHom_diracHom (κ : G →ₜ* R) :
    ((characterIntegralAlgHom κ : D(G, R) →* R)).comp AbstractMeasure.diracHom = κ := by
  ext g
  simp

end Monoid

section MapAlgHom

variable [Monoid G] [ContinuousMul G] [LocallyCompactSpace G]
  [Monoid H] [ContinuousMul H] [LocallyCompactSpace H]

/-- Pushforward of measures along a continuous monoid homomorphism {lean}`φ : G →ₜ* H`, as an
{lean}`R`-algebra homomorphism between the convolution algebras. -/
def mapAlgHom (φ : G →ₜ* H) : D(G, R) →ₐ[R] D(H, R) where
  toFun := AbstractMeasure.map φ.toContinuousMap
  map_one' := by simp [AbstractMeasure.one_def]
  map_mul' μ ν := by
    ext f
    simp only [AbstractMeasure.map_apply, AbstractMeasure.mul_apply]
    congr 1 with x
    simp only [ContinuousMap.comp_apply, AbstractMeasure.convolveFunRight_apply,
      AbstractMeasure.map_apply]
    congr 1 with y
    simp
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    ext f
    simp

/-- The algebra homomorphism {lean}`(mapAlgHom φ : D(G, R) →ₐ[R] D(H, R))` sends {lean}`μ` to its
pushforward {lean}`AbstractMeasure.map φ.toContinuousMap μ`. -/
@[simp]
theorem mapAlgHom_apply (φ : G →ₜ* H) (μ : D(G, R)) :
    mapAlgHom φ μ = AbstractMeasure.map φ.toContinuousMap μ :=
  (rfl)

/-- The linear map underlying {lean}`(mapAlgHom φ : D(G, R) →ₐ[R] D(H, R))` is the pushforward
{lean}`(AbstractMeasure.map φ.toContinuousMap : D(G, R) →ₗ[R] D(H, R))`. -/
@[simp]
theorem mapAlgHom_toLinearMap (φ : G →ₜ* H) :
    (mapAlgHom φ).toLinearMap = (AbstractMeasure.map φ.toContinuousMap : D(G, R) →ₗ[R] D(H, R)) :=
  (rfl)

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem mapAlgHom_id : mapAlgHom (ContinuousMonoidHom.id G) = AlgHom.id R D(G, R) :=
  AlgHom.ext fun _ ↦ AbstractMeasure.map_id _

/-- Pushforward along a composite is the composite of the pushforwards. -/
@[simp]
theorem mapAlgHom_comp {K : Type*} [TopologicalSpace K] [Monoid K] [ContinuousMul K]
    [LocallyCompactSpace K] (ψ : H →ₜ* K) (φ : G →ₜ* H) :
    mapAlgHom (ψ.comp φ) = (mapAlgHom ψ).comp (mapAlgHom φ : D(G, R) →ₐ[R] D(H, R)) := by
  ext μ f
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AbstractMeasure.map_apply]
  exact congrArg μ (ContinuousMap.ext fun _ ↦ by simp)

/-- Integrating a character against a pushforward integrates the pulled-back character. -/
@[simp]
theorem characterIntegralAlgHom_comp_mapAlgHom (φ : G →ₜ* H) (κ : H →ₜ* R) :
    (characterIntegralAlgHom κ).comp (mapAlgHom φ) =
      (characterIntegralAlgHom (κ.comp φ) : D(G, R) →ₐ[R] R) := by
  ext μ
  simp only [AlgHom.comp_apply, mapAlgHom_apply, characterIntegralAlgHom_apply,
    AbstractMeasure.map_apply]
  exact congrArg μ (ContinuousMap.ext fun _ ↦ by simp)

end MapAlgHom

/-! The character integrals on the sign group $`\mathbb{Z}^\times = \{\pm 1\}` over $`\mathbb{Z}`.
-/

open AbstractMeasure

/-- The trivial character integrates `δ₁ + δ₋₁` to its total mass `2`. -/
example : characterIntegralAlgHom (1 : ℤˣ →ₜ* ℤ) (dirac ℤ 1 + dirac ℤ (-1)) = 2 := by
  simp only [map_add, characterIntegralAlgHom_dirac, FunLike.coe_one, Pi.one_apply]
  rfl

/-- The sign character integrates `δ₁ + δ₋₁` to `0` and `δ₁ - δ₋₁` to `2`. -/
example :
    let κ : ℤˣ →ₜ* ℤ := ⟨Units.coeHom ℤ, Units.continuous_val⟩
    κ.characterIntegralAlgHom (dirac ℤ 1 + dirac ℤ (-1)) = 0 ∧
      κ.characterIntegralAlgHom (dirac ℤ 1 - dirac ℤ (-1)) = 2 := by
  intro κ
  simp only [map_add, map_sub, characterIntegralAlgHom_dirac]
  exact ⟨rfl, rfl⟩

end ContinuousMonoidHom
