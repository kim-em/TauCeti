/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex projective spaces as the finite stages of $`CP^\infty`

The sphere-quotient model $`CP^n` of complex projective space
({forward_lean}`TauCeti.ComplexProjectiveSpace n`), which carries the CW structure, is homeomorphic
to the rank-one finite Grassmannian $`\operatorname{Gr}_1(\mathbb{C}^{n+1})`
({forward}`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`): compose
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` with
{name}`TauCeti.finiteGrassmannian.projectivizationHomeomorph`. The class of a unit vector $`x` goes
to the line $`\mathbb{C} \cdot x`.

The infinite complex projective space $`CP^\infty` is the rank-one infinite Grassmannian
{lean}`TauCeti.infiniteGrassmannian ℂ 1`, the union of the finite stages
$`\operatorname{Gr}_1(\mathbb{C}^m)` with the final topology. Composing
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` with the generic stages
$`\operatorname{projectivizationStage}(\mathbb{C}, n) : \mathbb{P}(\mathbb{C}^{n+1}) \to CP^\infty`
gives the stages $`CP^n \to CP^\infty`
({forward}`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian` at $`n`), sending the class of
$`x` to the line spanned by $`x` in {lean}`ℕ →₀ ℂ`
({forward}`TauCeti.ComplexProjectiveSpace.coe_toInfiniteGrassmannian_mk`). That they are closed
embeddings exhausting $`CP^\infty`, with $`CP^0` at the basepoint, is stated once for the generic
stages, in {module}`TauCeti.Topology.Grassmannian.Infinite.Projectivization`.

These are the finite-stage carriers through which the cellular homology of $`CP^n` computes the
homology of $`CP^\infty`.

## Main declarations

* {forward}`TauCeti.ComplexProjectiveSpace.homeomorphFiniteGrassmannian`:
  $`CP^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})`.
* {forward}`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`: the stage $`CP^n \to CP^\infty`.

## References

* J. Milnor and J. Stasheff, _Characteristic Classes_, §5 and §14 ($`CP^\infty` as the union of the
  $`CP^n`).
-/

public section

noncomputable section

open Metric
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- *$`CP^n` is the rank-one finite Grassmannian of $`\mathbb{C}^{n+1}`*: the class of a unit vector
goes to the line it spans
({forward}`TauCeti.ComplexProjectiveSpace.coe_homeomorphFiniteGrassmannian_mk`). -/
def homeomorphFiniteGrassmannian : ComplexProjectiveSpace n ≃ₜ finiteGrassmannian ℂ 1 (n + 1) :=
  (homeomorphProjectivization n).trans (finiteGrassmannian.projectivizationHomeomorph ℂ (n + 1))

/-- The homeomorphism $`CP^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})` sends the class of a
unit vector {lean}`x` to the line $`\mathbb{C} \cdot x`. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (homeomorphFiniteGrassmannian n (mk n x)).val =
      Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))} := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, homeomorphProjectivization_mk,
    finiteGrassmannian.coe_projectivizationHomeomorph, Projectivization.submodule_mk]

/-- The homeomorphism $`CP^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})` sends the point of
$`CP^n` of a line {lean}`p` of {lean}`ℙ ℂ (Fin (n + 1) → ℂ)`, under
{name}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, to the line {lean}`p` itself. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_homeomorphProjectivization_symm
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphFiniteGrassmannian n ((homeomorphProjectivization n).symm p)).val =
      p.submodule := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
    finiteGrassmannian.coe_projectivizationHomeomorph]

/-- The inverse of $`CP^n \simeq_{t} \operatorname{Gr}_1(\mathbb{C}^{n+1})` sends the line
$`\mathbb{C} \cdot x` of a unit vector {lean}`x` to its class. -/
@[simp]
theorem homeomorphFiniteGrassmannian_symm_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (h : Module.finrank ℂ
      (Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))}) = 1) :
    (homeomorphFiniteGrassmannian n).symm
        ⟨Submodule.span ℂ {WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))}, h⟩ = mk n x :=
  (homeomorphFiniteGrassmannian n).symm_apply_eq.2
    (Subtype.ext (coe_homeomorphFiniteGrassmannian_mk n x).symm)

/-- *The stage $`CP^n \to CP^\infty`*: the line of $`\mathbb{C}^{n+1}` represented by a point of
$`CP^n`, viewed in {lean}`ℕ →₀ ℂ` through the coordinate inclusion. It is the generic stage
{name}`TauCeti.infiniteGrassmannian.projectivizationStage` after
$`CP^n \simeq_{t} \mathbb{P}(\mathbb{C}^{n+1})`. -/
def toInfiniteGrassmannian : C(ComplexProjectiveSpace n, infiniteGrassmannian ℂ 1) :=
  (infiniteGrassmannian.projectivizationStage ℂ n).comp
    (homeomorphProjectivization n).toContinuousMap

/-- The stage $`CP^n \to CP^\infty` as a function: the generic stage
{name}`TauCeti.infiniteGrassmannian.projectivizationStage` after
$`CP^n \simeq_{t} \mathbb{P}(\mathbb{C}^{n+1})`. Through it the generic closed-embedding, range,
exhaustion and basepoint lemmas apply to these stages. -/
theorem coe_toInfiniteGrassmannian :
    ⇑(toInfiniteGrassmannian n) =
      infiniteGrassmannian.projectivizationStage ℂ n ∘ homeomorphProjectivization n :=
  (rfl)

/-- The stage $`CP^n \to CP^\infty` is the comparison with $`\operatorname{Gr}_1(\mathbb{C}^{n+1})`
followed by the stage inclusion. -/
theorem toInfiniteGrassmannian_apply (p : ComplexProjectiveSpace n) :
    toInfiniteGrassmannian n p = (homeomorphFiniteGrassmannian n p).toInfinite :=
  infiniteGrassmannian.projectivizationStage_apply _

/-- The stage $`CP^n \to CP^\infty` sends the class of a unit vector {lean}`x` to the line spanned
by {lean}`x` in {lean}`ℕ →₀ ℂ`. -/
@[simp]
theorem coe_toInfiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (toInfiniteGrassmannian n (mk n x)).val = Submodule.span ℂ
      {Finsupp.coordinateInclusion (R := ℂ) (n + 1)
        (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1))))} := by
  rw [toInfiniteGrassmannian_apply, finiteGrassmannian.coe_toInfinite,
    coe_homeomorphFiniteGrassmannian_mk, Submodule.map_span, Set.image_singleton]

end TauCeti.ComplexProjectiveSpace
