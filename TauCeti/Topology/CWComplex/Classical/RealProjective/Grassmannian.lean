/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# Real projective spaces as the finite stages of $`\mathrm{RP}^{\infty}`

The sphere-quotient model $`\mathrm{RP}^{n}` of real projective space
({forward_lean}`TauCeti.RealProjectiveSpace n`), which carries the CW structure, is homeomorphic to
the rank-one finite Grassmannian $`\mathrm{Gr}_1(\mathbb{R}^{n+1})`
({forward}`TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian`): compose
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` with
{name}`TauCeti.finiteGrassmannian.projectivizationHomeomorph`. The class of a unit vector $`x` goes
to the line $`\mathbb{R} \cdot x`. Under these homeomorphisms the inclusion
$`\mathrm{RP}^{n} \to \mathrm{RP}^{n+1}` ({name}`TauCeti.RealProjectiveSpace.inclusion`) is ambient
stabilization $`\mathrm{Gr}_1(\mathbb{R}^{n+1}) \to \mathrm{Gr}_1(\mathbb{R}^{n+2})`
({forward}`TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian_inclusion`).

The infinite real projective space $`\mathrm{RP}^{\infty}` is the rank-one infinite Grassmannian
{lean}`TauCeti.infiniteGrassmannian ℝ 1`, the union of the finite stages
$`\mathrm{Gr}_1(\mathbb{R}^{m})` with the final topology. Composing
{name}`TauCeti.RealProjectiveSpace.homeomorphProjectivization` with the generic stages
$`\mathbb{P}(\mathbb{R}^{n+1}) \to \mathrm{RP}^{\infty}`
({name}`TauCeti.infiniteGrassmannian.projectivizationStage` over $`\mathbb{R}`) gives the stages
$`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}`
({forward}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`), sending the class of $`x` to the
line spanned by $`x` in {lean}`ℕ →₀ ℝ`
({forward}`TauCeti.RealProjectiveSpace.coe_toInfiniteGrassmannian_mk`). They are compatible with the
inclusions $`\mathrm{RP}^{n} \to \mathrm{RP}^{n+1}`
({forward}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`). That they are closed
embeddings exhausting $`\mathrm{RP}^{\infty}`, with $`\mathrm{RP}^{0}` at the basepoint, is stated
once for the generic stages, in {module}`TauCeti.Topology.Grassmannian.Infinite.Projectivization`.

These are the finite-stage carriers through which the cohomology of $`\mathrm{RP}^{n}` computes that
of $`\mathrm{RP}^{\infty}`.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.homeomorphFiniteGrassmannian`:
  $`\mathrm{RP}^{n} \simeq_{t} \mathrm{Gr}_1(\mathbb{R}^{n+1})`.
* {forward}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`: the stage
  $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}`.
* {forward}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian_inclusion`: the stages are compatible
  with the inclusions $`\mathrm{RP}^{n} \to \mathrm{RP}^{n+1}`.

## References

* J. Milnor and J. Stasheff, _Characteristic Classes_, §5 ($`\mathrm{RP}^{\infty}` as the union of
  the $`\mathrm{RP}^{n}`).
* The construction and its API are adapted from the complex analogue
  {module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Grassmannian` (the stages
  $`\mathrm{CP}^{n} \to \mathrm{CP}^{\infty}`).
-/

public section

noncomputable section

open Metric

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- *$`\mathrm{RP}^{n}` is the rank-one finite Grassmannian of $`\mathbb{R}^{n+1}`*: the class of a
unit vector goes to the line it spans
({forward}`TauCeti.RealProjectiveSpace.coe_homeomorphFiniteGrassmannian_mk`). -/
def homeomorphFiniteGrassmannian : RealProjectiveSpace n ≃ₜ finiteGrassmannian ℝ 1 (n + 1) :=
  (homeomorphProjectivization n).trans (finiteGrassmannian.projectivizationHomeomorph ℝ (n + 1))

/-- The homeomorphism $`\mathrm{RP}^{n} \simeq_{t} \mathrm{Gr}_1(\mathbb{R}^{n+1})` sends the class
of a unit vector {lean}`x` to the line $`\mathbb{R} \cdot x`. -/
@[simp]
theorem coe_homeomorphFiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (homeomorphFiniteGrassmannian n (mk n x)).val =
      Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))} := by
  rw [homeomorphFiniteGrassmannian, Homeomorph.trans_apply, homeomorphProjectivization_mk,
    finiteGrassmannian.coe_projectivizationHomeomorph, Projectivization.submodule_mk]

/-- The inverse of $`\mathrm{RP}^{n} \simeq_{t} \mathrm{Gr}_1(\mathbb{R}^{n+1})` sends the line
$`\mathbb{R} \cdot x` of a unit vector {lean}`x` to its class. -/
@[simp]
theorem homeomorphFiniteGrassmannian_symm_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : Module.finrank ℝ
      (Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))}) = 1) :
    (homeomorphFiniteGrassmannian n).symm
        ⟨Submodule.span ℝ {WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1)))}, h⟩ = mk n x :=
  (homeomorphFiniteGrassmannian n).symm_apply_eq.2
    (Subtype.ext (coe_homeomorphFiniteGrassmannian_mk n x).symm)

/-- *The inclusion $`\mathrm{RP}^{n} \to \mathrm{RP}^{n+1}` is ambient stabilization*
$`\mathrm{Gr}_1(\mathbb{R}^{n+1}) \to \mathrm{Gr}_1(\mathbb{R}^{n+2})`, appending a zero last
coordinate, under the homeomorphisms $`\mathrm{RP}^{m} \simeq_{t} \mathrm{Gr}_1(\mathbb{R}^{m+1})`.
-/
theorem homeomorphFiniteGrassmannian_inclusion (p : RealProjectiveSpace n) :
    homeomorphFiniteGrassmannian (n + 1) (inclusion n p) =
      (homeomorphFiniteGrassmannian n p).ambientStabilization := by
  induction p using RealProjectiveSpace.inductionOn with | h x => ?_
  refine Subtype.ext ?_
  rw [inclusion_mk, coe_homeomorphFiniteGrassmannian_mk, ← finiteGrassmannian.ambientInclusion_succ,
    finiteGrassmannian.coe_ambientInclusion, coe_homeomorphFiniteGrassmannian_mk,
    Submodule.map_span, Set.image_singleton]
  -- Appending a zero coordinate to `x` in `ℓ²` is zero extension of its coordinates.
  congr 2
  ext i
  simp

/-- *The stage $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}`*: the line of $`\mathbb{R}^{n+1}`
represented by a point of $`\mathrm{RP}^{n}`, viewed in {lean}`ℕ →₀ ℝ` through the coordinate
inclusion. It is the generic stage {name}`TauCeti.infiniteGrassmannian.projectivizationStage` after
$`\mathrm{RP}^{n} \simeq_{t} \mathbb{P}(\mathbb{R}^{n+1})`. -/
def toInfiniteGrassmannian : C(RealProjectiveSpace n, infiniteGrassmannian ℝ 1) :=
  (infiniteGrassmannian.projectivizationStage ℝ n).comp
    (homeomorphProjectivization n).toContinuousMap

/-- The stage $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}` as a function: the generic stage
{name}`TauCeti.infiniteGrassmannian.projectivizationStage` after
$`\mathrm{RP}^{n} \simeq_{t} \mathbb{P}(\mathbb{R}^{n+1})`. Through it the generic closed-embedding,
range, exhaustion and basepoint lemmas apply to these stages. -/
theorem coe_toInfiniteGrassmannian :
    ⇑(toInfiniteGrassmannian n) =
      infiniteGrassmannian.projectivizationStage ℝ n ∘ homeomorphProjectivization n :=
  (rfl)

/-- The stage $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}` is the comparison with
$`\mathrm{Gr}_1(\mathbb{R}^{n+1})` followed by the stage inclusion. -/
theorem toInfiniteGrassmannian_apply (p : RealProjectiveSpace n) :
    toInfiniteGrassmannian n p = (homeomorphFiniteGrassmannian n p).toInfinite :=
  infiniteGrassmannian.projectivizationStage_apply _

/-- The stage $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}` sends the class of a unit vector {lean}`x`
to the line spanned by {lean}`x` in {lean}`ℕ →₀ ℝ`. -/
@[simp]
theorem coe_toInfiniteGrassmannian_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (toInfiniteGrassmannian n (mk n x)).val = Submodule.span ℝ
      {Finsupp.coordinateInclusion (R := ℝ) (n + 1)
        (WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1))))} := by
  rw [toInfiniteGrassmannian_apply, finiteGrassmannian.coe_toInfinite,
    coe_homeomorphFiniteGrassmannian_mk, Submodule.map_span, Set.image_singleton]

/-- *The stages $`\mathrm{RP}^{n} \to \mathrm{RP}^{\infty}` are compatible with the inclusions
$`\mathrm{RP}^{n} \to \mathrm{RP}^{n+1}`.* -/
@[simp]
theorem toInfiniteGrassmannian_inclusion (p : RealProjectiveSpace n) :
    toInfiniteGrassmannian (n + 1) (inclusion n p) = toInfiniteGrassmannian n p := by
  rw [toInfiniteGrassmannian_apply, homeomorphFiniteGrassmannian_inclusion,
    finiteGrassmannian.toInfinite_ambientStabilization, toInfiniteGrassmannian_apply]

end TauCeti.RealProjectiveSpace
