/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Symmetric
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric and exterior squares of a continuous representation

The tensor square of a continuous representation $`\pi` ({name}`ContRepresentation.tprod` applied
to $`\pi` twice) acts on $`V \otimes_{\mathbb{k}} V` by $`\pi g \otimes \pi g`, which commutes with
the flip $`x \otimes y \mapsto y \otimes x`. The two eigenspaces of that flip,
{name}`TauCeti.symmetricTensors` and {name}`TauCeti.antisymmetricTensors`, are therefore invariant
submodules, and restricting the tensor square to them gives the *symmetric square* and the *exterior
square* of $`\pi`, again as continuous representations.

Realizing the two squares inside $`V \otimes_{\mathbb{k}} V` rather than as
$`\operatorname{Sym}[\mathbb{k}]^2 V` and $`\bigwedge_{\mathbb{k}}^2 V` is what makes them
continuous representations at all: the carrier of a continuous representation has to carry a
topology, and a submodule of the tensor square of an inner product space does, whereas a quotient or
a subobject of a
{name (scope := "Mathlib.LinearAlgebra.PiTensorProduct.Basic")}`PiTensorProduct` carries none.
Over {forward_lean}`RCLike 𝕜`, which has characteristic zero,
the two eigenspaces _are_ the symmetric and exterior squares, which is what the
names record: the identifications are
{name (scope := "TauCeti.LinearAlgebra.TensorSquare")}`TauCeti.symmetricTensorsEquivSymmetricPower`
and
{name (scope := "TauCeti.LinearAlgebra.TensorSquare")}`TauCeti.antisymmetricTensorsEquivExteriorPower`
of {module -checked}`TauCeti.LinearAlgebra.TensorSquare`, and they turn the restriction of
$`\pi g \otimes \pi g` into $`\operatorname{Sym}^2(\pi g)` and $`\bigwedge^2(\pi g)`, that is,
{name (scope := "TauCeti.LinearAlgebra.SymmetricPower.Basic")}`SymmetricPower.map` and
{name (scope := "Mathlib.LinearAlgebra.ExteriorPower.Basic")}`exteriorPower.map` (in degree
$`2`) applied to $`\pi g`.

## Main definitions

* {forward}`ContRepresentation.symmetricSquare`: the tensor square of a continuous representation
  restricted to the symmetric tensors of $`V \otimes_{\mathbb{k}} V`.
* {forward}`ContRepresentation.exteriorSquare`: its restriction to the antisymmetric tensors.

## Main statements

* {forward}`ContRepresentation.continuous_symmetricSquare` and
  {forward}`ContRepresentation.continuous_exteriorSquare`: both squares of a continuous
  representation are continuous.
* {forward}`ContRepresentation.symmetricSquare_apply` and
  {forward}`ContRepresentation.exteriorSquare_apply`: each square acts by the restriction of
  $`\pi g \otimes \pi g`, which is how their characters are computed.
* {forward}`ContRepresentation.mem_invariants_symmetricSquare_iff` and
  {forward}`ContRepresentation.mem_invariants_exteriorSquare_iff`: a tensor of either eigenspace is
  invariant for that square exactly when it is invariant for the tensor square.

## Implementation notes

Nothing here needs a group, a measure, or compactness, so the statements are made over a topological
monoid with {name}`RCLike` scalars; the consumer is
{module -checked}`TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantTensors`, where the
invariants of the two squares are what the Frobenius-Schur indicator counts.

All declarations sit in the root {name}`ContRepresentation` namespace, so that the dot notation for
{forward}`ContRepresentation.symmetricSquare` on $`\pi` elaborates. The ambient TauCeti
constructions this file consumes are brought in by {tactic}`open`.
-/

public section

open _root_.ContRepresentation

open TauCeti

open scoped TensorProduct

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable (π : ContRepresentation 𝕜 G V)

omit [TopologicalSpace G] in
/-- The tensor square of a continuous representation acts on the tensor square by $`f \otimes f`, so
the symmetric tensors are one of its invariant submodules. -/
theorem tprod_self_mem_symmetricTensors (g : G) {x : V ⊗[𝕜] V}
    (hx : x ∈ symmetricTensors 𝕜 V) : tprod π π g x ∈ symmetricTensors 𝕜 V := by
  rw [ContRepresentation.tprod_apply, TensorProduct.mapL_apply]
  exact (π g : V →ₗ[𝕜] V).map_self_mem_symmetricTensors hx

omit [TopologicalSpace G] in
/-- The antisymmetric tensors are the other invariant submodule of the tensor square. -/
theorem tprod_self_mem_antisymmetricTensors (g : G) {x : V ⊗[𝕜] V}
    (hx : x ∈ antisymmetricTensors 𝕜 V) : tprod π π g x ∈ antisymmetricTensors 𝕜 V := by
  rw [ContRepresentation.tprod_apply, TensorProduct.mapL_apply]
  exact (π g : V →ₗ[𝕜] V).map_self_mem_antisymmetricTensors hx

/-- *The symmetric square* of a continuous representation: its tensor square restricted to the
symmetric tensors. -/
noncomputable def symmetricSquare : ContRepresentation 𝕜 G (symmetricTensors 𝕜 V) :=
  subrepresentation (tprod π π) (symmetricTensors 𝕜 V)
    fun g _ hx ↦ tprod_self_mem_symmetricTensors π g hx

/-- *The exterior square* of a continuous representation: its tensor square restricted to the
antisymmetric tensors. Over {lean}`RCLike 𝕜`, which has characteristic zero, those are the exterior
square $`\bigwedge_{\mathbb{k}}^2 V` realized inside $`V \otimes_{\mathbb{k}} V`, which is what the
name records; the identification is
{name (scope := "TauCeti.LinearAlgebra.TensorSquare")}`TauCeti.antisymmetricTensorsEquivExteriorPower`
(see the module docstring). -/
noncomputable def exteriorSquare : ContRepresentation 𝕜 G (antisymmetricTensors 𝕜 V) :=
  subrepresentation (tprod π π) (antisymmetricTensors 𝕜 V)
    fun g _ hx ↦ tprod_self_mem_antisymmetricTensors π g hx

/-- The symmetric square of a continuous representation is continuous. -/
theorem continuous_symmetricSquare (hπ : Continuous π) : Continuous (symmetricSquare π) :=
  continuous_subrepresentation (continuous_tprod π π hπ hπ)

/-- The exterior square of a continuous representation is continuous. -/
theorem continuous_exteriorSquare (hπ : Continuous π) : Continuous (exteriorSquare π) :=
  continuous_subrepresentation (continuous_tprod π π hπ hπ)

omit [TopologicalSpace G] in
/-- The symmetric square acts by the restriction of $`\pi g \otimes \pi g`. -/
@[simp]
theorem symmetricSquare_apply (g : G) :
    ((symmetricSquare π g : symmetricTensors 𝕜 V →L[𝕜] symmetricTensors 𝕜 V) :
        symmetricTensors 𝕜 V →ₗ[𝕜] symmetricTensors 𝕜 V)
      = (π g : V →ₗ[𝕜] V).symmetricTensorsRestrict := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [symmetricSquare, ContRepresentation.tprod_apply]

omit [TopologicalSpace G] in
/-- The exterior square acts by the restriction of $`\pi g \otimes \pi g`. -/
@[simp]
theorem exteriorSquare_apply (g : G) :
    ((exteriorSquare π g : antisymmetricTensors 𝕜 V →L[𝕜] antisymmetricTensors 𝕜 V) :
        antisymmetricTensors 𝕜 V →ₗ[𝕜] antisymmetricTensors 𝕜 V)
      = (π g : V →ₗ[𝕜] V).antisymmetricTensorsRestrict := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [exteriorSquare, ContRepresentation.tprod_apply]

-- Both squares are `subrepresentation`s of the tensor square, so these are the general
-- `ContRepresentation.mem_invariants_subrepresentation`; they are stated here because the
-- bodies of `symmetricSquare` and `exteriorSquare` are not visible outside this file. Neither is
-- `@[simp]`, for the same reason that lemma is not: Mathlib's `@[simp]
-- ContRepresentation.mem_invariants` already rewrites the left-hand side to
-- `∀ g, symmetricSquare π g x = x`, so the attribute is a `simpNF` violation.

omit [TopologicalSpace G] in
/-- Membership in the invariants of the symmetric square, read in the tensor square. -/
theorem mem_invariants_symmetricSquare_iff {x : symmetricTensors 𝕜 V} :
    x ∈ (symmetricSquare π).invariants ↔ (x : V ⊗[𝕜] V) ∈ (tprod π π).invariants :=
  mem_invariants_subrepresentation

omit [TopologicalSpace G] in
/-- Membership in the invariants of the exterior square, read in the tensor square. -/
theorem mem_invariants_exteriorSquare_iff {x : antisymmetricTensors 𝕜 V} :
    x ∈ (exteriorSquare π).invariants ↔ (x : V ⊗[𝕜] V) ∈ (tprod π π).invariants :=
  mem_invariants_subrepresentation

end ContRepresentation
