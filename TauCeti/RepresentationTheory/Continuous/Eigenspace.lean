/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenspace subrepresentations

Let a monoid $`G` act on a normed space $`E` by a continuous representation $`\pi`, and let
$`\Gamma` be a bounded operator on $`E` commuting with every $`\pi g`. Then every eigenspace of
$`\Gamma` is invariant under $`\pi` ({forward}`ContRepresentation.apply_mem_eigenspace`), so $`\pi`
restricts to it ({forward}`ContRepresentation.eigenspaceRepresentation`). The restriction is
strongly continuous when $`\pi` is
({forward}`ContRepresentation.continuous_eigenspaceRepresentation_apply`), and unitary when $`\pi`
is ({forward}`ContRepresentation.IsUnitary.eigenspaceRepresentation`).

## Main declarations

* {forward}`ContRepresentation.eigenspaceRepresentation`: the restriction of $`\pi` to an eigenspace
  of an operator commuting with $`\pi`.
-/

public section

open Module Module.End

namespace ContRepresentation

variable {𝕜 G E : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (π : ContRepresentation 𝕜 G E) {Γ : E →L[𝕜] E}

/-- *Eigenspaces of an operator commuting with a representation are invariant.* -/
theorem apply_mem_eigenspace (hΓ : ∀ g, Commute Γ (π g)) {c : 𝕜} (g : G) {x : E}
    (hx : x ∈ eigenspace (Γ : End 𝕜 E) c) : π g x ∈ eigenspace (Γ : End 𝕜 E) c :=
  mapsTo_genEigenspace_of_comm (f := (Γ : End 𝕜 E)) (g := (π g : End 𝕜 E))
    (LinearMap.ext fun y ↦ congr($((hΓ g).eq) y)) c 1 hx

/-- The restriction of a representation {lean}`π` to the {lean}`c`-eigenspace of an operator
{lean}`Γ` commuting with every $`\pi g`. -/
def eigenspaceRepresentation (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) :
    ContRepresentation 𝕜 G (eigenspace (Γ : End 𝕜 E) c) :=
  π.subrepresentation _ fun g _ hx ↦ π.apply_mem_eigenspace hΓ g hx

variable {π} (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜)

@[simp]
theorem coe_eigenspaceRepresentation_apply (g : G) (x : eigenspace (Γ : End 𝕜 E) c) :
    (π.eigenspaceRepresentation hΓ c g x : E) = π g x :=
  coe_subrepresentation_apply g x

/-- The restriction of a strongly continuous representation to an eigenspace is strongly
continuous. -/
theorem continuous_eigenspaceRepresentation_apply [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (x : eigenspace (Γ : End 𝕜 E) c) :
    Continuous fun g ↦ π.eigenspaceRepresentation hΓ c g x :=
  continuous_subrepresentation_apply hπ x

/-- The restriction of a unitary representation to an eigenspace is unitary. -/
theorem IsUnitary.eigenspaceRepresentation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {π : ContRepresentation 𝕜 G E} {Γ : E →L[𝕜] E} (hπ : π.IsUnitary)
    (hΓ : ∀ g, Commute Γ (π g)) (c : 𝕜) : (π.eigenspaceRepresentation hΓ c).IsUnitary :=
  hπ.subrepresentation _

end ContRepresentation
