/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.ContinuousMap.Basic

set_option doc.verso true

/-!
# The continuous map underlying a continuous anti-homomorphism

A continuous anti-homomorphism of topological monoids $`\varphi : G \to G'`,
$`\varphi(g \cdot h) = \varphi(h) \cdot \varphi(g)`, is bundled as a continuous monoid homomorphism
{forward_lean}`∀ (G G' : Type) [Monoid G] [TopologicalSpace G] [Monoid G'] [TopologicalSpace G'], (G →ₜ* G'ᵐᵒᵖ) = (G →ₜ* G'ᵐᵒᵖ)`.
This file records the continuous map $`G \to G'` underlying it,
$`g \mapsto \operatorname{unop}(\varphi(g))`.

## Main definitions

* {forward}`ContinuousMonoidHom.unopContinuousMap` applied to φ: the continuous map underlying an
  anti-homomorphism.
-/

public section

namespace ContinuousMonoidHom

variable {G G' : Type*} [Monoid G] [TopologicalSpace G] [Monoid G'] [TopologicalSpace G']

/-- The continuous map $`G \to G'` underlying a continuous anti-homomorphism {lean}`G →ₜ* G'ᵐᵒᵖ`. -/
def unopContinuousMap (φ : G →ₜ* G'ᵐᵒᵖ) : C(G, G') :=
  MulOpposite.opHomeomorph.symm.toContinuousMap.comp φ.toContinuousMap

@[simp]
theorem unopContinuousMap_apply (φ : G →ₜ* G'ᵐᵒᵖ) (g : G) :
    φ.unopContinuousMap g = (φ g).unop :=
  (rfl)

end ContinuousMonoidHom
