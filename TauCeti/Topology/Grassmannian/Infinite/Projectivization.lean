/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Grassmannian.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective spaces as the finite stages of the rank-one infinite Grassmannian

The rank-one infinite Grassmannian {name}`TauCeti.infiniteGrassmannian` 𝕜 1 (rank one over
$`\mathbb{k}`) is the infinite projective space over $`\mathbb{k}` ($`\mathbb{RP}^\infty` for
$`\mathbb{R}`, $`\mathbb{CP}^\infty` for $`\mathbb{C}`). Composing the comparison
{name}`TauCeti.finiteGrassmannian.projectivizationHomeomorph` of $`\mathbb{P}(\mathbb{k}^{n+1})`
with $`\operatorname{Gr}_1(\mathbb{k}^{n+1})` and the stage inclusion
$`\operatorname{Gr}_1(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` gives the stage
{forward}`TauCeti.infiniteGrassmannian.projectivizationStage` at $`n`, a map
$`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` sending a line to the
same line in the finitely supported functions $`\mathbb{N} \to \mathbb{k}`
({forward}`TauCeti.infiniteGrassmannian.coe_projectivizationStage`). Its images exhaust the infinite
Grassmannian ({forward}`TauCeti.infiniteGrassmannian.iUnion_range_projectivizationStage`),
$`\mathbb{P}(\mathbb{k}^1)` goes to the basepoint
({forward}`TauCeti.infiniteGrassmannian.projectivizationStage_zero`), and over $`\mathbb{R}` or
$`\mathbb{C}` the stages are closed embeddings
({forward}`TauCeti.infiniteGrassmannian.isClosedEmbedding_projectivizationStage`).

The sphere-quotient models $`\mathbb{RP}^n` and $`\mathbb{CP}^n` reach $`\mathbb{RP}^\infty` and
$`\mathbb{CP}^\infty` through these stages
({name (scope := "TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian")}`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`,
{name (scope := "TauCeti.Topology.ComplexProjectiveSpace.Grassmannian")}`TauCeti.ComplexProjectiveSpace.toInfiniteGrassmannian`).

## References

* J. Milnor and J. Stasheff, _Characteristic Classes_, §5 and §14 ($`\mathbb{RP}^\infty` and
  $`\mathbb{CP}^\infty` as the unions of the finite projective spaces).
-/

public section

noncomputable section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti.infiniteGrassmannian

section Field

variable (𝕜 : Type*) [Field 𝕜] [TopologicalSpace 𝕜] (n : ℕ)

/-- *The stage $`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)`*: a line
of $`\mathbb{k}^{n+1}`, viewed in {lean}`ℕ →₀ 𝕜` through the coordinate inclusion. -/
def projectivizationStage : C(ℙ 𝕜 (Fin (n + 1) → 𝕜), infiniteGrassmannian 𝕜 1) :=
  finiteGrassmannian.toInfiniteContinuousMap.comp
    (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).toContinuousMap

variable {𝕜 n}

/-- The stage $`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` is the
comparison with $`\operatorname{Gr}_1(\mathbb{k}^{n+1})` followed by the stage inclusion. -/
theorem projectivizationStage_apply (p : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    projectivizationStage 𝕜 n p =
      (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1) p).toInfinite :=
  (rfl)

/-- The stage $`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` sends a
line to its image under the coordinate inclusion. -/
@[simp]
theorem coe_projectivizationStage (p : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (projectivizationStage 𝕜 n p).val = p.submodule.map (Finsupp.coordinateInclusion (n + 1)) := by
  rw [projectivizationStage_apply, finiteGrassmannian.coe_toInfinite,
    finiteGrassmannian.coe_projectivizationHomeomorph]

variable (𝕜 n)

/-- The range of the stage
$`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` is the range of the
finite Grassmannian $`\operatorname{Gr}_1(\mathbb{k}^{n+1})`: the lines of functions vanishing from
coordinate $`n + 1` on ({name}`TauCeti.finiteGrassmannian.mem_range_toInfinite_iff`). -/
theorem range_projectivizationStage :
    range (projectivizationStage 𝕜 n) =
      range (finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 1 (n + 1) → _) :=
  (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).surjective.range_comp _

/-- *The stages $`\mathbb{P}(\mathbb{k}^{n+1})` exhaust $`\operatorname{Gr}_1(\mathbb{k}^\infty)`.*
-/
theorem iUnion_range_projectivizationStage :
    ⋃ n, range (projectivizationStage 𝕜 n) = univ := by
  refine eq_univ_of_forall fun W ↦ mem_iUnion.2 ?_
  obtain ⟨m, V, rfl⟩ := exists_toInfinite_eq W
  rw [← finiteGrassmannian.toInfinite_ambientStabilization V]
  exact ⟨m, by rw [range_projectivizationStage]; exact mem_range_self _⟩

/-- $`\mathbb{P}(\mathbb{k}^1)` is the basepoint of $`\operatorname{Gr}_1(\mathbb{k}^\infty)`, the
line of the first coordinate vector. -/
theorem projectivizationStage_zero (p : ℙ 𝕜 (Fin 1 → 𝕜)) :
    projectivizationStage 𝕜 0 p = basepoint 𝕜 1 := by
  refine Subtype.ext ?_
  rw [projectivizationStage_apply, finiteGrassmannian.coe_toInfinite,
    finiteGrassmannian.coe_eq_top, coe_basepoint, Submodule.map_top,
    Finsupp.range_coordinateInclusion]

end Field

/-- Over the real or complex numbers, the stage
$`\mathbb{P}(\mathbb{k}^{n+1}) \to \operatorname{Gr}_1(\mathbb{k}^\infty)` is a closed embedding. -/
theorem isClosedEmbedding_projectivizationStage (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsClosedEmbedding (projectivizationStage 𝕜 n) :=
  finiteGrassmannian.isClosedEmbedding_toInfinite.comp
    (finiteGrassmannian.projectivizationHomeomorph 𝕜 (n + 1)).isClosedEmbedding

end TauCeti.infiniteGrassmannian
