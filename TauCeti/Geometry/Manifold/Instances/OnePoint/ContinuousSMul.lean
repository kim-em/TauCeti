/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.Cocompact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Möbius action on the projective line is jointly continuous

The groups $`\operatorname{GL}(2, \mathbb{k})` and $`\operatorname{PSL}(2, \mathbb{k})` act on the
projective line {forward_lean}`OnePoint 𝕜` by Möbius transformations
$`z \mapsto (a \cdot z + b) / (c \cdot z + d)`, including at $`\infty`, through the identification
{name}`OnePoint.equivProjectivization` of {forward_lean}`OnePoint 𝕜` with
$`\mathbb{P}(\mathbb{k}, \operatorname{Fin}(2) \to \mathbb{k})`. For a proper nontrivially normed
field $`\mathbb{k}`, such as $`\mathbb{C}`, this identification is a homeomorphism
({name}`OnePoint.diffeomorphProjectivization`), and on
$`\mathbb{P}(\mathbb{k}, \operatorname{Fin}(2) \to \mathbb{k})` both actions are jointly continuous
({name}`Projectivization.instContinuousSMul` and {name}`Projectivization.instContinuousSMulPSL`).
Hence the Möbius transformation $`g \cdot z` depends jointly continuously on the matrix $`g` and the
point $`z` of the projective line, for $`g` in $`\operatorname{GL}(2, \mathbb{k})` with its topology
as a unit group, or in $`\operatorname{PSL}(2, \mathbb{k})` with its quotient topology.

For $`\mathbb{k} = \mathbb{C}` this is the continuous action of $`\operatorname{PSL}(2, \mathbb{C})`
on the Riemann sphere. Each single transformation is moreover holomorphic
({name (scope := "TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius")}`OnePoint.instContMDiffConstSMul`).

A sequence of Möbius transformations can leave every compact subset of
$`\operatorname{PSL}(2, \mathbb{k})` only by degenerating. Lift $`g(n)` to matrices $`A(n)` of
determinant one. After dividing each by a suitable scalar, a subsequence converges to a nonzero
matrix $`B` of determinant zero
({name}`Matrix.ProjectiveSpecialLinearGroup.exists_tendsto_inv_smul_of_tendsto_cocompact`). So $`B`
has rank one, with a kernel line $`a` and an image line $`b`
({name}`Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero`), and $`g n \cdot z`
converges to $`b` for every $`z \ne a`, by the limit theorem
{name}`Projectivization.tendsto_smul_of_tendsto_smul_coe`. This holds even along moving points: if
$`z n \to z_0 \ne a` then $`g n \cdot z n \to b` along the subsequence
({forward}`OnePoint.exists_tendsto_psl_smul_of_tendsto_cocompact`), so that the transformations
converge to the constant map $`b` away from the point $`a`. For instance the dilations
$`z \mapsto n z` converge to $`\infty` away from $`0`.

## Main results

* {forward}`OnePoint.instContinuousSMulGL`: $`\operatorname{GL}(2, \mathbb{k})` acts jointly
  continuously on {forward_lean}`OnePoint 𝕜`.
* {forward}`OnePoint.instContinuousSMulPSL`: $`\operatorname{PSL}(2, \mathbb{k})` acts jointly
  continuously on {forward_lean}`OnePoint 𝕜`.
* {forward}`OnePoint.isOpen_setOf_psl_smul_ne_infty`: the Möbius transformations sending a given
  point to a finite point form an open set.
* {forward}`OnePoint.exists_tendsto_psl_smul_of_tendsto_cocompact`: a sequence of Möbius
  transformations escaping to infinity has a subsequence converging to a constant $`b` away from a
  point $`a`, even along moving points.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81,
  Springer, 1981, §§1–2.
* A. Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer, 1983
  (sequences of Möbius transformations).
-/

public section

open Filter Topology Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- *The Möbius action of $`\operatorname{GL}(2, \mathbb{k})` on the projective line is jointly
continuous*: the point $`g \cdot z` of {lean}`OnePoint 𝕜` depends continuously on the pair
$`(g, z)`, including at $`\infty`. -/
instance instContinuousSMulGL : ContinuousSMul (GL (Fin 2) 𝕜) (OnePoint 𝕜) :=
  (diffeomorphProjectivization 𝕜 0).toHomeomorph.isInducing.continuousSMul continuous_id
    fun {_ x} ↦ by simpa using equivProjectivization_smul x

/-- *The Möbius action of $`\operatorname{PSL}(2, \mathbb{k})` on the projective line is jointly
continuous*, for the quotient topology of
$`\operatorname{PSL}(2, \mathbb{k}) = \operatorname{SL}(2, \mathbb{k}) / \{\pm 1\}`. For
$`\mathbb{k} = \mathbb{C}` this is the continuous action of $`\operatorname{PSL}(2, \mathbb{C})` on
the Riemann sphere. -/
instance instContinuousSMulPSL : ContinuousSMul PSL(2, 𝕜) (OnePoint 𝕜) :=
  (diffeomorphProjectivization 𝕜 0).toHomeomorph.isInducing.continuousSMul continuous_id
    fun {_ x} ↦ by simpa using equivProjectivization_psl_smul x

/-- The Möbius transformations sending a point {lean}`x` to a finite point form an open subset of
$`\operatorname{PSL}(2, \mathbb{k})`: the preimage of the open complement of $`\infty` under the
continuous orbit map. -/
theorem isOpen_setOf_psl_smul_ne_infty (x : OnePoint 𝕜) :
    IsOpen {g : PSL(2, 𝕜) | g • x ≠ (∞ : OnePoint 𝕜)} :=
  isClosed_infty.isOpen_compl.preimage
    (continuous_id.smul continuous_const : Continuous fun g : PSL(2, 𝕜) ↦ g • x)

/-- *Escaping sequences of Möbius transformations.* If a sequence $`g(n)` of Möbius transformations
leaves every compact subset of $`\operatorname{PSL}(2, \mathbb{k})`, a subsequence converges to a
constant $`b` away from a point $`a`, even along moving points: whenever $`z n \to z_0 \ne a`, the
points $`g(\varphi(n)) \cdot z(n)` converge to $`b`. -/
theorem exists_tendsto_psl_smul_of_tendsto_cocompact {g : ℕ → PSL(2, 𝕜)}
    (hg : Tendsto g atTop (cocompact PSL(2, 𝕜))) :
    ∃ (φ : ℕ → ℕ) (a b : OnePoint 𝕜), StrictMono φ ∧
      ∀ ⦃z : ℕ → OnePoint 𝕜⦄ ⦃z₀ : OnePoint 𝕜⦄, z₀ ≠ a → Tendsto z atTop (𝓝 z₀) →
        Tendsto (fun n ↦ g (φ n) • z n) atTop (𝓝 b) := by
  choose A hA using fun n ↦ QuotientGroup.mk_surjective (g n)
  obtain ⟨m, φ, B, hφ, hB, hdet, hCB⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.exists_tendsto_inv_smul_of_tendsto_cocompact hg hA
  obtain ⟨a, b, ha, hb⟩ := Projectivization.exists_mk_eq_and_mk_mulVec_eq_of_det_eq_zero hB hdet
  let e := (diffeomorphProjectivization 𝕜 0).toHomeomorph
  refine ⟨φ, e.symm a, e.symm b, hφ, fun z z₀ hz₀ hz ↦ ?_⟩
  -- On the projective line the transformations act through the matrices `A n`, and
  -- `(m n)⁻¹ • A n → B`, so `Projectivization.tendsto_smul_of_tendsto_smul_coe` applies.
  have hBz : B *ᵥ (e z₀).rep ≠ 0 := fun h ↦ hz₀ <| by
    rw [← (ha _ (e z₀).rep_ne_zero).1 h, Projectivization.mk_rep, Homeomorph.symm_apply_apply]
  have hlim := Projectivization.tendsto_smul_of_tendsto_smul_coe
    (C := fun n ↦ (A (φ n) : GL (Fin 2) 𝕜)) (c := fun n ↦ (m (φ n))⁻¹) hCB
    ((e.continuous.tendsto z₀).comp hz)
    ((Projectivization.mem_linearProjectionDomain_iff _).2 hBz)
  have hlp : Projectivization.linearProjection B.mulVecLin (e z₀) = b := by
    rw [← Projectivization.mk_rep (e z₀), Projectivization.linearProjection_mk _ _ hBz]
    exact hb _ hBz
  rw [hlp] at hlim
  refine ((e.symm.continuous.tendsto b).comp hlim).congr fun n ↦ ?_
  simp only [Function.comp_apply, ← hA (φ n)]
  exact e.injective (by simpa [e] using (equivProjectivization_smul (z n)).symm)

end OnePoint
