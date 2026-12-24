/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbits of the Lie group $`U(n)`

A coadjoint orbit of a Lie group $`G` is the homogeneous manifold $`G / G_{\nu}` of
{module}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit`, modelled on a space of
dimension $`\dim \mathfrak{g} - \dim \mathfrak{g}_{\nu}`. For the unitary group
$`U(n) = \operatorname{unitary}(\operatorname{Matrix}(\iota, \iota, \mathbb{C}))`, with its native
Lie-group structure, this file computes these orbits in the matrix model $`\mathfrak{u}(n)` of
{module}`TauCeti.Algebra.Lie.Unitary` and {module}`TauCeti.Geometry.Symplectic.Coadjoint.Unitary`,
through the identification {name}`TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of $`U(n)` with
$`\mathfrak{u}(n)`.

Every functional on the Lie algebra of $`U(n)` is $`\nu \circ e` for a functional $`\nu` on
$`\mathfrak{u}(n)`, where $`e` is that identification, and the coadjoint action of the Lie group is
the matrix coadjoint representation
({name}`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`). Hence:

* the coadjoint stabilizer of $`\langle H, \cdot\rangle \circ e`, for the trace pairing
  $`\langle H, X\rangle = -i tr(H X)` with a Hermitian matrix $`H`, is the commutant of $`H` in
  $`U(n)` ({forward}`TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff`);
* the orbit manifold $`U(n) / U(n)_{\nu \circ e}` has the dimension of the tangent model
  $`\mathfrak{u}(n) / \mathfrak{u}(n)_{\nu}` of the matrix model
  ({forward}`TauCeti.finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv`).

For the diagonal covector $`\langle\operatorname{diag}(s), \cdot\rangle`
({name}`TauCeti.unitaryTorusDualInclusion`) the orbit manifold therefore has dimension the number of
ordered pairs $`(j, k)` with $`s_j \ne s_k`
({forward}`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp`). Through a
rank-one diagonal covector, the orbit of a rank-one projector, it has dimension $`2(n - 1)`, that of
$`\mathbb{C}P^{n-1}`, and through a covector with pairwise distinct entries it has dimension
$`n(n - 1)`: for $`U(3)`, the orbits through $`\operatorname{diag}(1, 0, 0)` and
$`\operatorname{diag}(1, 0, -1)` are four- and six-dimensional.

## Main results

* {forward}`TauCeti.mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff`: the
  coadjoint stabilizer of $`\langle H, \cdot\rangle` in the Lie group $`U(n)` is the commutant of
  $`H`.
* {forward}`TauCeti.finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv`: the orbit
  manifold of the Lie group has the dimension of the matrix tangent model.
* {forward}`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp`,
  {forward}`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp`,
  {forward}`TauCeti.finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp_of_injective`:
  the dimensions of the orbits through diagonal covectors, rank-one covectors and regular covectors.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Chapter 1 (coadjoint orbits of $`U(n)`).
-/

public section

noncomputable section

open Manifold Module
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The coadjoint stabilizers of the Lie group $`U(n)` are commutants.* Reading the trace pairing
$`\langle H, X\rangle = -i tr(H X)` with a Hermitian matrix {lean}`H` on the Lie algebra of $`U(n)`
through {name}`TauCeti.unitaryLieAlgebraEquiv`, a unitary matrix {lean}`U` fixes it under the
coadjoint action of the Lie group $`U(n)` exactly when {lean}`U` commutes with {lean}`H`. -/
theorem mem_stabilizer_coadjointRepresentation_unitaryTracePairing_comp_iff
    {U : unitary (Matrix ι ι ℂ)} {H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)} :
    U ∈ (Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
        (unitary (Matrix ι ι ℂ))).stabilizer
        (unitaryTracePairing ι H ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) ↔
      (U : Matrix ι ι ℂ) * H = H * U := by
  rw [Representation.mem_stabilizer, coadjointRepresentation_comp_unitaryLieAlgebraEquiv,
    LinearMap.cancel_right (unitaryLieAlgebraEquiv ι).toLinearEquiv.surjective,
    ← Representation.mem_stabilizer]
  exact mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff

/-- *The coadjoint orbits of $`U(n)` have the dimension of the matrix tangent model.* For a
functional {lean}`ν` on $`\mathfrak{u}(n)`, the orbit manifold $`U(n) / U(n)_{\nu \circ e}` of the
Lie group $`U(n)`, where $`e` is the identification {name}`TauCeti.unitaryLieAlgebraEquiv` of its
Lie algebra with $`\mathfrak{u}(n)`, is modelled on a space of the dimension of
$`\mathfrak{u}(n) / \mathfrak{u}(n)_{\nu}`. -/
theorem finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv
    (ν : Dual ℝ (unitaryLieAlgebra ι)) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (ν ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      finrank ℝ (unitaryLieAlgebra ι ⧸
        (lieAnnihilator ℝ (unitaryLieAlgebra ι) ν).toSubmodule) := by
  rw [Module.Dual.finrank_quotientModelSpace_eq_finrank_quotient_lieAnnihilator]
  exact (Module.Dual.quotientLieAnnihilatorEquiv ν (unitaryLieAlgebraEquiv ι).surjective
    (by ext; simp)).finrank_eq

variable (s : ι → ℝ)

/-- *The dimension of a coadjoint orbit of the Lie group $`U(n)`.* The orbit manifold of $`U(n)`
through the diagonal covector $`\langle\operatorname{diag}(s), \cdot\rangle`, read on the Lie
algebra of $`U(n)` through {name}`TauCeti.unitaryLieAlgebraEquiv`, has dimension the number of
ordered pairs $`(j, k)` with $`s_j \ne s_k`. If the distinct values of {lean}`s` have multiplicities
$`m_1, \ldots, m_r`, this is $`n^2 - \sum_i m_i^2`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card {p : ι × ι // s p.1 ≠ s p.2} := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion]

/-- *The orbit of a rank-one projector is $`2(n - 1)`-dimensional.* For $`a \ne 0`, the orbit
manifold of the Lie group $`U(n)` through
$`\langle\operatorname{diag}(0, \ldots, a, \ldots, 0), \cdot\rangle` has dimension $`2(n - 1)`, the
dimension of $`\mathbb{C}P^{n-1}`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_single_comp (i : ι)
    {a : ℝ} (ha : a ≠ 0) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι (Pi.single i a) ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      2 * (Fintype.card ι - 1) := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_single i ha]

/-- *The regular coadjoint orbits of the Lie group $`U(n)` have dimension $`n(n - 1)`.* For pairwise
distinct $`s_1, \ldots, s_n`, the orbit manifold of $`U(n)` through
$`\langle\operatorname{diag}(s), \cdot\rangle` has dimension $`n(n - 1)`, twice the number of
positive roots; for $`U(3)` and $`s = (1, 0, -1)` this is $`6`. -/
theorem finrank_quotientModelSpace_stabilizer_unitaryTorusDualInclusion_comp_of_injective
    (hs : Function.Injective s) :
    finrank ℝ (Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ))
        ((Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ))
          (unitary (Matrix ι ι ℂ))).stabilizer
          (unitaryTorusDualInclusion ι s ∘ₗ
            (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap))) =
      Fintype.card ι * (Fintype.card ι - 1) := by
  rw [finrank_quotientModelSpace_stabilizer_comp_unitaryLieAlgebraEquiv,
    finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective s hs]

end TauCeti
