/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Group homomorphisms induced by continuous representations

A group representation $`\pi`, a {name}`ContRepresentation` of $`G` on $`V` over $`\mathbb{k}`, maps
every group element to an invertible continuous linear operator, giving a monoid homomorphism
{name}`MonoidHom.toHomUnits` of {name}`ContRepresentation.toMonoidHom` $`\pi` from $`G` to the
{name}`Units` of the continuous $`\mathbb{k}`-linear operators on $`V`. Over a normed field
$`\mathbb{k}`, equipping the
space of continuous $`\mathbb{k}`-linear operators on $`V` with the topology of bounded convergence
makes the map {name}`MonoidHom.toHomUnits` of {name}`ContRepresentation.toMonoidHom` $`\pi`
continuous whenever both $`\pi` and inversion on $`G` are continuous, yielding
{forward}`ContRepresentation.toUnitsContinuousMonoidHom`.

When $`V` is a normed space over a nontrivially normed field $`\mathbb{k}` that is a normed
$`\mathbb{R}`-algebra, the integer homogeneity of the operator norm implies that any group admitting
an injective representation continuous at $`1` has no small subgroups
({forward}`ContRepresentation.hasNoSmallSubgroups_of_injective`), without assuming continuity of
group multiplication or inversion. For the same reason a representation of a profinite group on such
a space is continuous exactly when its kernel is open
({forward}`ContRepresentation.continuous_iff_isOpen_ker`); in particular, a continuous complex
representation of a profinite group, such as an absolute Galois group, factors through a finite
quotient.

For the corresponding homomorphisms from unitary representations into the submonoid {name}`unitary`
of continuous $`\mathbb{k}`-linear operators on $`V`, the subgroup {name}`unitarySubgroup` of the
units of continuous $`\mathbb{k}`-linear operators on $`V`, and the unitary group of matrices
indexed by $`\iota` over $`\mathbb{k}`, see
{module -checked}`TauCeti.RepresentationTheory.Continuous.Unitary.Hom`.

## Main definitions and results

* {forward}`ContRepresentation.continuous_toHomUnits`,
  {forward}`ContRepresentation.toUnitsContinuousMonoidHom`: continuity of
  {name}`MonoidHom.toHomUnits` of {name}`ContRepresentation.toMonoidHom` $`\pi` and its bundled
  continuous homomorphism into the {name}`Units` of the continuous $`\mathbb{k}`-linear operators
  on $`V`.
* {forward}`ContRepresentation.hasNoSmallSubgroups_of_injective`: a group with an injective
  representation on a normed space over a nontrivially normed field that is a normed
  $`\mathbb{R}`-algebra, continuous at $`1`, has no small subgroups.
* {forward}`ContRepresentation.continuous_iff_isOpen_ker`: a representation of a profinite group on
  a normed space over such a field is continuous if and only if its kernel is open.

## References

* H. Darmon, F. Diamond and R. Taylor, _Fermat's Last Theorem_, §2.1, p. 53.
-/

public section

namespace ContRepresentation

section TopologicalVectorSpace

variable {𝕜 G V : Type*} [NormedField 𝕜] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module 𝕜 V]

/-- When inversion on {lean}`G` is continuous, continuity of {lean}`π` implies continuity of
{lean}`π.toMonoidHom.toHomUnits`. -/
theorem continuous_toHomUnits [TopologicalSpace G] [ContinuousInv G]
    {π : ContRepresentation 𝕜 G V} (hπ : Continuous π) :
    Continuous π.toMonoidHom.toHomUnits :=
  (MonoidHom.continuous_iff_continuous_val _).2 hπ

/-- A continuous group representation on a topological vector space over a normed field, bundled as
a continuous group homomorphism into {lean}`(V →L[𝕜] V)ˣ`. -/
def toUnitsContinuousMonoidHom [TopologicalSpace G] [ContinuousInv G]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) : G →ₜ* (V →L[𝕜] V)ˣ :=
  ⟨π.toMonoidHom.toHomUnits, π.continuous_toHomUnits hπ⟩

/-- Evaluation of {name}`ContRepresentation.toUnitsContinuousMonoidHom`. -/
@[simp]
theorem coe_toUnitsContinuousMonoidHom [TopologicalSpace G] [ContinuousInv G]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) :
    ⇑(π.toUnitsContinuousMonoidHom hπ) = π.toMonoidHom.toHomUnits :=
  (rfl)

/-- On a zero space every group element acts trivially. -/
theorem ker_eq_top_of_subsingleton [Subsingleton V] (π : ContRepresentation 𝕜 G V) :
    π.toMonoidHom.ker = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)

end TopologicalVectorSpace

section NormedSpace

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- *Any group admitting an injective representation on a normed space, continuous at $`1`, over a
nontrivially normed field that is a normed $`\mathbb{R}`-algebra has no small subgroups.* Neither
continuity of multiplication nor continuity of inversion on {lean}`G` is needed. -/
theorem hasNoSmallSubgroups_of_injective [TopologicalSpace G]
    (π : ContRepresentation 𝕜 G V) (hπ_cont : ContinuousAt π 1) (hπ_inj : Function.Injective π) :
    TauCeti.HasNoSmallSubgroups G := by
  refine TauCeti.HasNoSmallSubgroups.of_forall_pow_mem
    ⟨(fun g ↦ ‖π g - 1‖) ⁻¹' Set.Iio (1 / 2), ?_, fun g hg ↦ ?_⟩
  · have hcont : ContinuousAt (fun g ↦ ‖π g - 1‖) 1 :=
      continuous_norm.continuousAt.comp (hπ_cont.sub continuousAt_const)
    exact hcont.preimage_mem_nhds (by simpa using Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))
  · refine hπ_inj ?_
    rw [map_one]
    refine TauCeti.eq_one_of_forall_norm_pow_sub_one_le one_half_lt_one fun n ↦ ?_
    have hn : ‖π (g ^ n) - 1‖ < 1 / 2 := hg n
    rw [map_pow] at hn
    exact hn.le

/-- *A representation of a profinite group on a normed space is continuous if and only if its kernel
is open*, for the operator-norm topology on {lean}`V →L[𝕜] V` and a nontrivially normed field
{lean}`𝕜` that is a normed $`\mathbb{R}`-algebra, such as $`\mathbb{R}` or $`\mathbb{C}`. A
continuous representation kills every subgroup in a small enough neighbourhood of $`1`, since
{lean}`(V →L[𝕜] V)ˣ` has no small subgroups, and a profinite group has an open subgroup in every
neighbourhood of $`1`. Conversely, a homomorphism with open kernel is locally constant. Over a
nonarchimedean field such as $`\mathbb{Q}_p` the forward direction fails: $`\mathbb{Z}_p` acts
continuously on $`\mathbb{Q}_p` by $`a \mapsto (1 + p)^a`, with trivial kernel. -/
theorem continuous_iff_isOpen_ker [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (π : ContRepresentation 𝕜 G V) :
    Continuous π ↔ IsOpen (π.toMonoidHom.ker : Set G) := by
  refine ⟨fun hπ ↦ ?_, π.toMonoidHom.continuous_of_isOpen_ker⟩
  rw [← MonoidHom.ker_toHomUnits]
  exact (π.toUnitsContinuousMonoidHom hπ).isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace

end NormedSpace

end ContRepresentation
