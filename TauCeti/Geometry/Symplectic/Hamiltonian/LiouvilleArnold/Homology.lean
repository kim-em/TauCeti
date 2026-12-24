/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Arnold
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# The first homology of a regular Liouville torus is its period lattice

Let $`\sigma` be a symplectic form on a boundaryless manifold $`M` of dimension $`2n`, and let
$`F : M \to (\iota \to \mathbb{R})`, $`|\iota| = n`, be a smooth family of pairwise
Poisson-commuting functions with complete Hamiltonian vector fields. Their flows generate an action
$`v \cdot y` of $`\iota \to \mathbb{R}` on $`M`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`). Let $`L` be the connected
component of $`x` in its level $`F^{-1}(F x)`, and suppose every point of $`L` is a regular point of
$`F`. Then the stabilizer $`\Lambda` of $`x` is discrete and the orbit map $`v \mapsto v \cdot x`
identifies $`(\iota \to \mathbb{R}) / \Lambda` with $`L`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerHomeomorph`). This file
identifies the first integral singular homology of $`L` with $`\Lambda`:

$`H_1(L; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`).

The orbit map descends to a homeomorphism from the orbit space of translation by $`\Lambda` onto
$`L`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`);
this orbit space is the model of $`(\iota \to \mathbb{R}) / \Lambda` on which
{name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` computes first homology, and the isomorphism
is that computation transported along the homeomorphism by
{name}`AddSubgroup.firstHomologyEquivOfHomeomorph`. This is built the same way as
{name (scope := "TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Homology")}`TauCeti.lieExpFirstHomologyEquiv`
for the first homology of a connected commutative Lie group, with the orbit map
$`v \mapsto v \cdot x` in place of the exponential.

The class of a loop $`\gamma` in $`L` goes to $`\Gamma 1 - \Gamma 0` for any continuous
$`\Gamma : [0, 1] \to \iota \to \mathbb{R}` with $`\gamma t = \Gamma t \cdot x`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass)}`hamiltonianFlowFirstHomologyEquiv_loopClass`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsSymplectic`). In particular each period
$`l \in \Lambda` is the class of its _period loop_ $`t \mapsto (t l) \cdot x`, which flows along the
joint Hamiltonian flow for the time vector $`l` and returns to $`x`
({forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowPeriodLoop`,
{forward (full := TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_symm_apply)}`hamiltonianFlowFirstHomologyEquiv_symm_apply`).
So the classes of the period loops of a basis of $`\Lambda` form a basis of $`H_1(L; \mathbb{Z})`.
When $`L` is compact, $`\Lambda` is a full lattice of rank $`n`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowStabilizer`), and
$`H_1(L; \mathbb{Z})` has rank $`n`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowFirstHomology)}`finrank_hamiltonianFlowFirstHomology`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsSymplectic`): the homology half of the
Liouville–Arnold theorem.

Through this identification a first homology class of a fibre of an integrable system is a period
of the flow action, so classes in different fibres can be compared through the period lattices.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so $`M` and
$`\iota` are types in {lean}`Type`.

## Main declarations

* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`:
  the homeomorphism from the orbit space of translation by $`\Lambda` onto $`L`,
  $`[v] \mapsto v \cdot x`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`: the isomorphism
  $`H_1(L; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_singularHomologyMap`:
  on classes carried from the orbit space, the isomorphism is
  {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`: the
  period displacement of a loop written through the flow action.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowPeriodLoop`: the loop
  $`t \mapsto (t l) \cdot x` of a period $`l`.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_symm_apply`: a
  period is the class of its period loop.
* {forward}`TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowFirstHomology`: for compact
  $`L`, the first homology has rank $`n`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (compact connected regular levels are tori).
* J. J. Duistermaat, _On global action-angle coordinates_, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice and the homology of the Liouville tori).
* A. Hatcher, _Algebraic Topology_, Theorem 2A.1 for the Hurewicz isomorphism in degree one.
-/

public section

noncomputable section

open Set Module TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))

include hσ hF hcomm hc

/-! ### The orbit space of translation by the stabilizer -/

/-- Two vectors move {lean}`x` to the same point exactly when they lie in one orbit of translation
by the stabilizer of {lean}`x`. -/
private theorem hamiltonianFlowAction_apply_eq_iff_mem_orbit {x : M} (v w : ι → ℝ) :
    (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x =
        (hσ.hamiltonianFlowAction hF hcomm hc w).toMul x ↔
      v ∈ AddAction.orbit (hσ.hamiltonianFlowStabilizer hF hcomm hc x) w := by
  rw [AddAction.mem_orbit_iff, hσ.hamiltonianFlowAction_apply_eq_iff hF hcomm hc]
  constructor
  · intro h
    refine ⟨⟨v - w, ?_⟩, by rw [AddSubgroup.vadd_def, vadd_eq_add, sub_add_cancel]⟩
    simpa only [neg_add_eq_sub, neg_sub] using neg_mem h
  · rintro ⟨l, rfl⟩
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, neg_add_rev, neg_add_cancel_comm] using
      neg_mem l.property

/-- *A regular connected component of a level is the orbit space of translation by the stabilizer.*
On a manifold of dimension $`2 \cdot |\iota|`, if every point of the connected component $`L` of
{lean}`x` in its level $`F^{-1}(F x)` is a regular point of {lean}`F`, the orbit map
$`v \mapsto v \cdot x` descends to a homeomorphism from the orbit space of the translation action of
the stabilizer $`\Lambda` of {lean}`x` on $`\iota \to \mathbb{R}` onto $`L`
({forward (full := TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk)}`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk`).
This orbit space is the model of $`(\iota \to \mathbb{R}) / \Lambda` used by
{name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`.
-/
def orbitRelQuotientHamiltonianFlowStabilizerHomeomorph (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    AddAction.orbitRel.Quotient (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ) ≃ₜ
      connectedComponentIn (F ⁻¹' {F x}) x :=
  -- The orbit map onto `L` is the quotient map `ι → ℝ → (ι → ℝ) ⧸ Λ` followed by the
  -- homeomorphism of `(ι → ℝ) ⧸ Λ` with `L`.
  ((hσ.quotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg).isQuotientMap.comp
      (QuotientAddGroup.isQuotientMap_mk _)).addOrbitRelQuotientHomeomorph
    fun v w ↦ by
      rw [Function.comp_apply, Function.comp_apply, Subtype.ext_iff,
        coe_quotientHamiltonianFlowStabilizerHomeomorph_mk,
        coe_quotientHamiltonianFlowStabilizerHomeomorph_mk]
      exact hσ.hamiltonianFlowAction_apply_eq_iff_mem_orbit hF hcomm hc v w

/-- {name}`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` sends the orbit of {lean}`v` to
$`v \cdot x`. -/
@[simp]
theorem coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (v : ι → ℝ) :
    (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg
        (Quotient.mk _ v) : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x := by
  rw [orbitRelQuotientHamiltonianFlowStabilizerHomeomorph,
    Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph_mk, Function.comp_apply,
    coe_quotientHamiltonianFlowStabilizerHomeomorph_mk]

/-! ### First homology -/

/-- *The first homology of a regular Liouville torus is its period lattice.* On a manifold of
dimension $`2 \cdot |\iota|`, if every point of the connected component $`L` of {lean}`x` in its
level $`F^{-1}(F x)` is a regular point of {lean}`F`, the first singular homology of $`L` with
integer coefficients is the stabilizer $`\Lambda` of {lean}`x` under the Hamiltonian flow action. It
is {name}`AddSubgroup.firstHomologyEquivOfHomeomorph` for
{name}`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`: first homology transported to the orbit
space of translation by $`\Lambda`, where {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`
identifies it with $`\Lambda`. The stabilizer of a regular point is discrete
({name}`discreteTopology_hamiltonianFlowStabilizer`), which supplies the discreteness hypothesis of
{name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
def hamiltonianFlowFirstHomologyEquiv (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1 ≃ₗ[ℤ]
      hσ.hamiltonianFlowStabilizer hF hcomm hc x :=
  haveI := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  (hσ.hamiltonianFlowStabilizer hF hcomm hc x).firstHomologyEquivOfHomeomorph
    (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg)

/-- {name}`hamiltonianFlowFirstHomologyEquiv` moves a class to the orbit space along the inverse of
{name}`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` and applies
{name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. The right-hand side needs the
stabilizer to be discrete, which {name}`discreteTopology_hamiltonianFlowStabilizer` derives from
{lean}`hreg`. -/
theorem hamiltonianFlowFirstHomologyEquiv_apply (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (c : ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg c =
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1
          (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
            hreg).symm.toContinuousMap c) :=
  AddSubgroup.firstHomologyEquivOfHomeomorph_apply _ _ c

/-- On a class carried from the orbit space by
{name}`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`,
{name}`hamiltonianFlowFirstHomologyEquiv` is {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`.
-/
@[simp]
theorem hamiltonianFlowFirstHomologyEquiv_singularHomologyMap
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ)))).homology 1) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (ContinuousMap.singularHomologyMap ℤ 1
          (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
            hreg).toContinuousMap c) =
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv c :=
  AddSubgroup.firstHomologyEquivOfHomeomorph_singularHomologyMap _ _ c

/-- *Period displacement.* The homology class of a loop {lean}`γ` in the regular component $`L` of
{lean}`x` corresponds to {lean}`Γ 1 - Γ 0`, for any continuous
$`\Gamma : [0, 1] \to \iota \to \mathbb{R}` with $`\gamma t = \Gamma t \cdot x`. -/
theorem hamiltonianFlowFirstHomologyEquiv_loopClass (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    {y : connectedComponentIn (F ⁻¹' {F x}) x} (γ : Path y y) (Γ : C(unitInterval, ι → ℝ))
    (hΓ : ∀ t, (hσ.hamiltonianFlowAction hF hcomm hc (Γ t)).toMul x = γ t) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x)) γ)) :
          ι → ℝ) = Γ 1 - Γ 0 := by
  have := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  exact AddSubgroup.firstHomologyEquivOfHomeomorph_loopClass _ _ γ Γ fun t ↦ Subtype.ext <| by
    rw [coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk, hΓ]

/-! ### Period loops -/

/-- The *period loop* of a period {lean}`l` of {lean}`x`: the loop $`t \mapsto (t l) \cdot x`,
$`0 \le t \le 1`, in the connected component $`L` of {lean}`x` in its level, which follows the joint
Hamiltonian flow for the time vector $`t l` and returns to {lean}`x` at $`t = 1` because {lean}`l`
lies in the stabilizer of {lean}`x`. Its homology class is {lean}`l`
({forward}`hamiltonianFlowFirstHomologyEquiv_symm_apply`). -/
def hamiltonianFlowPeriodLoop (x : M) (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    Path (⟨x, mem_connectedComponentIn (mem_singleton _)⟩ : connectedComponentIn (F ⁻¹' {F x}) x)
      ⟨x, mem_connectedComponentIn (mem_singleton _)⟩ where
  toFun t := ⟨(hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x,
    hσ.hamiltonianFlowAction_apply_mem_connectedComponentIn hF hcomm hc x _⟩
  continuous_toFun :=
    ((hσ.continuous_hamiltonianFlowAction_apply hF hcomm hc x).comp
      (continuous_subtypeVal.smul continuous_const)).subtype_mk _
  source' := Subtype.ext (by
    simp only [Icc.coe_zero, zero_smul, hσ.hamiltonianFlowAction_zero_apply hF hcomm hc])
  target' := Subtype.ext (by
    simp only [Icc.coe_one, one_smul]
    exact (hσ.mem_hamiltonianFlowStabilizer hF hcomm hc).1 l.property)

@[simp]
theorem coe_hamiltonianFlowPeriodLoop_apply (x : M)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) (t : unitInterval) :
    (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l t : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x :=
  (rfl)

/-- The class of the period loop of {lean}`l` corresponds to {lean}`l`. -/
theorem hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
            (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l))) = l := by
  refine Subtype.ext ((hσ.hamiltonianFlowFirstHomologyEquiv_loopClass hF hcomm hc hdim hreg _
    ⟨fun t ↦ (t : ℝ) • (l : ι → ℝ), continuous_subtypeVal.smul continuous_const⟩
    fun t ↦ rfl).trans ?_)
  simp

/-- *A period is the class of its period loop.* The inverse of
{name}`hamiltonianFlowFirstHomologyEquiv` sends a period {lean}`l` of {lean}`x` to the class of the
loop $`t \mapsto (t l) \cdot x`. -/
theorem hamiltonianFlowFirstHomologyEquiv_symm_apply (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).symm l =
      H₁AddEquivHomology ℤ _
        (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
          (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l)) := by
  rw [LinearEquiv.symm_apply_eq, hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop]

/-- *The first homology of a compact regular Liouville torus has rank $`n`.* On a manifold of
dimension $`2 \cdot |\iota|`, if the connected component $`L` of {lean}`x` in its level
$`F^{-1}(F x)` is compact and consists of regular points of {lean}`F`, then $`H_1(L; \mathbb{Z})`
has rank $`|\iota|`. -/
theorem finrank_hamiltonianFlowFirstHomology (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    finrank ℤ
        (((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) =
      Fintype.card ι :=
  have := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).finrank_eq.trans
    (hσ.finrank_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hL)

end IsSymplectic

end SmoothTwoForm

end TauCeti
