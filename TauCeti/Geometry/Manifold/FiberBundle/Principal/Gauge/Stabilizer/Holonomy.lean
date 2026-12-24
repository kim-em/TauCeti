/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Holonomy
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of a connection is the centralizer of its holonomy

Let $`A` be a connection form on a smooth principal $`G`-bundle $`P \to B` over a connected
finite-dimensional base without boundary, and fix a point $`x_0` of the total space over $`b_0`. The
stabilizer of $`A` in the gauge group ({name}`TauCeti.PrincipalBundle.gaugeStabilizer` A) embeds in
$`G` by evaluation at $`x_0` ({name}`TauCeti.PrincipalBundle.evalGaugeStabilizer`,
{name}`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`), and its values
commute with every holonomy $`\operatorname{hol}_{x_0}(\gamma)` of $`A` along a $`C^2` loop
$`\gamma` at $`b_0`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`). This
file proves the converse: every element of $`G` commuting with all these holonomies is the value at
$`x_0` of a gauge transformation fixing $`A`. So the image of the stabilizer under evaluation at
$`x_0` is exactly the centralizer of the set of holonomies based at $`x_0`
({name}`TauCeti.PrincipalBundle.holonomySet`,
{forward}`TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`), and evaluation is an
isomorphism of the stabilizer onto that centralizer
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`).

*The gauge transformation.* Let $`g` centralize the holonomies at $`x_0`. Then conjugation by $`g`
fixes every holonomy of $`A` at $`x_0`, so $`A` and $`A` itself have holonomies at $`x_0` conjugate
by $`g`, and the comparison of connections through their holonomies
({name}`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`)
gives a gauge function $`u` with $`u(x_0) = g` and $`u^{-1} \cdot A = A`. The Lie algebra version,
the identification of the parallel sections of the adjoint bundle with the holonomy invariants of
the Lie algebra, is in
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`: the values at
  $`x_0` of the gauge transformations fixing $`A` are exactly the elements of $`G` commuting with
  every holonomy of $`A` based at $`x_0`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`: evaluation at
  $`x_0` is an isomorphism of the stabilizer of $`A` onto that centralizer.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the stabilizer of a
  connection as the centralizer of its holonomy).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §7 (parallel sections and the centralizer of the holonomy group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

/-! ### The stabilizer and the centralizer of the holonomy -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [PreconnectedSpace B] [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- *Every element centralizing the holonomy at {lean}`x₀` is the value at {lean}`x₀` of a gauge
transformation fixing {lean}`A`*: conjugation by such an element fixes the holonomies of {lean}`A`
at {lean}`x₀`. -/
private theorem exists_mem_gaugeStabilizer_apply_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {g : G} (hg : ∀ h ∈ holonomySet A x₀, h * g = g * h) :
    ∃ u ∈ gaugeStabilizer A, (u : ManifoldTotalSpace G P → G) x₀ = g := by
  obtain ⟨u, hux₀, hu⟩ := hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA fun γ s t hγ hs hts ↦
    by rw [mul_assoc, hg _ (mem_holonomySet.2 ⟨γ, s, t, hγ, hs, hts, rfl⟩), inv_mul_cancel_left]
  exact ⟨u, by rw [mem_gaugeStabilizer_iff, ← inv_smul_eq_mpullback, hu], hux₀⟩

/-- *The stabilizer of a connection is the centralizer of its holonomy.* Over a connected
finite-dimensional base without boundary, the values at a point {lean}`x₀` of the total space of the
gauge transformations fixing a connection form {lean}`A` are exactly the elements of {lean}`G`
commuting with every holonomy of {lean}`A` along a $`C^2` loop based at the base point of
{lean}`x₀`. -/
theorem range_evalGaugeStabilizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer A x₀).range = Subgroup.centralizer (holonomySet A x₀) := by
  ext g
  rw [MonoidHom.mem_range, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨u, rfl⟩ _ hh
    obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
    rw [evalGaugeStabilizer_apply]
    exact (hA.commute_holonomy_of_mem_gaugeStabilizer u.property hγ hs.symm hts).eq.symm
  · intro hg
    obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA hg
    exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- *Evaluation identifies the stabilizer of a connection with the centralizer of its holonomy.*
Over a connected finite-dimensional base without boundary, evaluation at a point {lean}`x₀` of the
total space is an isomorphism from the stabilizer of a connection form {lean}`A` in the gauge group
onto the centralizer in {lean}`G` of the holonomies of {lean}`A` along $`C^2` loops based at the
base point of {lean}`x₀`. -/
def gaugeStabilizerEquivCentralizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    gaugeStabilizer A ≃* Subgroup.centralizer (holonomySet A x₀) :=
  (MonoidHom.ofInjective (hA.evalGaugeStabilizer_injective x₀)).trans
    (MulEquiv.subgroupCongr (hA.range_evalGaugeStabilizer x₀))

/-- The isomorphism of the stabilizer with the centralizer of the holonomy is evaluation at
{lean}`x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (u : gaugeStabilizer A) :
    (hA.gaugeStabilizerEquivCentralizer x₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  simp [gaugeStabilizerEquivCentralizer, MonoidHom.ofInjective_apply]

/-- The gauge transformation fixing {lean}`A` attached to an element {lean}`g` of the centralizer of
the holonomy takes the value {lean}`g` at {lean}`x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_symm_apply_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (g : Subgroup.centralizer (holonomySet A x₀)) :
    (((hA.gaugeStabilizerEquivCentralizer x₀).symm g : gaugeGroup G P IB IG) :
      ManifoldTotalSpace G P → G) x₀ = g := by
  rw [← gaugeStabilizerEquivCentralizer_apply hA, MulEquiv.apply_symm_apply]

end IsConnectionForm

end PrincipalBundle

end TauCeti
