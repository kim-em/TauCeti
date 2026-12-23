/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.Sobolev.LipschitzDomain.BoundaryPart
import TauCeti.Analysis.InnerProductSpace.Variational.Lifting
import TauCeti.Analysis.Variational.QuadraticEnergy
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The mixed boundary value problem in the coercive case

Let $`\Omega` be an open set, $`\Gamma` a set, typically a part of the boundary, and
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` a divergence-form operator with
energy form $`B` ({name}`TauCeti.PDE.energyFormH1`). For $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak form of the mixed problem asks for
$`u \in H^1(\Omega)` with

$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`,

where $`H^1_{\Gamma}(\Omega)` is the space {name}`TauCeti.W1pVanishingOn` of Sobolev functions
vanishing on $`\Gamma`. The Dirichlet condition $`u = g` on $`\Gamma` is carried by membership of
$`u - g` in $`H^1_{\Gamma}(\Omega)`. Nothing is imposed on the rest of the boundary: testing against
all of $`H^1_{\Gamma}(\Omega)` makes the conormal derivative there the natural boundary condition,
and a prescribed conormal derivative $`h` enters through $`\mathcal{l}`, as $`v \mapsto \int h v`
over the boundary (see the section on interior and conormal data below). For $`\Gamma` the whole
frontier this is the Dirichlet problem, and for $`\Gamma = \emptyset` the Neumann problem.

## Coercivity and Lax–Milgram

When $`B` is coercive on $`H^1_{\Gamma}(\Omega)`, the problem has exactly one solution, for every
$`g` and $`\mathcal{l}`
({forward}`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq`). It is
Lax–Milgram on the closed subspace $`H^1_{\Gamma}(\Omega)` applied to $`u - g`, with forcing
$`\mathcal{l} - B(g, \cdot)`, and the solution map $`(g, \mathcal{l}) \mapsto u` is a bounded linear
operator {forward}`TauCeti.PDE.mixedSolutionL`, with
$`\|u - g\| \le (\|\mathcal{l}\| + \|B\| \|g\|) / C` for a coercivity constant $`C`. Without drift,
two hypotheses give coercivity, for a principal coefficient with ellipticity constant $`\lambda`:

* a mass floor $`c \ge \delta > 0` gives the constant $`\min(\lambda, \delta)`, for every $`\Gamma`;
* $`c \ge 0` and a Poincaré–Friedrichs inequality $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on
  $`H^1_{\Gamma}(\Omega)` give the constant $`\lambda / (1 + P^2)`.

The second applies on a bounded connected Lipschitz domain $`\Omega \subseteq`
{forward_lean}`EuclideanSpace ℝ ι` when $`\Gamma` meets the frontier in a set of positive surface
measure: this is the Poincaré–Friedrichs inequality
{name (full := TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain)}`W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain`
for the intrinsic predicate {name}`Set.IsLipschitzDomain`. This gives unique solvability of the
mixed problem for inverse-coercive $`a`, no drift and $`c \ge 0`. A variant, the theorems
{forward (full := TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith)}`isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith`,
{forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomainWith)}`existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomainWith`
and
{forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomainWith)}`existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomainWith`,
instead takes $`\Omega` to be an affine-isometric copy of a
Lipschitz domain in the product $`\mathbb{R} \times E` of its boundary charts, as in
{module -checked}`TauCeti.Analysis.PDE.DirichletProblem.Trace`.

## Interior and conormal data

On a bounded Lipschitz domain $`\Omega \subseteq` {forward_lean}`EuclideanSpace ℝ ι`, let
$`\sigma =` {forward_lean}`(μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))`
be codimension-one Hausdorff (surface) measure on the frontier and $`T` the trace
({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). The data of the mixed problem are then a
Dirichlet datum $`g \in H^1(\Omega)`, an interior datum $`f \in L^2(\Omega)` and a conormal datum
$`h \in L^2(\partial\Omega \setminus \Gamma, \sigma)` on the rest of the frontier, and the weak form
asks for $`u - g \in H^1_{\Gamma}(\Omega)` and

$`B(u, v) = \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma` for
every $`v \in H^1_{\Gamma}(\Omega)`.

The right side is the bounded functional {forward}`TauCeti.PDE.mixedForcingL`, of norm at most
$`\|f\| + \|T\| \|h\|`, so the coercive theory above applies to it. Every element of
$`H^1_{\Gamma}(\Omega)` has zero trace on $`\Gamma`, so the solution satisfies the Dirichlet
condition $`T u = T g` almost everywhere on $`\Gamma`
({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule`).
When $`\Gamma` is an admissible boundary part ({name}`Set.IsAdmissibleBoundaryPart`), the converse
holds by the trace characterization of $`H^1_{\Gamma}(\Omega)`, so the problem may be posed with the
Dirichlet condition $`T u = T g` on $`\Gamma` in place of $`u - g \in H^1_{\Gamma}(\Omega)`, and it
is still uniquely solvable. For $`\Gamma = \emptyset` this is the Neumann problem with conormal
derivative $`h`; for $`\Gamma` the whole frontier the boundary integral vanishes.

## Dirichlet's principle

For a symmetric form, nonnegative on $`H^1_{\Gamma}(\Omega)`, the solutions are the minimizers of
the energy: $`w_0 \in H^1_{\Gamma}(\Omega)` minimizes $`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w`
exactly when $`g + w_0` solves the mixed problem. Since $`J(w) = B(u, u) / 2 - \mathcal{l} (u - g)`
for $`u = g + w`, this is the minimization of $`B(u, u) / 2 - \mathcal{l} (u - g)` over the affine
space $`g + H^1_{\Gamma}(\Omega)`. For a coercive symmetric form the minimizer exists and is unique,
and $`g + w_0` is the solution $`\operatorname{mixedSolutionL}(g, \mathcal{l})`. This holds on a
bounded connected Lipschitz domain with a Dirichlet part of positive surface measure, for an almost
everywhere symmetric inverse-coercive $`a`, no drift and $`c \ge 0`.

## Main declarations

* {forward}`TauCeti.PDE.energyFormH1LVanishingOn`: the energy form as a bounded bilinear form on
  $`H^1_{\Gamma}(\Omega)`.
* {forward}`TauCeti.PDE.mixedSolutionL`: the bounded linear solution map
  $`(g, \mathcal{l}) \mapsto u` of a coercive form, characterized by
  {forward}`TauCeti.PDE.mixedSolutionL_eq_iff`, with the bounds
  {forward}`TauCeti.PDE.norm_mixedSolutionL_sub_le` and
  {forward}`TauCeti.PDE.norm_mixedSolutionL_apply_le`.
* {forward}`TauCeti.PDE.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_exists_w1pVanishingOn`
  and
  {forward}`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_existsUnique`:
  the problem with datum $`g` as the problem $`B(w, \cdot) = \mathcal{l} - B(g, \cdot)` for
  $`w \in H^1_{\Gamma}(\Omega)`, with no assumption on the form beyond boundedness.
* {forward}`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq`:
  existence and uniqueness of the weak solution of the mixed problem for a coercive form.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound`
  and {forward}`TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1LVanishingOn_of_poincare`:
  the two sources of coercivity, and their versions
  {forward}`TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound`
  and {forward}`TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_poincare`
  for an inverse-coercive principal coefficient, a drift vanishing almost everywhere and almost
  everywhere bounds on the mass coefficient, from which the pointwise versions follow.
* {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomainWith)}`existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomainWith`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith)}`isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith`,
  in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`: the mixed problem on an isometric copy
  of a bounded connected Lipschitz domain, with a Dirichlet part of positive surface measure.
* {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain)}`existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain)}`isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain`,
  in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`: the same on a bounded connected
  Lipschitz domain of {forward_lean}`EuclideanSpace ℝ ι`, with no isometric copy chosen.
* {forward}`TauCeti.PDE.mixedForcingL`: the functional
  $`v \mapsto \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v` of interior and
  conormal data, with {forward}`TauCeti.PDE.mixedForcingL_apply` and
  {forward}`TauCeti.PDE.norm_mixedForcingL_le`.
* {forward}`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral`:
  the mixed problem with interior and conormal data for a coercive form, with the energy estimate
  {forward}`TauCeti.PDE.norm_mixedSolutionL_mixedForcingL_sub_le`,
  and the theorem of the same name in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`: the
  same on a bounded connected Lipschitz domain of {forward_lean}`EuclideanSpace ℝ ι`, with a
  Dirichlet part of positive surface measure.
* {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_frontierTraceOfIsLipschitzDomain_ae_eq_forall_energyFormH1_eq)}`existsUnique_frontierTraceOfIsLipschitzDomain_ae_eq_forall_energyFormH1_eq`,
  in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`: the same for an admissible Dirichlet
  part, with the Dirichlet condition $`T u = T g` on $`\Gamma`.
* {forward}`TauCeti.PDE.isMinOn_w1pVanishingOn_iff_forall_energyFormH1_eq`: Dirichlet's principle
  for the mixed problem, for a symmetric form nonnegative on $`H^1_{\Gamma}(\Omega)`.
* {forward}`TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq` and
  {forward}`TauCeti.PDE.existsUnique_w1pVanishingOn_isMinOn_energyFormH1`: for a coercive symmetric
  form, the energy has exactly one minimizer, and it gives
  {forward (full := TauCeti.PDE.mixedSolutionL)}`mixedSolutionL`.
* {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomainWith)}`existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomainWith`,
  in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`: the same on an isometric copy of a
  bounded connected Lipschitz domain, for an almost everywhere symmetric principal coefficient.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Proposition
  9.24 (the Neumann problem for $`-\Delta u + u = f`) and §8.4, Example 5 (a mixed problem in one
  dimension).
* P. Grisvard, _Elliptic Problems in Nonsmooth Domains_, §1.5 (mixed boundary conditions).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.2.1–§6.2.2 (the lifting of the
  Dirichlet datum and Lax–Milgram) and §2.2.5, Theorem 17 (Dirichlet's principle).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1pVanishingOn.instNormedAddCommGroup W1pVanishingOn.instInnerProductSpace

/-! ### The energy form on $`H^1_{\Gamma}(\Omega)` -/

/-- *The energy form on $`H^1_{\Gamma}(\Omega)`* as a continuous bilinear form, obtained by
restricting {name}`TauCeti.PDE.energyFormH1L` along the closed-subspace inclusion. -/
def energyFormH1LVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (Γ : Set (EuclideanSpace ℝ ι)) :
    W1pVanishingOn mu Omega 2 Γ →L[ℝ] W1pVanishingOn mu Omega 2 Γ →L[ℝ] ℝ :=
  (energyFormH1L hcoeff).bilinearComp (W1pVanishingOn mu Omega 2 Γ).subtypeL
    (W1pVanishingOn mu Omega 2 Γ).subtypeL

-- Stated by `rfl` rather than by unfolding: the generated equation lemma of the definition is
-- expensive to type-check through the nested Sobolev subspace instances.
private theorem energyFormH1LVanishingOn_eq_bilinearComp
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    energyFormH1LVanishingOn hcoeff Γ = (energyFormH1L hcoeff).bilinearComp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL (W1pVanishingOn mu Omega 2 Γ).subtypeL :=
  rfl

/-- The energy form on $`H^1_{\Gamma}(\Omega)` evaluates to {name}`energyFormH1` on the underlying
Sobolev functions. -/
@[simp]
theorem energyFormH1LVanishingOn_apply
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1LVanishingOn hcoeff Γ u v =
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  rw [energyFormH1LVanishingOn_eq_bilinearComp, ContinuousLinearMap.bilinearComp_apply,
    energyFormH1L_apply]
  simp only [Submodule.subtypeL_apply]

/-- *A diagonal lower bound is coercivity.* A bound $`C \|w\|^2 \le B(w, w)` on
$`H^1_{\Gamma}(\Omega)` with $`0 < C` makes the energy form coercive there. -/
theorem isCoercive_energyFormH1LVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) := by
  refine ⟨C, hC, fun w => ?_⟩
  rw [energyFormH1LVanishingOn_apply]
  calc C * ‖w‖ * ‖w‖ = C * ‖w‖ ^ 2 := by ring
    _ ≤ _ := hlower w

/-! ### Reduction to $`H^1_{\Gamma}(\Omega)` -/

/-- If {lean}`u` solves the mixed problem $`B(u, \cdot) = \mathcal{l}` with datum {lean}`g`, then
$`u - g \in H^1_{\Gamma}(\Omega)` solves the problem $`B(w, \cdot) = \mathcal{l} - B(g, \cdot)`. -/
private theorem forall_energyFormH1LVanishingOn_mk_sub_eq_sub
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {g u : W1p mu Omega 2} {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)}
    (hu : u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ)
    (hu' : ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v)
    (v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1LVanishingOn hcoeff Γ ⟨u - g, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu⟩ v =
      ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  rw [energyFormH1LVanishingOn_apply, Submodule.coe_mk, energyFormH1_sub_left hcoeff, hu' v]

/-- If $`w \in H^1_{\Gamma}(\Omega)` solves the problem $`B(w, \cdot) = \mathcal{l} - B(g, \cdot)`,
then $`g + w` solves the mixed problem $`B(u, \cdot) = \mathcal{l}` with datum {lean}`g`. -/
private theorem add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {g : W1p mu Omega 2} {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)}
    (w : W1pVanishingOn mu Omega 2 Γ)
    (hw : ∀ v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1LVanishingOn hcoeff Γ w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2)) :
    g + (w : W1p mu Omega 2) - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (v : W1p mu Omega 2) = ℓ v := by
  refine ⟨?_, fun v => ?_⟩
  · rw [add_sub_cancel_left, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact w.property
  · rw [energyFormH1_add_left hcoeff, ← energyFormH1LVanishingOn_apply hcoeff, hw v,
      add_sub_cancel]

/-- *The mixed problem with datum {lean}`g` as a problem in $`H^1_{\Gamma}(\Omega)`.* For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, the problem
$`B(u, \cdot) = \mathcal{l}` on $`H^1_{\Gamma}(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` has a
solution $`u` exactly when the problem $`B(w, \cdot) = \mathcal{l} - B(g, \cdot)` has a solution
$`w \in H^1_{\Gamma}(\Omega)`; the two are related by $`u = g + w`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_exists_w1pVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃ w : W1pVanishingOn mu Omega 2 Γ, ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1LVanishingOn hcoeff Γ w v =
          ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) :=
  ⟨fun ⟨_, hu, hu'⟩ => ⟨_, forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu'⟩,
    fun ⟨w, hw⟩ => ⟨g + w,
      add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw⟩⟩

/-- *Unique solvability with datum {lean}`g`, reduced to $`H^1_{\Gamma}(\Omega)`.* For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, the problem
$`B(u, \cdot) = \mathcal{l}` on $`H^1_{\Gamma}(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` has
exactly one solution $`u` exactly when the problem $`B(w, \cdot) = \mathcal{l} - B(g, \cdot)` has
exactly one solution $`w \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_existsUnique
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃! w : W1pVanishingOn mu Omega 2 Γ, ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1LVanishingOn hcoeff Γ w v =
          ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, huniq⟩
    refine ⟨_, forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu',
      fun w hw => Subtype.ext ?_⟩
    exact eq_sub_of_add_eq'
      (huniq _ (add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw))
  · rintro ⟨w, hw, hwuniq⟩
    refine ⟨g + w, add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw,
      fun u ⟨hu, hu'⟩ => ?_⟩
    rw [← hwuniq _ (forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu'), Submodule.coe_mk,
      add_sub_cancel]

/-! ### The solution operator -/

variable (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1LVanishingOn hcoeff Γ))

include hcoercive in
/-- The coercivity hypothesis, in the form of the abstract lifting construction. -/
private theorem isCoercive_bilinearComp :
    IsCoercive ((energyFormH1L hcoeff).bilinearComp (W1pVanishingOn mu Omega 2 Γ).subtypeL
      (W1pVanishingOn mu Omega 2 Γ).subtypeL) :=
  energyFormH1LVanishingOn_eq_bilinearComp hcoeff ▸ hcoercive

/-- *The solution map of the mixed problem.* For a form coercive on $`H^1_{\Gamma}(\Omega)` it sends
a Dirichlet datum $`g \in H^1(\Omega)` and a forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` to
the unique $`u \in H^1(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` and
$`B(u, v) = \mathcal{l} v` for every $`v \in H^1_{\Gamma}(\Omega)`, and it is linear and bounded in
the pair $`(g, \mathcal{l})`. It is characterized by {forward}`TauCeti.PDE.mixedSolutionL_eq_iff`.
-/
def mixedSolutionL :
    (W1p mu Omega 2 × StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) →L[ℝ] W1p mu Omega 2 :=
  (isCoercive_bilinearComp hcoeff hcoercive).solutionWithLifting

private theorem mixedSolutionL_eq :
    mixedSolutionL hcoeff hcoercive =
      (isCoercive_bilinearComp hcoeff hcoercive).solutionWithLifting :=
  rfl

/-- The solution of the mixed problem satisfies the weak equation against every test function
in $`H^1_{\Gamma}(\Omega)`. -/
@[simp]
theorem energyFormH1_mixedSolutionL (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) (v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1 a b c (mixedSolutionL hcoeff hcoercive (g, ℓ)) v = ℓ v := by
  simpa only [mixedSolutionL_eq, energyFormH1L_apply, Submodule.subtypeL_apply] using
    (isCoercive_bilinearComp hcoeff hcoercive).apply_solutionWithLifting g ℓ v

/-- *Characterization of the solution of the mixed problem* by its Dirichlet datum and its weak
equation: {lean}`u` is the solution for $`(g, \mathcal{l})` exactly when
$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem mixedSolutionL_eq_iff {g u : W1p mu Omega 2}
    {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)} :
    mixedSolutionL hcoeff hcoercive (g, ℓ) = u ↔
      u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v := by
  rw [mixedSolutionL_eq, IsCoercive.solutionWithLifting_eq_iff]
  refine and_congr ⟨fun ⟨w, hw⟩ => ?_, fun h => ⟨⟨u - g, h⟩, rfl⟩⟩
    (forall_congr' fun v => by rw [energyFormH1L_apply, Submodule.subtypeL_apply])
  rw [← hw, Submodule.subtypeL_apply, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact w.property

/-- The solution of the mixed problem has Dirichlet datum {lean}`g` on {lean}`Γ`:
$`u - g \in H^1_{\Gamma}(\Omega)`. -/
theorem mixedSolutionL_sub_mem (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    mixedSolutionL hcoeff hcoercive (g, ℓ) - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ :=
  ((mixedSolutionL_eq_iff hcoeff hcoercive).1 rfl).1

include hcoercive in
/-- *The mixed problem with a coercive form.* For a divergence-form operator whose energy form is
bounded and coercive on $`H^1_{\Gamma}(\Omega)`, every Dirichlet datum $`g \in H^1(\Omega)` and
every forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, there is exactly one $`u \in H^1(\Omega)`
with $`u - g \in H^1_{\Gamma}(\Omega)` and

$`B(u, v) = \mathcal{l} v` for every $`v \in H^1_{\Gamma}(\Omega)`.

This is the weak form of $`L u = \mathcal{l}` in $`\Omega`, $`u = g` on {lean}`Γ`, with the natural
(conormal) boundary condition on the rest of the boundary. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  ⟨mixedSolutionL hcoeff hcoercive (g, ℓ), (mixedSolutionL_eq_iff hcoeff hcoercive).1 rfl,
    fun _ hu => ((mixedSolutionL_eq_iff hcoeff hcoercive).2 hu).symm⟩

/-! ### Dirichlet's principle -/

omit hcoercive in
include hcoeff in
/-- *Dirichlet's principle for the mixed problem.* Let the energy form be symmetric on
$`H^1(\Omega)` and nonnegative on $`H^1_{\Gamma}(\Omega)`. For a Dirichlet datum
$`g \in H^1(\Omega)` and a forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, the energy
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` has a minimum on $`H^1_{\Gamma}(\Omega)` at {lean}`w₀`
exactly when $`u = g + w_0` solves the mixed problem: $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`.

The functions $`g + w` run over the affine space $`g + H^1_{\Gamma}(\Omega)` of functions with
Dirichlet datum {lean}`g` on {lean}`Γ`, and
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} ((g + w) - g)`, so this says that the solutions are the
minimizers of $`B(u, u) / 2 - \mathcal{l} (u - g)` over $`g + H^1_{\Gamma}(\Omega)`. With no drift
and an almost everywhere symmetric principal coefficient the symmetry hypothesis is
{name}`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`. -/
theorem isMinOn_w1pVanishingOn_iff_forall_energyFormH1_eq
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hnonneg : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ))
    (w₀ : W1pVanishingOn mu Omega 2 Γ) :
    IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (g + (w₀ : W1p mu Omega 2)) v = ℓ v := by
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (energyFormH1L hcoeff).isMinOn_iff_forall_apply_eq (W1pVanishingOn mu Omega 2 Γ).subtypeL
      (fun v w => by simpa only [energyFormH1L_apply] using hsymm v w)
      (fun w => by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hnonneg w)
      g ℓ w₀

/-- *Dirichlet's principle for a coercive symmetric form.* If the energy form is symmetric on
$`H^1(\Omega)` and coercive on $`H^1_{\Gamma}(\Omega)`, then $`w_0 \in H^1_{\Gamma}(\Omega)`
minimizes the energy $`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` exactly when $`g + w_0` is the
solution of the mixed problem for $`(g, \mathcal{l})`. -/
theorem isMinOn_iff_mixedSolutionL_eq
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ))
    (w₀ : W1pVanishingOn mu Omega 2 Γ) :
    IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      mixedSolutionL hcoeff hcoercive (g, ℓ) = g + (w₀ : W1p mu Omega 2) := by
  rw [mixedSolutionL_eq]
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (isCoercive_bilinearComp hcoeff hcoercive).isMinOn_iff_solutionWithLifting_eq
      (fun v w => by simpa only [energyFormH1L_apply] using hsymm v w) g ℓ w₀

include hcoercive in
/-- *The energy of the mixed problem has exactly one minimizer.* If the energy form is symmetric on
$`H^1(\Omega)` and coercive on $`H^1_{\Gamma}(\Omega)`, then for every Dirichlet datum
$`g \in H^1(\Omega)` and every forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the energy
$`J(w) = B(g + w, g + w) / 2 - \mathcal{l} w` has exactly one minimizer $`w_0` on
$`H^1_{\Gamma}(\Omega)`, and $`g + w_0` is the solution of the mixed problem
({name}`TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq`). -/
theorem existsUnique_w1pVanishingOn_isMinOn_energyFormH1
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! w₀ : W1pVanishingOn mu Omega 2 Γ, IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
      energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ := by
  simp only [isMinOn_iff_mixedSolutionL_eq hcoeff hcoercive hsymm]
  refine ⟨⟨_, mixedSolutionL_sub_mem hcoeff hcoercive g ℓ⟩, (add_sub_cancel g _).symm,
    fun w hw => Subtype.ext (eq_sub_of_add_eq' hw.symm)⟩

variable (hC : 0 < C)
  (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
    C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))

include hC hlower

/-- *The energy estimate for the mixed problem.* If $`C \|w\|^2 \le B(w, w)` on
$`H^1_{\Gamma}(\Omega)` with $`0 < C`, the solution $`u` for $`(g, \mathcal{l})` satisfies
$`\|u - g\| \le (\|\mathcal{l}\| + \|B\| \|g\|) / C`, where $`\|B\|` is the norm of the energy form
as a bounded bilinear form on $`H^1(\Omega)`. -/
theorem norm_mixedSolutionL_sub_le (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ‖mixedSolutionL hcoeff hcoercive (g, ℓ) - g‖ ≤ (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  have h := (isCoercive_bilinearComp hcoeff hcoercive).norm_solutionWithLifting_sub_le hC
    (fun w => by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hlower w) g ℓ
  rw [← mixedSolutionL_eq] at h
  refine h.trans ?_
  -- The inclusion `H¹_Γ(Ω) → H¹(Ω)` has norm at most one.
  calc ‖(W1pVanishingOn mu Omega 2 Γ).subtypeL‖ *
        ((‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖ * ‖(W1pVanishingOn mu Omega 2 Γ).subtypeL‖) / C)
      ≤ 1 * ((‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖ * 1) / C) := by
        gcongr <;> exact Submodule.norm_subtypeL_le _
    _ = (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by ring

/-- *The solution of the mixed problem depends boundedly on the data*:
$`\|u\| \le \|g\| + (\|\mathcal{l}\| + \|B\| \|g\|) / C` for a coercivity constant {lean}`C`. -/
theorem norm_mixedSolutionL_apply_le (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ‖mixedSolutionL hcoeff hcoercive (g, ℓ)‖ ≤
      ‖g‖ + (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  calc _ ≤ ‖mixedSolutionL hcoeff hcoercive (g, ℓ) - g‖ + ‖g‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith [norm_mixedSolutionL_sub_le hcoeff hcoercive hC hlower g ℓ]

omit hC hlower

/-! ### Sources of coercivity -/

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam : ℝ}

/-- *Coercivity on $`H^1_{\Gamma}(\Omega)` from a mass floor, for an inverse-coercive principal
coefficient.* For a measurable inverse-coercive principal coefficient {lean}`a` with lower constant
$`\lambda`, a drift vanishing almost everywhere on $`\Omega` and an essentially bounded mass
coefficient with $`c \ge \delta > 0` almost everywhere on $`\Omega`, the energy form is coercive on
$`H^1_{\Gamma}(\Omega)` for every {lean}`Γ`, with constant $`\min(\lambda, \delta)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound {delta : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0) (hdelta : 0 < delta)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  isCoercive_energyFormH1LVanishingOn hcoeff (lt_min h.pos hdelta) fun w =>
    h.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb hc_lower
      (w : W1p mu Omega 2)

/-- *Coercivity on $`H^1_{\Gamma}(\Omega)` from a Poincaré–Friedrichs inequality, for an
inverse-coercive principal coefficient.* For a measurable inverse-coercive principal coefficient
{lean}`a` with lower constant $`\lambda`, a drift vanishing almost everywhere on $`\Omega` and an
essentially bounded mass coefficient $`c \ge 0` almost everywhere on $`\Omega`, if
$`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` for every $`u \in H^1_{\Gamma}(\Omega)`, the energy form is
coercive on $`H^1_{\Gamma}(\Omega)` with constant $`\lambda / (P^2 + 1)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_poincare {P : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  isCoercive_energyFormH1LVanishingOn hcoeff (div_pos h.pos (by positivity)) fun w =>
    h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb hc_nonneg
      (hP _ w.property)

end IsUniformlyEllipticAE

namespace UniformlyEllipticOn

variable [DecidableEq ι] {lam Lam gamma : ℝ}

/-- *Coercivity on $`H^1_{\Gamma}(\Omega)` from a mass floor.* For a uniformly elliptic principal
coefficient with constant $`\lambda`, no drift and a mass coefficient with $`0 < \delta \le c` on
$`\Omega`, the energy form is coercive on $`H^1_{\Gamma}(\Omega)` for every {lean}`Γ`, with constant
$`\min(\lambda, \delta)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hdelta : 0 < delta) (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  (h.isUniformlyEllipticAE Omega.isOpen.measurableSet.nullMeasurableSet
    ).isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound ha
    (memLp_top_of_bound hc gamma (hmem.mono hc_bound)) (hmem.mono hb_zero) hdelta
    (hmem.mono hc_lower) hcoeff

/-- *Coercivity on $`H^1_{\Gamma}(\Omega)` from a Poincaré–Friedrichs inequality.* For a uniformly
elliptic principal coefficient with constant $`\lambda`, no drift and a bounded mass coefficient
$`c \ge 0`, if $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` for every $`u \in H^1_{\Gamma}(\Omega)`, the
energy form is coercive on $`H^1_{\Gamma}(\Omega)` with constant $`\lambda / (P^2 + 1)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_poincare {P : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  (h.isUniformlyEllipticAE Omega.isOpen.measurableSet.nullMeasurableSet
    ).isCoercive_energyFormH1LVanishingOn_of_poincare ha
    (memLp_top_of_bound hc gamma (hmem.mono hc_bound)) (hmem.mono hb_zero)
    (hmem.mono hc_nonneg) hP hcoeff

end UniformlyEllipticOn

end Domain

/-! ### Lipschitz domains -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {Γ : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}

namespace IsUniformlyEllipticAE

/-- *Coercivity of the mixed problem on a Lipschitz domain.* Let an affine isometry {lean}`e` carry
the connected open set $`\Omega \subseteq` {forward_lean}`EuclideanSpace ℝ ι` onto a bounded
Lipschitz domain {lean}`V`, and let {lean}`Γ` meet the frontier of $`\Omega` in a set of positive
surface measure. For a measurable inverse-coercive principal coefficient {lean}`a` with lower
constant $`\lambda`, a drift vanishing almost everywhere, and an essentially bounded mass
coefficient $`c \ge 0`, the energy form is coercive on $`H^1_{\Gamma}(\Omega)`, with constant
$`\lambda / (1 + P^2)` for a Poincaré–Friedrichs constant $`P` of $`(\Omega, \Gamma)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith
    (h : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega)
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ E] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) := by
  obtain ⟨P, -, hP⟩ :=
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_affineIsometryEquiv
      (p := 2) ENNReal.ofNat_ne_top hV hVb e hVΩ hconn hΓ
  exact h.isCoercive_energyFormH1LVanishingOn_of_poincare ha hc hb hc_nonneg hP hcoeff

/-- *The mixed problem on a Lipschitz domain.* Let an affine isometry {lean}`e` carry the connected
open set $`\Omega \subseteq` {forward_lean}`EuclideanSpace ℝ ι` onto a bounded Lipschitz domain
{lean}`V`, and let {lean}`Γ` meet the frontier of $`\Omega` in a set of positive surface measure.
For a measurable inverse-coercive principal coefficient {lean}`a`, a drift vanishing almost
everywhere and an essentially bounded mass coefficient $`c \ge 0`, every Dirichlet datum
$`g \in H^1(\Omega)` and every forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, there is exactly
one $`u \in H^1(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` and

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle + c u v = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomainWith
    (h : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega)
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ E] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn volume Omega 2 Γ)) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1pVanishingOnSubmodule volume Omega 2 Γ ∧
      ∀ v : W1pVanishingOn volume Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq hcoeff
    (h.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith ha hc hb hc_nonneg hcoeff hV
      hVb e hVΩ hconn hΓ) g ℓ

/-- *Dirichlet's principle for the mixed problem on a Lipschitz domain.* Let an affine isometry
{lean}`e` carry the connected open set $`\Omega \subseteq` {forward_lean}`EuclideanSpace ℝ ι` onto a
bounded Lipschitz domain {lean}`V`, and let {lean}`Γ` meet the frontier of $`\Omega` in a set of
positive surface measure. For a measurable inverse-coercive principal coefficient {lean}`a`,
symmetric almost everywhere, a drift vanishing almost everywhere and an essentially bounded mass
coefficient $`c \ge 0`, every Dirichlet datum $`g \in H^1(\Omega)` and every forcing
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, the energy

$`J(w) = (\int_{\Omega} \langle a \nabla(g + w), \nabla(g + w)\rangle + c (g + w)^2) / 2 - \mathcal{l} w`

has exactly one minimizer $`w_0` on $`H^1_{\Gamma}(\Omega)`, and $`g + w_0` is the solution of the
mixed problem ({name}`TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq`). -/
theorem existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomainWith
    (h : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (ha_symm : ∀ᵐ x ∂volume.restrict Omega, (a x).IsSymm)
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega)
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ E] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn volume Omega 2 Γ)) :
    ∃! w₀ : W1pVanishingOn volume Omega 2 Γ, IsMinOn (fun w : W1pVanishingOn volume Omega 2 Γ =>
      energyFormH1 a b c (g + (w : W1p volume Omega 2)) (g + (w : W1p volume Omega 2)) / 2 - ℓ w)
        univ w₀ := by
  -- With the drift replaced by `0`, almost everywhere symmetry of `a` makes the form symmetric.
  have hsymm (u v : W1p volume Omega 2) : energyFormH1 a b c u v = energyFormH1 a b c v u := by
    rw [energyFormH1_congr_ae .rfl hb .rfl, energyFormH1_congr_ae .rfl hb .rfl v,
      energyFormH1_comm_of_isSymm_ae ha_symm]
  exact existsUnique_w1pVanishingOn_isMinOn_energyFormH1 hcoeff
    (h.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomainWith ha hc hb hc_nonneg hcoeff hV
      hVb e hVΩ hconn hΓ) hsymm g ℓ

end IsUniformlyEllipticAE

end Lipschitz

/-! ### Connected Lipschitz domains of a Euclidean space -/

section IntrinsicLipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {Γ : Set (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}

namespace IsUniformlyEllipticAE

/-- *Coercivity of the mixed problem on a connected Lipschitz domain.* Let $`\Omega` be a bounded
connected Lipschitz domain of {lean}`EuclideanSpace ℝ ι`, and let {lean}`Γ` meet the frontier of
$`\Omega` in a set of positive
{lean}`(μHE[Module.finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))`-measure.
For a measurable inverse-coercive principal coefficient {lean}`a` with lower constant $`\lambda`, a
drift vanishing almost everywhere, and an essentially bounded mass coefficient $`c \ge 0`, the
energy form is coercive on $`H^1_{\Gamma}(\Omega)`, with constant $`\lambda / (1 + P^2)` for a
Poincaré–Friedrichs constant $`P` of $`(\Omega, \Gamma)`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain
    (hA : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb0 : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) := by
  obtain ⟨P, -, hP⟩ :=
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
      (p := 2) ENNReal.ofNat_ne_top hΩ hb hconn hΓ
  exact hA.isCoercive_energyFormH1LVanishingOn_of_poincare ha hc hb0 hc_nonneg hP hcoeff

/-- *The mixed problem on a connected Lipschitz domain.* Let $`\Omega` be a bounded connected
Lipschitz domain of {lean}`EuclideanSpace ℝ ι`, and let {lean}`Γ` meet the frontier of $`\Omega` in
a set of positive
{lean}`(μHE[Module.finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))`-measure.
For a measurable inverse-coercive principal coefficient {lean}`a`, a drift vanishing almost
everywhere and an essentially bounded mass coefficient $`c \ge 0`, every Dirichlet datum
$`g \in H^1(\Omega)` and every forcing $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, there is exactly
one $`u \in H^1(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` and

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle + c u v = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain
    (hA : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb0 : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn volume Omega 2 Γ)) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1pVanishingOnSubmodule volume Omega 2 Γ ∧
      ∀ v : W1pVanishingOn volume Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq hcoeff
    (hA.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain ha hc hb0 hc_nonneg hcoeff hΩ hb
      hconn hΓ) g ℓ

end IsUniformlyEllipticAE

end IntrinsicLipschitz

/-! ### Interior and conormal data -/

section ConormalDatum

variable {ι : Type*} [Fintype ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1pVanishingOn.instNormedAddCommGroup W1pVanishingOn.instInnerProductSpace

/-- *The forcing of the mixed problem with interior and conormal data.* On a bounded Lipschitz
domain $`\Omega \subseteq` {forward_lean}`EuclideanSpace ℝ ι`, with $`\sigma =`
{forward_lean}`(μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))` the
codimension-one Hausdorff (surface) measure on its frontier and $`T` the trace
({name}`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`), an interior datum $`f \in L^2(\Omega)` and a
conormal datum $`h \in L^2(\partial\Omega \setminus \Gamma, \sigma)` give the bounded functional

$`v \mapsto \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma`

on $`H^1_{\Gamma}(\Omega)`, characterized by {forward}`TauCeti.PDE.mixedForcingL_apply` and bounded
by {forward}`TauCeti.PDE.norm_mixedForcingL_le`. -/
def mixedForcingL (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ) :=
  Lp.pairingL f (W1p.value.comp (W1pVanishingOn mu Omega 2 Γ).subtypeL) +
    Lp.pairingL h ((Lp.restrictOfSubsetL sdiff_subset).comp
      ((W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp
        (W1pVanishingOn mu Omega 2 Γ).subtypeL))

/-- The forcing of the mixed problem evaluates to
$`\int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma`. -/
@[simp]
theorem mixedForcingL_apply (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ)))
    (v : W1pVanishingOn mu Omega 2 Γ) :
    mixedForcingL hΩ hb f h v =
      (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
          W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
            (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simp only [mixedForcingL, add_apply, Lp.pairingL_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_restrictOfSubsetL sdiff_subset
    (W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
      (v : W1p mu Omega 2))] with y hy
  rw [hy]

/-- *The forcing of the mixed problem is bounded by its data*:
$`\|v \mapsto \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v\| \le \|f\| + \|T\| \|h\|`,
for $`T` the trace on $`H^1(\Omega)`. -/
theorem norm_mixedForcingL_le (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ‖mixedForcingL hΩ hb f h‖ ≤ ‖f‖ +
      ‖W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ *
        ‖h‖ := by
  set T := W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
  set S := (W1pVanishingOn mu Omega 2 Γ).subtypeL
  have hS : ‖S‖ ≤ 1 := Submodule.norm_subtypeL_le _
  have hV : ‖(W1p.value : W1p mu Omega 2 →L[ℝ] _).comp S‖ ≤ 1 :=
    calc _ ≤ 1 * 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
          gcongr
          exact W1p.opNorm_value_le
      _ = 1 := one_mul 1
  have hR : ‖(Lp.restrictOfSubsetL (sdiff_subset (t := Γ))).comp (T.comp S)‖ ≤ ‖T‖ :=
    calc _ ≤ 1 * (‖T‖ * 1) := (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
          gcongr
          · exact Lp.norm_restrictOfSubsetL_le _
          · exact (T.opNorm_comp_le S).trans (by gcongr)
      _ = ‖T‖ := by ring
  calc ‖mixedForcingL hΩ hb f h‖ ≤ ‖f‖ * 1 + ‖h‖ * ‖T‖ :=
        (norm_add_le _ _).trans <| add_le_add
          ((Lp.norm_pairingL_le _ _).trans (by gcongr))
          ((Lp.norm_pairingL_le _ _).trans (by gcongr))
    _ = ‖f‖ + ‖T‖ * ‖h‖ := by ring

variable (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1LVanishingOn hcoeff Γ))

include hcoercive in
/-- *The mixed problem with interior and conormal data.* Let $`\Omega \subseteq`
{forward_lean}`EuclideanSpace ℝ ι` be a bounded Lipschitz domain, $`\sigma =`
{forward_lean}`(μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))` the
codimension-one Hausdorff (surface) measure on its frontier and $`T` the trace. For a
divergence-form operator whose energy form $`B` is bounded and coercive on $`H^1_{\Gamma}(\Omega)`,
every Dirichlet datum $`g \in H^1(\Omega)`, interior datum $`f \in L^2(\Omega)` and conormal datum
$`h \in L^2(\partial\Omega \setminus \Gamma, \sigma)`, there is exactly one $`u \in H^1(\Omega)`
with $`u - g \in H^1_{\Gamma}(\Omega)` and

$`B(u, v) = \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma` for
every $`v \in H^1_{\Gamma}(\Omega)`.

This is the weak form of $`L u = f` in $`\Omega`, $`u = g` on {lean}`Γ` and conormal derivative
{lean}`h` on the rest of the boundary. -/
theorem
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
              (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [mixedForcingL_apply] using
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq hcoeff hcoercive g
      (mixedForcingL hΩ hb f h)

/-- *The energy estimate for the mixed problem with interior and conormal data.* If
$`C \|w\|^2 \le B(w, w)` on $`H^1_{\Gamma}(\Omega)` with $`0 < C`, the solution $`u` for the data
$`(g, f, h)` satisfies $`\|u - g\| \le (\|f\| + \|T\| \|h\| + \|B\| \|g\|) / C`, where $`T` is the
trace on $`H^1(\Omega)` and $`\|B\|` the norm of the energy form as a bounded bilinear form on
$`H^1(\Omega)`. -/
theorem norm_mixedSolutionL_mixedForcingL_sub_le {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ‖mixedSolutionL hcoeff hcoercive (g, mixedForcingL hΩ hb f h) - g‖ ≤
      (‖f‖ + ‖W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ
        hb‖ * ‖h‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  refine (norm_mixedSolutionL_sub_le hcoeff hcoercive hC hlower g _).trans ?_
  gcongr
  exact norm_mixedForcingL_le hΩ hb f h

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam : ℝ}

/-- *The mixed problem with interior and conormal data on a connected Lipschitz domain.* Let
$`\Omega` be a bounded connected Lipschitz domain of {lean}`EuclideanSpace ℝ ι`, let $`\sigma =`
{forward_lean}`(μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))` be
codimension-one Hausdorff (surface) measure and $`T` the trace, and let {lean}`Γ` meet the frontier
of $`\Omega` in a set of positive $`\sigma`-measure. For a measurable inverse-coercive principal
coefficient {lean}`a`, a drift vanishing almost everywhere and an essentially bounded mass
coefficient $`c \ge 0`, every Dirichlet datum $`g \in H^1(\Omega)`, interior datum
$`f \in L^2(\Omega)` and conormal datum $`h \in L^2(\partial\Omega \setminus \Gamma, \sigma)`, there
is exactly one $`u \in H^1(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` and

$`\int_\Omega \langle a \nabla u, \nabla v \rangle + c u v = \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma`
for every $`v \in H^1_{\Gamma}(\Omega)`.
-/
theorem
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
    (hA : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb0 : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p volume Omega 2) (f : Lp ℝ 2 (volume.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p volume Omega 2, u - g ∈ w1pVanishingOnSubmodule volume Omega 2 Γ ∧
      ∀ v : W1pVanishingOn volume Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2) ENNReal.ofNat_ne_top hΩ hb
              (v : W1p volume Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [mixedForcingL_apply] using
    hA.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain
      ha hc hb0 hc_nonneg hcoeff hΩ hb hconn hΓ g (mixedForcingL hΩ hb f h)

/-- *The mixed problem with a Dirichlet condition on the trace.* Let $`\Omega` be a bounded
connected open subset of {lean}`EuclideanSpace ℝ ι`, let $`\sigma =`
{forward_lean}`(μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))` be
codimension-one Hausdorff (surface) measure and $`T` the trace, and let {lean}`Γ` be an admissible
boundary part of $`\Omega` ({name}`Set.IsAdmissibleBoundaryPart`), so that $`\Omega` is a Lipschitz
domain, of positive $`\sigma`-measure. For a measurable inverse-coercive principal coefficient
{lean}`a`, a drift vanishing almost everywhere and an essentially bounded mass coefficient
$`c \ge 0`, every Dirichlet datum $`g \in H^1(\Omega)`, interior datum $`f \in L^2(\Omega)` and
conormal datum $`h \in L^2(\partial\Omega \setminus \Gamma, \sigma)`, there is exactly one
$`u \in H^1(\Omega)` with $`T u = T g` $`\sigma`-almost everywhere on {lean}`Γ` and

$`\int_\Omega \langle a \nabla u, \nabla v \rangle + c u v = \int_\Omega f v + \int_{\partial\Omega \setminus \Gamma} h \cdot T v \, d\sigma`
for every $`v \in H^1_{\Gamma}(\Omega)`.

By the trace characterization of $`H^1_{\Gamma}(\Omega)` for admissible {lean}`Γ`, the Dirichlet
condition on the trace is the condition $`u - g \in H^1_{\Gamma}(\Omega)` of the weak formulation.
-/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_ae_eq_forall_energyFormH1_eq
    {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [MeasurableSpace E'']
    [BorelSpace E'']
    (hA : IsUniformlyEllipticAE volume (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hc : MemLp c ⊤ (volume.restrict Omega)) (hb0 : b =ᵐ[volume.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hΓadm : (Omega : Set (EuclideanSpace ℝ ι)).IsAdmissibleBoundaryPart Γ E E'')
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p volume Omega 2) (f : Lp ℝ 2 (volume.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΓadm.isLipschitzDomain hb u =ᵐ[
        ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
          (frontier (Omega : Set (EuclideanSpace ℝ ι)))).restrict Γ]
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΓadm.isLipschitzDomain hb g ∧
      ∀ v : W1pVanishingOn volume Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := volume) (p := 2) ENNReal.ofNat_ne_top
              hΓadm.isLipschitzDomain hb (v : W1p volume Omega 2) y
                ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [hΓadm.sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq
    (p := 2) ENNReal.ofNat_ne_top hb] using
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
      hA ha hc hb0 hc_nonneg hcoeff hΓadm.isLipschitzDomain hb hconn hΓ g f h

end IsUniformlyEllipticAE

end ConormalDatum

end PDE

end TauCeti
