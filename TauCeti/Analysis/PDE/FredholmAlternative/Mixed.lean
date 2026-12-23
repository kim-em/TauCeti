/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
public import TauCeti.Analysis.PDE.MixedProblem
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fredholm alternative for the mixed problem

Let $`\Omega` be an open set, $`\Gamma` a set, typically a part of the boundary, and
$`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` a divergence-form operator with
bounded energy form $`B` ({name}`TauCeti.PDE.energyFormH1`). The weak mixed problem asks, for
$`g \in H^1(\Omega)` and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`, for $`u \in H^1(\Omega)` with

$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`,

where $`H^1_{\Gamma}(\Omega)` is the space {name}`TauCeti.W1pVanishingOn` of Sobolev functions
vanishing on $`\Gamma`; for $`\Gamma` the frontier this is the Dirichlet problem and for
$`\Gamma = \emptyset` the Neumann problem. The coercive case is
{module}`TauCeti.Analysis.PDE.MixedProblem`. This file drops coercivity.

Suppose that $`B` satisfies *Gårding's inequality*
$`C_0 \|w\|^2_{H^1} \le B(w, w) + \beta \|w\|^2_{L^2}` on $`H^1_{\Gamma}(\Omega)`, with $`C_0 > 0`
and no sign condition on $`\beta`, and that the value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` is
compact. This holds when $`\Omega` has the *Rellich property*, that the value map
$`H^1(\Omega) \to L^2(\Omega)` is compact. Then the abstract variational Fredholm alternative
({name}`IsCompactOperator.exists_forall_apply_eq_iff_of_garding`) applies on the closed subspace
$`H^1_{\Gamma}(\Omega)`:

* $`B(u, \cdot) = \mathcal{l}` has a solution $`u \in g + H^1_{\Gamma}(\Omega)` exactly when
  $`\mathcal{l} w = B(g, w)` for every $`w` in the *weak adjoint kernel*
  $`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`;
* the kernel $`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v,\ B(w, v) = 0\}` and the adjoint kernel
  are finite dimensional of the same dimension, and the solution set is a translate of the kernel;
* so if the homogeneous problem has only the trivial solution, the mixed problem has exactly one
  solution for every $`g` and $`\mathcal{l}`, although $`B` need not be coercive.

No regularity of $`\Gamma` is used, and $`\Gamma` may meet $`\Omega`. Every uniformly elliptic
operator with bounded measurable coefficients satisfies Gårding's inequality on all of
$`H^1(\Omega)`, under either ellipticity predicate
({name}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`,
{name}`TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`), and so on
every $`H^1_{\Gamma}(\Omega)`. A bounded Lipschitz domain has the Rellich property for every
additive Haar measure ({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain`), which
gives the Fredholm alternative for the mixed problem of every such operator on a bounded Lipschitz
domain. On a merely bounded open set the Rellich property can fail, which is why it is a hypothesis
here, rather than boundedness as in the Dirichlet case
({module -checked}`TauCeti.Analysis.PDE.FredholmAlternative`), where
$`H^1_0(\Omega) \to L^2(\Omega)` is always compact.

## Main declarations

* {forward}`TauCeti.PDE.setOf_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_eq_vadd`: the
  solutions with Dirichlet datum $`g` on $`\Gamma` form a translate of the kernel.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1LVanishingOn_eq_iff_of_garding`: the compatibility
  condition on $`H^1_{\Gamma}(\Omega)`.
* {forward}`TauCeti.PDE.finiteDimensional_ker_energyFormH1LVanishingOn_of_garding` and
  {forward}`TauCeti.PDE.finrank_ker_flip_energyFormH1LVanishingOn_eq_of_garding`: the kernel and the
  adjoint kernel are finite dimensional of the same dimension.
* {forward}`TauCeti.PDE.existsUnique_forall_energyFormH1LVanishingOn_eq_of_garding`: unique
  solvability when the homogeneous problem has only the trivial solution.
* {forward}`TauCeti.PDE.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_of_garding`
  and
  {forward}`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_garding`:
  the same with a Dirichlet datum $`g \in H^1(\Omega)` on $`\Gamma`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff`,
  {forward}`TauCeti.PDE.UniformlyEllipticOn.finiteDimensional_ker_energyFormH1LVanishingOn` and
  {forward}`TauCeti.PDE.UniformlyEllipticOn.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq`,
  in the namespace {name}`TauCeti.PDE.UniformlyEllipticOn`: the statements for uniformly elliptic
  operators with bounded measurable coefficients.
* The same three in the namespace {name}`TauCeti.PDE.IsUniformlyEllipticAE`, for an inverse-coercive
  principal coefficient, not necessarily symmetric, and lower-order coefficients bounded almost
  everywhere, through Gårding's inequality
  {name}`TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`.
* The versions {name}`TauCeti.PDE.IsUniformlyEllipticAE` of the compatibility condition and of the
  finite dimension of the kernel in both namespaces, and of unique solvability in the namespace
  {name}`TauCeti.PDE.UniformlyEllipticOn`, on a bounded Lipschitz domain
  {lean}`fun {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set (EuclideanSpace ℝ ι)) => Ω.IsLipschitzDomain E`
  for every additive Haar measure, where the compactness hypothesis is discharged by
  Rellich–Kondrachov. (For an inverse-coercive operator, the unique-solvability statement
  {name}`TauCeti.PDE.IsUniformlyEllipticAE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain`
  belongs to the coercive case on a connected Lipschitz domain, in
  {module}`TauCeti.Analysis.PDE.MixedProblem`.)

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Theorem 9.23 (the Fredholm alternative for the Dirichlet problem, whose proof carries over to
  $`H^1_{\Gamma}(\Omega)` with the compact inclusion $`H^1(\Omega) \to L^2(\Omega)`).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.2.3, Theorem 4.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1pVanishingOn.instNormedAddCommGroup W1pVanishingOn.instInnerProductSpace

/-! ### The solution set -/

/-- Two functions with the same Dirichlet datum {lean}`g` on {lean}`Γ` differ by an element of
$`H^1_{\Gamma}(\Omega)`. -/
private theorem sub_mem_w1pVanishingOnSubmodule_of_sub_mem {g u u₀ : W1p mu Omega 2}
    (hu : u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ)
    (hu₀ : u₀ - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ) :
    u - u₀ ∈ w1pVanishingOnSubmodule mu Omega 2 Γ := by
  rw [← sub_sub_sub_cancel_right u u₀ g, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact sub_mem ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu₀)

open scoped Pointwise in
/-- *The solution set of the mixed problem is a translate of the kernel.* Let $`u_0 \in H^1(\Omega)`
solve $`B(u_0, \cdot) = \mathcal{l}` on $`H^1_{\Gamma}(\Omega)` with Dirichlet datum {lean}`g` on
{lean}`Γ`, that is $`u_0 - g \in H^1_{\Gamma}(\Omega)`. Then the solutions $`u` with the same datum
are exactly the functions $`u_0 + w` with $`w` in the kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v,\ B(w, v) = 0\}` of weak solutions of the homogeneous
problem. Nothing is assumed about the coefficients beyond boundedness; under Gårding's inequality,
with a compact value map on $`H^1_{\Gamma}(\Omega)`, the kernel is finite dimensional
({forward}`TauCeti.PDE.finiteDimensional_ker_energyFormH1LVanishingOn_of_garding`). -/
theorem setOf_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_eq_vadd
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {g u₀ : W1p mu Omega 2} {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)}
    (hu₀g : u₀ - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ)
    (hu₀ : ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u₀ v = ℓ v) :
    {u : W1p mu Omega 2 | u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v} =
      u₀ +ᵥ ((energyFormH1LVanishingOn hcoeff Γ).ker.map
        (W1pVanishingOn mu Omega 2 Γ).subtype : Set (W1p mu Omega 2)) := by
  -- `u` solves the problem exactly when `u - u₀` solves the homogeneous problem.
  have hsol (u : W1p mu Omega 2) :
      (∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c (u - u₀) v = 0 :=
    forall_congr' fun v => by rw [energyFormH1_sub_left hcoeff, hu₀ v, sub_eq_zero]
  have hker (w : W1pVanishingOn mu Omega 2 Γ) : w ∈ (energyFormH1LVanishingOn hcoeff Γ).ker ↔
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c (w : W1p mu Omega 2) v = 0 := by
    simp [LinearMap.mem_ker, ContinuousLinearMap.ext_iff]
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, Submodule.mem_map,
    Submodule.coe_subtype, vadd_eq_add]
  constructor
  · rintro ⟨hu, hu'⟩
    exact ⟨u - u₀, ⟨⟨u - u₀, sub_mem_w1pVanishingOnSubmodule_of_sub_mem hu hu₀g⟩,
      (hker _).2 ((hsol u).1 hu'), rfl⟩, add_sub_cancel u₀ u⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨?_, (hsol _).2 ?_⟩
    · rw [add_sub_right_comm]
      exact add_mem hu₀g ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)
    · rw [add_sub_cancel_left]
      exact (hker w).1 hw

/-! ### The compatibility condition under Gårding's inequality

The abstract theorems are applied with the Hilbert spaces $`H^1_{\Gamma}(\Omega)` and $`L^2(\Omega)`
named explicitly, as in the Dirichlet case: inferring them from the compact value map would make
instance search unify the structures of $`H^1_{\Gamma}(\Omega)` against metavariables. -/

section Garding

variable (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
    (W1pVanishingOn mu Omega 2 Γ).subtypeL))
  (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  {C₀ β : ℝ} (hC₀ : 0 < C₀)
  (hgarding : ∀ w : W1pVanishingOn mu Omega 2 Γ,
    C₀ * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2) +
      β * ‖W1p.value (w : W1p mu Omega 2)‖ ^ 2)
include hJ hC₀ hgarding

omit hJ hC₀ in
/-- Gårding's inequality in the form of the abstract Fredholm theorems. -/
private theorem garding_energyFormH1LVanishingOn (w : W1pVanishingOn mu Omega 2 Γ) :
    C₀ * ‖w‖ ^ 2 ≤ energyFormH1LVanishingOn hcoeff Γ w w +
      β * ‖((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
        (W1pVanishingOn mu Omega 2 Γ).subtypeL) w‖ ^ 2 := by
  rw [energyFormH1LVanishingOn_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  exact hgarding w

/-- *The Fredholm compatibility condition for the mixed problem.* Let the value map
$`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` be compact and let the energy form $`B` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` satisfy Gårding's inequality
$`C_0 \|w\|^2_{H^1} \le B(w, w) + \beta \|w\|^2_{L^2}` on $`H^1_{\Gamma}(\Omega)`, with $`C_0 > 0`.
For $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak problem $`B(u, \cdot) = \mathcal{l}` has a
solution $`u \in H^1_{\Gamma}(\Omega)` exactly when {lean}`ℓ` vanishes on the weak adjoint kernel
$`\{w \mid \forall v,\ B(v, w) = 0\}`. -/
theorem exists_forall_energyFormH1LVanishingOn_eq_iff_of_garding
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1pVanishingOn mu Omega 2 Γ, ∀ v, energyFormH1LVanishingOn hcoeff Γ u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v, energyFormH1LVanishingOn hcoeff Γ v w = 0) → ℓ w = 0 :=
  IsCompactOperator.exists_forall_apply_eq_iff_of_garding
    (V := W1pVanishingOn mu Omega 2 Γ) (H := Lp ℝ 2 (mu.restrict Omega))
    hJ hC₀ (garding_energyFormH1LVanishingOn hcoeff hgarding) ℓ

/-- Under Gårding's inequality, with a compact value map on $`H^1_{\Gamma}(\Omega)`, the weak
solutions in $`H^1_{\Gamma}(\Omega)` of the homogeneous mixed problem form a finite-dimensional
space. -/
theorem finiteDimensional_ker_energyFormH1LVanishingOn_of_garding :
    FiniteDimensional ℝ (energyFormH1LVanishingOn hcoeff Γ).ker :=
  IsCompactOperator.finiteDimensional_ker_of_garding
    (V := W1pVanishingOn mu Omega 2 Γ) (H := Lp ℝ 2 (mu.restrict Omega))
    hJ hC₀ (garding_energyFormH1LVanishingOn hcoeff hgarding)

/-- *The kernel and the adjoint kernel of the mixed problem have the same dimension.* Under
Gårding's inequality, with a compact value map on $`H^1_{\Gamma}(\Omega)`, the weak solutions
$`w \in H^1_{\Gamma}(\Omega)` of the homogeneous adjoint problem, $`B(v, w) = 0` for every
$`v \in H^1_{\Gamma}(\Omega)`, and those $`u` of the homogeneous problem, $`B(u, v) = 0` for every
$`v \in H^1_{\Gamma}(\Omega)`, form spaces of the same finite dimension. -/
theorem finrank_ker_flip_energyFormH1LVanishingOn_eq_of_garding :
    finrank ℝ (energyFormH1LVanishingOn hcoeff Γ).flip.ker =
      finrank ℝ (energyFormH1LVanishingOn hcoeff Γ).ker :=
  IsCompactOperator.finrank_ker_flip_eq_finrank_ker_of_garding
    (V := W1pVanishingOn mu Omega 2 Γ) (H := Lp ℝ 2 (mu.restrict Omega))
    hJ hC₀ (garding_energyFormH1LVanishingOn hcoeff hgarding)

/-- *Uniqueness implies existence for the mixed problem.* Under Gårding's inequality, with a compact
value map on $`H^1_{\Gamma}(\Omega)`, if the homogeneous mixed problem has only the trivial weak
solution in $`H^1_{\Gamma}(\Omega)`, then for every $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the
weak problem $`B(u, \cdot) = \mathcal{l}` has exactly one solution $`u \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_forall_energyFormH1LVanishingOn_eq_of_garding
    (hker : ∀ u : W1pVanishingOn mu Omega 2 Γ,
      (∀ v, energyFormH1LVanishingOn hcoeff Γ u v = 0) → u = 0)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1pVanishingOn mu Omega 2 Γ, ∀ v, energyFormH1LVanishingOn hcoeff Γ u v = ℓ v :=
  IsCompactOperator.existsUnique_forall_apply_eq_of_garding
    (V := W1pVanishingOn mu Omega 2 Γ) (H := Lp ℝ 2 (mu.restrict Omega))
    hJ hC₀ (garding_energyFormH1LVanishingOn hcoeff hgarding) hker ℓ

include hcoeff in
/-- *The compatibility condition for the mixed problem with a Dirichlet datum.* Under Gårding's
inequality, with a compact value map on $`H^1_{\Gamma}(\Omega)`, let $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*`. The weak mixed problem $`B(u, \cdot) = \mathcal{l}` on
$`H^1_{\Gamma}(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` has a solution $`u \in H^1(\Omega)`
exactly when $`\mathcal{l} w = B(g, w)` for every $`w` in the weak adjoint kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_of_garding
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) →
        ℓ w = energyFormH1 a b c g (w : W1p mu Omega 2) := by
  rw [exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_exists_w1pVanishingOn
    hcoeff]
  simpa only [energyFormH1LVanishingOn_apply, sub_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, energyFormH1L_apply, sub_eq_zero] using
    exists_forall_energyFormH1LVanishingOn_eq_iff_of_garding hJ hcoeff hC₀ hgarding
      (ℓ - (energyFormH1L hcoeff g).comp (W1pVanishingOn mu Omega 2 Γ).subtypeL)

include hcoeff in
/-- *Uniqueness implies existence for the mixed problem, with a Dirichlet datum.* Under Gårding's
inequality, with a compact value map on $`H^1_{\Gamma}(\Omega)`, if the homogeneous mixed problem
has only the trivial weak solution in $`H^1_{\Gamma}(\Omega)`, then for every $`g \in H^1(\Omega)`
and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` there is exactly one $`u \in H^1(\Omega)` with
$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_garding
    (hker : ∀ u : W1pVanishingOn mu Omega 2 Γ,
      (∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → u = 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  (existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_existsUnique
    hcoeff g ℓ).2 <| by
    simpa only [energyFormH1LVanishingOn_apply, sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, energyFormH1L_apply] using
      existsUnique_forall_energyFormH1LVanishingOn_eq_of_garding hJ hcoeff hC₀ hgarding
        (fun u hu => hker u fun v => by simpa only [energyFormH1LVanishingOn_apply] using hu v)
        (ℓ - (energyFormH1L hcoeff g).comp (W1pVanishingOn mu Omega 2 Γ).subtypeL)

end Garding

/-! ### Inverse-coercive operators -/

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam beta gamma : ℝ}

/-- Gårding's inequality on $`H^1_{\Gamma}(\Omega)` for an inverse-coercive operator with
lower-order coefficients bounded almost everywhere, in the form consumed by the compatibility
theorems: it is the inequality on all of $`H^1(\Omega)`, applied to the elements of
$`H^1_{\Gamma}(\Omega)`. -/
private theorem garding_w1pVanishingOn
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (w : W1pVanishingOn mu Omega 2 Γ) :
    lam / 2 * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2) +
      (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value (w : W1p mu Omega 2)‖ ^ 2 :=
  sub_le_iff_le_add.mp (h.garding_energyFormH1_self_norm_of_norm_le ha hb hc hb_bound hc_bound
    (w : W1p mu Omega 2))

/-- *The Fredholm compatibility condition for the mixed problem of an inverse-coercive operator.*
Let the value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` be compact, as it is when $`\Omega` has
the Rellich property. Let {lean}`a` be measurable and inverse-coercive, not necessarily symmetric,
and let {lean}`b` and {lean}`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` almost
everywhere, with no sign condition on {lean}`c` and no smallness of {lean}`b`. For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak problem
$`L u = \mathcal{l}` in $`\Omega`, $`u = g` on {lean}`Γ`, with the natural boundary condition on the
rest of the boundary, for $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, has a
solution exactly when $`\mathcal{l} w = B(g, w)` for every $`w` in the weak adjoint kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) →
        ℓ w = energyFormH1 a b c g (w : W1p mu Omega 2) :=
  exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_of_garding hJ
    (h.memLp_energyIntegrand ha hb hc hb_bound hc_bound) (half_pos h.pos)
    (h.garding_w1pVanishingOn ha hb hc hb_bound hc_bound) g ℓ

/-- For an inverse-coercive operator with lower-order coefficients bounded almost everywhere and a
compact value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)`, the weak solutions in
$`H^1_{\Gamma}(\Omega)` of the homogeneous mixed problem form a finite-dimensional space. -/
theorem finiteDimensional_ker_energyFormH1LVanishingOn
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL)) :
    FiniteDimensional ℝ (energyFormH1LVanishingOn hcoeff Γ).ker :=
  finiteDimensional_ker_energyFormH1LVanishingOn_of_garding hJ hcoeff (half_pos h.pos)
    (h.garding_w1pVanishingOn ha hb hc hb_bound hc_bound)

/-- *Uniqueness implies existence for the mixed problem of an inverse-coercive operator.* Let the
value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` be compact, as it is when $`\Omega` has the
Rellich property. Let {lean}`a` be measurable and inverse-coercive and let {lean}`b` and {lean}`c`
be measurable and essentially bounded. If the homogeneous mixed problem for
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` has only the trivial weak solution in
$`H^1_{\Gamma}(\Omega)`, then for every $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` there is exactly one $`u \in H^1(\Omega)` with
$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL))
    (hker : ∀ u : W1pVanishingOn mu Omega 2 Γ,
      (∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → u = 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_garding hJ
    (h.memLp_energyIntegrand ha hb hc hb_bound hc_bound) (half_pos h.pos)
    (h.garding_w1pVanishingOn ha hb hc hb_bound hc_bound) hker g ℓ

end IsUniformlyEllipticAE

/-! ### Uniformly elliptic operators -/

namespace UniformlyEllipticOn

variable [DecidableEq ι] {lam Lam beta gamma : ℝ}

/-- *The Fredholm compatibility condition for the mixed problem of a uniformly elliptic operator.*
Let the value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` be compact, as it is when $`\Omega` has
the Rellich property. Let {lean}`a` be uniformly elliptic and let {lean}`b` and {lean}`c` be bounded
and measurable, with no sign condition on {lean}`c` and no smallness of {lean}`b`. For
$`g \in H^1(\Omega)` and $`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak problem
$`L u = \mathcal{l}` in $`\Omega`, $`u = g` on {lean}`Γ`, with the natural boundary condition on the
rest of the boundary, for $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`, has a
solution exactly when $`\mathcal{l} w = B(g, w)` for every $`w` in the weak adjoint kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) →
        ℓ w = energyFormH1 a b c g (w : W1p mu Omega 2) := by
  have hΩ := Omega.isOpen.measurableSet
  have hAE := h.isUniformlyEllipticAE (mu := mu) hΩ.nullMeasurableSet
  exact hAE.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff ha hb hc
    ((ae_restrict_mem hΩ).mono hb_bound) ((ae_restrict_mem hΩ).mono hc_bound) hJ g ℓ

/-- For a uniformly elliptic operator with bounded measurable coefficients and a compact value map
$`H^1_{\Gamma}(\Omega) \to L^2(\Omega)`, the weak solutions in $`H^1_{\Gamma}(\Omega)` of the
homogeneous mixed problem form a finite-dimensional space. -/
theorem finiteDimensional_ker_energyFormH1LVanishingOn
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL)) :
    FiniteDimensional ℝ (energyFormH1LVanishingOn hcoeff Γ).ker := by
  have hΩ := Omega.isOpen.measurableSet
  have hAE := h.isUniformlyEllipticAE (mu := mu) hΩ.nullMeasurableSet
  exact hAE.finiteDimensional_ker_energyFormH1LVanishingOn ha hb hc
    ((ae_restrict_mem hΩ).mono hb_bound) ((ae_restrict_mem hΩ).mono hc_bound) hcoeff hJ

/-- *Uniqueness implies existence for the mixed problem of a uniformly elliptic operator.* Let the
value map $`H^1_{\Gamma}(\Omega) \to L^2(\Omega)` be compact, as it is when $`\Omega` has the
Rellich property. Let {lean}`a` be uniformly elliptic and let {lean}`b` and {lean}`c` be bounded and
measurable. If the homogeneous mixed problem for
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u` has only the trivial weak solution in
$`H^1_{\Gamma}(\Omega)`, then for every $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` there is exactly one $`u \in H^1(\Omega)` with
$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hJ : IsCompactOperator ((W1p.value (mu := mu) (Omega := Omega) (p := 2)).comp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL))
    (hker : ∀ u : W1pVanishingOn mu Omega 2 Γ,
      (∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → u = 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v := by
  have hΩ := Omega.isOpen.measurableSet
  have hAE := h.isUniformlyEllipticAE (mu := mu) hΩ.nullMeasurableSet
  exact hAE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq ha hb hc
    ((ae_restrict_mem hΩ).mono hb_bound) ((ae_restrict_mem hΩ).mono hc_bound) hJ hker g ℓ

end UniformlyEllipticOn


end Domain

/-! ### Lipschitz domains -/

section Lipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ}

namespace IsUniformlyEllipticAE

/-- *The Fredholm alternative for the mixed problem of an inverse-coercive operator on a Lipschitz
domain.* Let $`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded
Lipschitz domain, $`\mu` an additive Haar measure and {lean}`Γ` any set. Let {lean}`a` be measurable
and inverse-coercive, not necessarily symmetric, and let {lean}`b` and {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere. For $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak mixed problem $`B(u, \cdot) = \mathcal{l}` on
$`H^1_{\Gamma}(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` has a solution exactly when
$`\mathcal{l} w = B(g, w)` for every $`w` in the weak adjoint kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_of_isLipschitzDomain
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hΩb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) →
        ℓ w = energyFormH1 a b c g (w : W1p mu Omega 2) :=
  h.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff ha hb hc hb_bound hc_bound
    ((W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hΩb).comp_clm _) g ℓ

/-- For an inverse-coercive operator with lower-order coefficients bounded almost everywhere on a
bounded Lipschitz domain, the weak solutions in $`H^1_{\Gamma}(\Omega)` of the homogeneous mixed
problem form a finite-dimensional space. -/
theorem finiteDimensional_ker_energyFormH1LVanishingOn_of_isLipschitzDomain
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hΩb : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    FiniteDimensional ℝ (energyFormH1LVanishingOn hcoeff Γ).ker :=
  h.finiteDimensional_ker_energyFormH1LVanishingOn ha hb hc hb_bound hc_bound hcoeff
    ((W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hΩb).comp_clm _)

end IsUniformlyEllipticAE

namespace UniformlyEllipticOn

/-- *The Fredholm alternative for the mixed problem on a Lipschitz domain.* Let
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded Lipschitz domain,
$`\mu` an additive Haar measure and {lean}`Γ` any set. Let {lean}`a` be uniformly elliptic and let
{lean}`b` and {lean}`c` be bounded and measurable. For $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` the weak mixed problem $`B(u, \cdot) = \mathcal{l}` on
$`H^1_{\Gamma}(\Omega)` with $`u - g \in H^1_{\Gamma}(\Omega)` has a solution exactly when
$`\mathcal{l} w = B(g, w)` for every $`w` in the weak adjoint kernel
$`\{w \in H^1_{\Gamma}(\Omega) \mid \forall v \in H^1_{\Gamma}(\Omega),\ B(v, w) = 0\}`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_of_isLipschitzDomain
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hΩb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v) ↔
      ∀ w : W1pVanishingOn mu Omega 2 Γ,
        (∀ v : W1pVanishingOn mu Omega 2 Γ,
          energyFormH1 a b c (v : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) →
        ℓ w = energyFormH1 a b c g (w : W1p mu Omega 2) :=
  h.exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff ha hb hc hb_bound hc_bound
    ((W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hΩb).comp_clm _) g ℓ

/-- For a uniformly elliptic operator with bounded measurable coefficients on a bounded Lipschitz
domain, the weak solutions in $`H^1_{\Gamma}(\Omega)` of the homogeneous mixed problem form a
finite-dimensional space. -/
theorem finiteDimensional_ker_energyFormH1LVanishingOn_of_isLipschitzDomain
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hΩb : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    FiniteDimensional ℝ (energyFormH1LVanishingOn hcoeff Γ).ker :=
  h.finiteDimensional_ker_energyFormH1LVanishingOn ha hb hc hb_bound hc_bound hcoeff
    ((W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hΩb).comp_clm _)

/-- *Uniqueness implies existence for the mixed problem on a Lipschitz domain.* Let
$`\Omega \subseteq \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` be a bounded Lipschitz domain,
$`\mu` an additive Haar measure and {lean}`Γ` any set. Let {lean}`a` be uniformly elliptic and let
{lean}`b` and {lean}`c` be bounded and measurable. If the homogeneous mixed problem has only the
trivial weak solution in $`H^1_{\Gamma}(\Omega)`, then for every $`g \in H^1(\Omega)` and
$`\mathcal{l} \in (H^1_{\Gamma}(\Omega))^*` there is exactly one $`u \in H^1(\Omega)` with
$`u - g \in H^1_{\Gamma}(\Omega)` and $`B(u, v) = \mathcal{l} v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hΩb : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hker : ∀ u : W1pVanishingOn mu Omega 2 Γ,
      (∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → u = 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  h.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq ha hb hc hb_bound hc_bound
    ((W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hΩb).comp_clm _) hker g ℓ

end UniformlyEllipticOn

end Lipschitz

end PDE

end TauCeti
