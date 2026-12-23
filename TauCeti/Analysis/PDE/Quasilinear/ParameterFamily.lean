/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.Analysis.PDE.Quasilinear.ContinuousFrozenSolution
import TauCeti.Analysis.PDE.Quasilinear.Stability
import TauCeti.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameter families of quasilinear problems

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set and let $`\eta` range over a
topological space $`P` of parameters. For each $`\eta` consider the quasilinear Dirichlet problem

$`-\operatorname{div}(A_{\eta}(x, u) \nabla u) = \mathcal{l}_{\eta}` in $`\Omega`,
$`u - g_{\eta} \in H^1_0(\Omega)`,

with Carathéodory coefficients $`A_{\eta}`, uniformly elliptic and bounded with constants
$`\lambda, \Lambda` common to all the parameters, boundary values $`g_{\eta} \in H^1(\Omega)` and
forcings $`\mathcal{l}_{\eta} \in H^{-1}(\Omega)`. Each problem has a weak solution
({name}`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`), but
uniqueness is not assumed, so there need be no solution map $`\eta \mapsto u_{\eta}` to be
continuous. What depends continuously on the parameter is the set $`S(\eta)` of the solutions of the
$`\eta`-th problem. This file proves, for data depending continuously on the parameter:

* *Upper hemicontinuity* (in the $`\mathrm{TauCeti.PDE}` namespace,
  {forward (full := TauCeti.PDE.upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq)}`upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq`).
  Suppose that $`A_{\eta} \to A_{\eta_0}` locally uniformly in the second variable for almost every
  $`x \in \Omega`, and that $`g_{\eta} \to g_{\eta_0}` in $`H^1(\Omega)` and
  $`\mathcal{l}_{\eta} \to \mathcal{l}_{\eta_0}` in $`H^{-1}(\Omega)`, as $`\eta \to \eta_0` within
  $`s`. Then $`S` is upper hemicontinuous at $`\eta_0` within $`s`: every open subset of
  $`H^1(\Omega)` containing $`S(\eta_0)` contains $`S(\eta)` for all $`\eta \in s` near $`\eta_0`.
* *Compactness* ({forward}`TauCeti.PDE.isCompact_biUnion_setOf_forall_energyFormH1_quasilinear_eq`).
  For a compact set $`K` of parameters, the solutions of all the problems with parameters in $`K`,
  $`\bigcup \eta \in K, S(\eta)`, form a compact subset of $`H^1(\Omega)`.

On a bounded Lipschitz domain, with forcings
$`\mathcal{l}_{\eta} \varphi = \int_{\Omega} f_{\eta} \varphi - \int_{\Omega} F_{\eta} \cdot \nabla\varphi`
whose data $`f_{\eta} \in L^r(\Omega)` and $`F_{\eta} \in L^q(\Omega; \mathbb{R}^{n+1})` are bounded
in norm by one constant, $`r > (n + 1)/2`, $`q > n + 1`, and with boundary values bounded and
Lipschitz with common constants, every solution has a representative continuous on
$`\operatorname{closure}(\Omega)`. The same two statements hold for the sets of these
representatives in $`C(\operatorname{closure}(\Omega))`, with its uniform norm
({forward (full := TauCeti.PDE.upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq)}`upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq`
and
{forward (full := TauCeti.PDE.isCompact_biUnion_setOf_exists_forall_energyFormH1_quasilinear_eq)}`isCompact_biUnion_setOf_exists_forall_energyFormH1_quasilinear_eq`,
in the $`\mathrm{TauCeti.PDE}` namespace). There the common bounds on the data give one Hölder bound
for all the solutions, by the global Hölder estimate, and with it convergence in the uniform norm.

When the coefficients are moreover Lipschitz in the second variable, each problem has exactly one
solution
({name (scope := "TauCeti.Analysis.PDE.Quasilinear.Comparison")}`TauCeti.PDE.eq_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`),
and upper hemicontinuity of $`\eta \mapsto \{u_{\eta}\}` is continuity of $`\eta \mapsto u_{\eta}`
({name}`upperHemicontinuousWithinAt_singleton_iff`).

## The argument

Upper hemicontinuity is checked along sequences of parameters
({name}`UpperHemicontinuousWithinAt.of_seq_forall_isOpen`): for parameters $`\eta_k \to \eta_0` in
$`s`, every open $`U \supseteq S(\eta_0)` eventually contains $`S(\eta_k)` by the stability theorem
for sequences of problems
({name}`TauCeti.PDE.eventually_setOf_forall_energyFormH1_quasilinear_eq_subset`, and
{name}`TauCeti.PDE.eventually_setOf_exists_forall_energyFormH1_quasilinear_eq_subset` in
$`C(\operatorname{closure}(\Omega))`). The parameter space need not be metrizable: it suffices that
the neighbourhood filter of $`\eta_0` within $`s` is countably generated, as it is in a
first-countable space.

Each $`S(\eta)` is compact ({name}`TauCeti.PDE.isCompact_setOf_forall_energyFormH1_quasilinear_eq`;
in $`C(\operatorname{closure}(\Omega))`,
{name}`TauCeti.PDE.isCompact_fixedPoints_continuousFrozenSolution` with
{name}`TauCeti.PDE.isFixedPt_continuousFrozenSolution_iff`), and an upper hemicontinuous
correspondence with compact values maps compact sets to compact sets
({name}`IsCompact.biUnion_of_upperHemicontinuousOn`).

## References

* M. Chipot, _Elliptic Equations: An Introductory Course_, Birkhäuser, 2009, Section 11.2 (the
  compactness argument for quasilinear equations).
* C. D. Aliprantis, K. C. Border, _Infinite Dimensional Analysis_, 3rd ed., Springer, 2006,
  Lemma 17.8 (compact images under upper hemicontinuous correspondences).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PDE

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {P : Type*} [TopologicalSpace P]
  {A : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {g : P → W1p volume Omega 2} {ℓ : P → StrongDual ℝ (W1p0 volume Omega 2)} {lam Lam : ℝ}
  {s K : Set P} {η₀ : P}

/-! ### Solution sets in $`H^1(\Omega)` -/

/-- *Upper hemicontinuity of the solution set in the parameter.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set. Let $`A_{\eta}`, $`\eta \in s`, be
Carathéodory coefficients on $`\Omega`, uniformly elliptic and bounded with common constants
$`\lambda, \Lambda`, converging as $`\eta \to \eta_0` within {lean}`s`, for almost every
$`x \in \Omega`, locally uniformly in the second variable to a coefficient $`A_{\eta_0}` with the
same bounds. Let the boundary values $`g_{\eta} \in H^1(\Omega)` and the forcings
$`\mathcal{l}_{\eta} \in H^{-1}(\Omega)` be continuous at {lean}`η₀` within {lean}`s`. Then the set
of the weak solutions $`u \in H^1(\Omega)` of

$`-\operatorname{div}(A_{\eta}(x, u) \nabla u) = \mathcal{l}_{\eta}` in $`\Omega`,
$`u - g_{\eta} \in H^1_0(\Omega)`

is upper hemicontinuous in $`\eta` at {lean}`η₀` within {lean}`s`: every open subset of
$`H^1(\Omega)` containing the solutions for {lean}`η₀` contains those for every $`\eta \in s` near
{lean}`η₀`. -/
theorem upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq
    [(𝓝[s] η₀).IsCountablyGenerated]
    (hA₀ : ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η₀ x t) lam Lam)
    (hA : ∀ η ∈ s, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ s, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ s, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[s] η₀))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hg : ContinuousWithinAt g s η₀) (hℓ : ContinuousWithinAt ℓ s η₀) :
    UpperHemicontinuousWithinAt (fun η => {u : W1p volume Omega 2 |
      u - g η ∈ w1p0Submodule volume Omega 2 ∧
        ∀ φ : W1p0 volume Omega 2,
          energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ}) s η₀ := by
  -- Along parameters `ηₖ ∈ s` tending to `η₀`, this is the stability theorem for sequences.
  refine .of_seq_forall_isOpen fun η hη hηs U hU hSU =>
    eventually_setOf_forall_energyFormH1_quasilinear_eq_subset
      (An := fun k => A (η k)) (gn := fun k => g (η k)) (ℓn := fun k => ℓ (η k)) hA₀
      (fun k => hA _ (hηs k)) (fun k => hAm _ (hηs k)) (fun k => hAc _ (hηs k))
      (hAlim.mono fun _ hx => hx.comp_tendsto hη) hΩ (hg.tendsto.comp hη) (hℓ.tendsto.comp hη) hU
      hSU

/-- *Compactness of the solutions over a compact set of parameters.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set, let {lean}`K` be a compact subset of a
first-countable space of parameters, and let $`A_{\eta}`, $`\eta \in K`, be Carathéodory
coefficients on $`\Omega`, uniformly elliptic and bounded with common constants $`\lambda, \Lambda`,
depending continuously on $`\eta \in K` in the sense that $`A_{\eta} \to A_{\eta_0}` as
$`\eta \to \eta_0` within {lean}`K`, for almost every $`x \in \Omega`, locally uniformly in the
second variable. Let the boundary values $`g_{\eta} \in H^1(\Omega)` and the forcings
$`\mathcal{l}_{\eta} \in H^{-1}(\Omega)` be continuous on {lean}`K`. Then the weak solutions
$`u \in H^1(\Omega)` of the problems

$`-\operatorname{div}(A_{\eta}(x, u) \nabla u) = \mathcal{l}_{\eta}` in $`\Omega`,
$`u - g_{\eta} \in H^1_0(\Omega)`,

with $`\eta \in K` form a compact subset of $`H^1(\Omega)`. -/
theorem isCompact_biUnion_setOf_forall_energyFormH1_quasilinear_eq [FirstCountableTopology P]
    (hK : IsCompact K)
    (hA : ∀ η ∈ K, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ K, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ K, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ η₀ ∈ K, ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[K] η₀))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hg : ContinuousOn g K) (hℓ : ContinuousOn ℓ K) :
    IsCompact (⋃ η ∈ K, {u : W1p volume Omega 2 |
      u - g η ∈ w1p0Submodule volume Omega 2 ∧
        ∀ φ : W1p0 volume Omega 2,
          energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ}) :=
  hK.biUnion_of_upperHemicontinuousOn
    (fun η₀ hη₀ => upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq
      (hA η₀ hη₀) hA hAm hAc (hAlim η₀ hη₀) hΩ (hg η₀ hη₀) (hℓ η₀ hη₀))
    fun η hη => isCompact_setOf_forall_energyFormH1_quasilinear_eq (hA η hη) (hAm η hη) (hAc η hη)
      hΩ (g η) (ℓ η)

/-! ### Continuous solutions in $`C(\operatorname{closure}(\Omega))` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {F : P → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {G : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r q M K₀ K₁ : ℝ≥0}

/-- *Upper hemicontinuity in $`C(\operatorname{closure}(\Omega))` of the continuous solutions.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded Lipschitz domain, let $`r > 1` with
$`r > (n + 1)/2`, and let $`q > 2` with $`q > n + 1`. Let $`A_{\eta}`, $`\eta \in s`, be
Carathéodory coefficients on $`\Omega`, uniformly elliptic and bounded with common constants
$`\lambda, \Lambda`, converging as $`\eta \to \eta_0` within {lean}`s`, for almost every
$`x \in \Omega`, locally uniformly in the second variable to a coefficient $`A_{\eta_0}` with the
same bounds. Let the forcings
$`\mathcal{l}_{\eta} \varphi = \int_{\Omega} f_{\eta} \varphi - \int_{\Omega} F_{\eta} \cdot \nabla\varphi`
be continuous at {lean}`η₀` within {lean}`s` in $`H^{-1}(\Omega)`, with
$`\|f_{\eta}\|_{L^r(\Omega)}` and $`\|F_{\eta}\|_{L^q(\Omega)}` bounded by one constant {lean}`M`,
and let the boundary values $`g_{\eta}` be continuous at {lean}`η₀` within {lean}`s` in
$`H^1(\Omega)`, with values $`G_{\eta}` bounded by one constant {lean}`K₀` and Lipschitz on
$`\Omega` with one constant {lean}`K₁`.

Then the set of the continuous representatives $`v \in C(\operatorname{closure}(\Omega))` of the
weak solutions of

$`-\operatorname{div}(A_{\eta}(x, u) \nabla u) = \mathcal{l}_{\eta}` in $`\Omega`,
$`u - g_{\eta} \in H^1_0(\Omega)`

is upper hemicontinuous in $`\eta` at {lean}`η₀` within {lean}`s`: every open subset of
$`C(\operatorname{closure}(\Omega))` containing those for {lean}`η₀` contains those for every
$`\eta \in s` near {lean}`η₀`. -/
theorem upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq
    [(𝓝[s] η₀).IsCountablyGenerated]
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hr : 1 < r) (hrn : (n + 1 : ℝ) < 2 * r) (hq : 2 < (q : ℝ)) (hqn : (n + 1 : ℝ) < q)
    (hA₀ : ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η₀ x t) lam Lam)
    (hA : ∀ η ∈ s, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ s, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ s, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[s] η₀))
    (hf : ∀ η ∈ s, MemLp (f η) r (volume.restrict Omega))
    (hF : ∀ η ∈ s, MemLp (F η) q (volume.restrict Omega))
    (hfM : ∀ η ∈ s, eLpNorm (f η) r (volume.restrict Omega) ≤ M)
    (hFM : ∀ η ∈ s, eLpNorm (F η) q (volume.restrict Omega) ≤ M)
    (hℓf : ∀ η ∈ s, ∀ φ : W1p0 volume Omega 2,
      ℓ η φ = ∫ x in Omega, f η x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
        ∫ x in Omega, ⟪F η x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume)
    (hℓ : ContinuousWithinAt ℓ s η₀)
    (hgG : ∀ η ∈ s, W1p.value (g η) =ᵐ[volume.restrict Omega] G η)
    (hG : ∀ η ∈ s, LipschitzOnWith K₁ (G η) (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG0 : ∀ η ∈ s, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G η x| ≤ K₀)
    (hg : ContinuousWithinAt g s η₀) :
    UpperHemicontinuousWithinAt (fun η =>
      {v : closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →ᵇ ℝ | ∃ u : W1p volume Omega 2,
        (u - g η ∈ w1p0Submodule volume Omega 2 ∧
          ∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ) ∧
        ∀ᵐ x ∂volume.restrict Omega,
          ∀ hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            v ⟨x, hx⟩ = W1p.value u x}) s η₀ := by
  -- Along parameters `ηₖ ∈ s` tending to `η₀`, this is the stability theorem for sequences.
  refine .of_seq_forall_isOpen fun η hη hηs U hU hSU =>
    eventually_setOf_exists_forall_energyFormH1_quasilinear_eq_subset
      (An := fun k => A (η k)) (fn := fun k => f (η k)) (Fn := fun k => F (η k))
      (gn := fun k => g (η k)) (Gn := fun k => G (η k)) (ℓn := fun k => ℓ (η k)) hΩ hb hr hrn hq
      hqn hA₀ (fun k => hA _ (hηs k)) (fun k => hAm _ (hηs k)) (fun k => hAc _ (hηs k))
      (hAlim.mono fun _ hx => hx.comp_tendsto hη) (fun k => hf _ (hηs k)) (fun k => hF _ (hηs k))
      (fun k => hfM _ (hηs k)) (fun k => hFM _ (hηs k)) (fun k => hℓf _ (hηs k))
      (hℓ.tendsto.comp hη) (fun k => hgG _ (hηs k)) (fun k => hG _ (hηs k))
      (fun k => hG0 _ (hηs k)) (hg.tendsto.comp hη) hU hSU

/-- *Compactness in $`C(\operatorname{closure}(\Omega))` of the continuous solutions over a compact
set of parameters.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded Lipschitz domain, let
$`r > 1` with $`r > (n + 1)/2`, let $`q > 2` with $`q > n + 1`, and let {lean}`K` be a compact
subset of a first-countable space of parameters. Let $`A_{\eta}`, $`\eta \in K`, be Carathéodory
coefficients on $`\Omega`, uniformly elliptic and bounded with common constants $`\lambda, \Lambda`,
such that $`A_{\eta} \to A_{\eta_0}` as $`\eta \to \eta_0` within {lean}`K`, for almost every
$`x \in \Omega`, locally uniformly in the second variable. Let the forcings
$`\mathcal{l}_{\eta} \varphi = \int_{\Omega} f_{\eta} \varphi - \int_{\Omega} F_{\eta} \cdot \nabla\varphi`
be continuous on {lean}`K` in $`H^{-1}(\Omega)`, with $`\|f_{\eta}\|_{L^r(\Omega)}` and
$`\|F_{\eta}\|_{L^q(\Omega)}` bounded by one constant {lean}`M`, and let the boundary values
$`g_{\eta}` be continuous on {lean}`K` in $`H^1(\Omega)`, with values $`G_{\eta}` bounded by one
constant {lean}`K₀` and Lipschitz on $`\Omega` with one constant {lean}`K₁`.

Then the continuous representatives $`v \in C(\operatorname{closure}(\Omega))` of the weak solutions
of the problems

$`-\operatorname{div}(A_{\eta}(x, u) \nabla u) = \mathcal{l}_{\eta}` in $`\Omega`,
$`u - g_{\eta} \in H^1_0(\Omega)`,

with $`\eta \in K` form a compact subset of $`C(\operatorname{closure}(\Omega))`. -/
theorem isCompact_biUnion_setOf_exists_forall_energyFormH1_quasilinear_eq
    [FirstCountableTopology P] (hK : IsCompact K)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hr : 1 < r) (hrn : (n + 1 : ℝ) < 2 * r) (hq : 2 < (q : ℝ)) (hqn : (n + 1 : ℝ) < q)
    (hA : ∀ η ∈ K, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ K, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ K, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ η₀ ∈ K, ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[K] η₀))
    (hf : ∀ η ∈ K, MemLp (f η) r (volume.restrict Omega))
    (hF : ∀ η ∈ K, MemLp (F η) q (volume.restrict Omega))
    (hfM : ∀ η ∈ K, eLpNorm (f η) r (volume.restrict Omega) ≤ M)
    (hFM : ∀ η ∈ K, eLpNorm (F η) q (volume.restrict Omega) ≤ M)
    (hℓf : ∀ η ∈ K, ∀ φ : W1p0 volume Omega 2,
      ℓ η φ = ∫ x in Omega, f η x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
        ∫ x in Omega, ⟪F η x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume)
    (hℓ : ContinuousOn ℓ K)
    (hgG : ∀ η ∈ K, W1p.value (g η) =ᵐ[volume.restrict Omega] G η)
    (hG : ∀ η ∈ K, LipschitzOnWith K₁ (G η) (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG0 : ∀ η ∈ K, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G η x| ≤ K₀)
    (hg : ContinuousOn g K) :
    IsCompact (⋃ η ∈ K,
      {v : closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →ᵇ ℝ | ∃ u : W1p volume Omega 2,
        (u - g η ∈ w1p0Submodule volume Omega 2 ∧
          ∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ) ∧
        ∀ᵐ x ∂volume.restrict Omega,
          ∀ hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            v ⟨x, hx⟩ = W1p.value u x}) := by
  refine hK.biUnion_of_upperHemicontinuousOn
    (fun η₀ hη₀ => upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq hΩ
      hb hr hrn hq hqn (hA η₀ hη₀) hA hAm hAc (hAlim η₀ hη₀) hf hF hfM hFM hℓf (hℓ η₀ hη₀) hgG hG
      hG0 (hg η₀ hη₀)) fun η hη => ?_
  -- The continuous solutions of one problem are the fixed points of its frozen-coefficient map.
  convert isCompact_fixedPoints_continuousFrozenSolution hΩ hb hr hrn hq hqn (hA η hη) (hAm η hη)
    (hAc η hη) (hf η hη) (hF η hη) (hℓf η hη) (hgG η hη) (hG η hη) (hG0 η hη) using 1
  ext v
  rw [Function.mem_fixedPoints, isFixedPt_continuousFrozenSolution_iff hΩ hb hr hrn hq hqn
    (hA η hη) (hAm η hη) (hAc η hη) (hf η hη) (hF η hη) (hℓf η hη) (hgG η hη) (hG η hη) (hG0 η hη)]
  simp only [mem_ofPred_eq, and_assoc]

end PDE

end TauCeti
