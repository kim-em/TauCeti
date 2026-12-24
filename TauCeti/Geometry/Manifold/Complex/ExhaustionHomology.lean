/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Strong
public import TauCeti.Geometry.Manifold.Morse.Generic.Strong
public import TauCeti.Geometry.Manifold.Morse.TopHomology

import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Singular.Basic
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Topology.Maps.Proper.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse approximation and homology vanishing on pseudoconvex complex manifolds

On a complex manifold $`M` of finite complex dimension $`n`, everywhere strong $`q`-pseudoconvexity
is open in the strong $`C^2` Whitney topology
({name}`TauCeti.exists_strongCkControl_isManifoldStronglyPseudoconvexAt`), while Morse functions are
dense in the strong $`C^{\infty}` Whitney topology with prescribed $`C^0` error and relative to any
closed set on which the function is already Morse
({name}`ContMDiffMap.exists_isMorse_mem_ball_sub_compl`,
{name}`ContMDiffMap.exists_isMorse_isProperMap_mem_ball`). Combining both gives relative Morse
approximation preserving strong $`q`-pseudoconvexity and the critical index bound $`n + q`
({forward}`ContMDiffMap.exists_isMorse_sub_compl_isManifoldStronglyPseudoconvexAt`), and shows that
any smooth proper bounded-below strongly $`q`-pseudoconvex exhaustion can be perturbed within $`C^0`
distance $`1` (and away from an already-Morse closed set) to a proper bounded-below strongly
$`q`-pseudoconvex Morse exhaustion whose critical points all have real Morse index at most $`n + q`
({forward}`ContMDiffMap.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt`).

Combining this Morse approximation with
{name}`TauCeti.IsMorse.isZero_singularHomology_of_manifoldMorseIndex_le` yields global singular
homology vanishing $`H_k(M; R) = 0` for $`k > n + q` on any finite-dimensional complex manifold
carrying an arbitrary smooth proper bounded-below everywhere strongly $`q`-pseudoconvex exhaustion,
without assuming the exhaustion is Morse
({forward}`TauCeti.isZero_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`, and
for strictly plurisubharmonic exhaustions — where no
$`\operatorname{FiniteDimensional}(\mathbb{C}, E)` assumption is needed, since properness of
$`M \to \mathbb{R}` forces any nonempty $`M` to have locally compact, hence finite-dimensional,
model space $`E` —
{forward}`TauCeti.isZero_singularHomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt`),
with coefficients in any abelian category with coproducts and exact sequential colimits (in
particular any module over a ring, such as $`\mathbb{Z}`).

The same Morse approximation, combined with
{name}`TauCeti.IsMorse.free_singularHomology_of_manifoldMorseIndex_le` and
{name}`TauCeti.IsMorse.isZero_singularCohomology_of_manifoldMorseIndex_le`, shows that in the top
degree $`H_{n+q}(M; V)` is free for every projective module $`V` (for instance a free module) over a
principal ideal ring without zero divisors in any universe, for instance free abelian for
$`V = \mathbb{Z}`, even when it is not finitely generated
({forward}`TauCeti.free_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`), and
that the singular cohomology $`H^k(M; V, N)` vanishes for $`k > n + q`
({forward}`TauCeti.isZero_singularCohomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`).
By the universal coefficient theorem the vanishing in degree $`n + q + 1` uses the freeness of
$`H_{n+q}`. Neither statement makes $`H^{n+q}(M; \mathbb{Z})` torsion-free: it contains
$`\operatorname{Ext}^1(H_{n+q-1}(M; \mathbb{Z}), \mathbb{Z})`.

## Main results

* {forward}`ContMDiffMap.exists_isMorse_sub_compl_isManifoldStronglyPseudoconvexAt`,
  {forward}`ContMDiffMap.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt`:
  relative and proper Morse approximation preserving strong $`q`-pseudoconvexity and the index bound
  $`n + q`.
* {forward}`TauCeti.isZero_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`,
  {forward}`TauCeti.isZero_singularHomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt`:
  vanishing of $`H_k(M; R)` above degree $`n + q` (and above $`n` in the strictly plurisubharmonic
  case) for smooth non-Morse exhaustions.
* {forward}`TauCeti.free_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`,
  {forward}`TauCeti.free_singularHomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt`:
  freeness of $`H_{n+q}(M; V)` (and of $`H_n(M; V)` in the strictly plurisubharmonic case).
* {forward}`TauCeti.isZero_singularCohomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt`,
  {forward}`TauCeti.isZero_singularCohomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt`:
  vanishing of $`H^k(M; V, N)` above degree $`n + q` (and above $`n` in the strictly
  plurisubharmonic case).

## References

* A. Andreotti and T. Frankel, _The Lefschetz theorem on hyperplane sections_, Ann. of Math. (2)
  69 (1959), 713–717.
* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7.
* R. Hain, _Notes on the Morse theory of complex manifolds_, Section 2.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory ContMDiffMap Limits Module Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

section StronglyPseudoconvex

variable [FiniteDimensional ℂ E]

/-- *Relative Morse approximation preserving strong {lean}`q`-pseudoconvexity.* Let {lean}`f` be a
smooth everywhere strongly {lean}`q`-pseudoconvex function on a Hausdorff sigma-compact complex
manifold {lean}`M` of finite complex dimension $`n`, already Morse on a closed set {name}`C`. For
every continuous positive tolerance {lean}`ε`, there is a smooth Morse function $`g` with
$`|g - f| < \varepsilon` everywhere, agreeing with {lean}`f` near {name}`C`, which remains
everywhere strongly {lean}`q`-pseudoconvex and has Morse index at most $`n + q` at every critical
point. -/
theorem _root_.ContMDiffMap.exists_isMorse_sub_compl_isManifoldStronglyPseudoconvexAt
    [SigmaCompactSpace M] (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (q : ℕ)
    (hf : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    {ε : M → ℝ} (hε : Continuous ε) (hε₀ : ∀ x, 0 < ε x)
    {C : Set M} (hC : IsClosed C) (hfC : IsMorseOn 𝓘(ℝ, E) f C) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯, IsMorse 𝓘(ℝ, E) g ∧ (∀ x, |g x - f x| < ε x) ∧
      tsupport (fun x ↦ g x - f x) ⊆ Cᶜ ∧
      (∀ x, IsManifoldStronglyPseudoconvexAt E q g x) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g x ≤ finrank ℂ E + q := by
  obtain ⟨c, -, hc⟩ :=
    exists_strongCkControl_isManifoldStronglyPseudoconvexAt (by norm_cast) q f hf
  obtain ⟨g, hg, hgm, hgε, hgs⟩ := f.exists_isMorse_mem_ball_sub_compl c hε hε₀ hC hfC
  exact ⟨g, hgm, hgε, hgs, hc g hg, fun x hx ↦
    (hc g hg x).manifoldMorseIndex_le_of_mem_criticalPoints (g.contMDiff x) hx⟩

/-- *Proper Morse exhaustion approximation preserving strong {lean}`q`-pseudoconvexity.* Every
smooth proper bounded-below everywhere strongly {lean}`q`-pseudoconvex function {lean}`f` on
{lean}`M`, already Morse on a closed set {name}`C`, admits a smooth proper bounded-below Morse
approximation $`g` within $`C^0` distance $`1`, agreeing with {lean}`f` near {name}`C`, everywhere
strongly {lean}`q`-pseudoconvex, and with Morse index at most {lean}`finrank ℂ E + q` at every
critical point. -/
theorem _root_.ContMDiffMap.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯) (q : ℕ)
    (hf : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    (hp : IsProperMap f) (hbdd : BddBelow (range f))
    {C : Set M} (hC : IsClosed C) (hfC : IsMorseOn 𝓘(ℝ, E) f C) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯, IsMorse 𝓘(ℝ, E) g ∧ IsProperMap g ∧ BddBelow (range g) ∧
      (∀ x, |g x - f x| < 1) ∧ tsupport (fun x ↦ g x - f x) ⊆ Cᶜ ∧
      (∀ x, IsManifoldStronglyPseudoconvexAt E q g x) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g x ≤ finrank ℂ E + q := by
  have : SigmaCompactSpace M := hp.sigmaCompactSpace
  obtain ⟨c, -, hc⟩ :=
    exists_strongCkControl_isManifoldStronglyPseudoconvexAt (by norm_cast) q f hf
  obtain ⟨g, hg, hgm, hgp, hgf, hgs⟩ := f.exists_isMorse_isProperMap_mem_ball c hp hC hfC
  obtain ⟨b, hb⟩ := hbdd
  exact ⟨g, hgm, hgp, ⟨b - 1, forall_mem_range.2 fun x ↦ by
    linarith [(abs_lt.1 (hgf x)).1, hb (mem_range_self x)]⟩, hgf, hgs, hc g hg, fun x hx ↦
    (hc g hg x).manifoldMorseIndex_le_of_mem_criticalPoints (g.contMDiff x) hx⟩

/-- *Homology vanishing on manifolds with a smooth strongly {lean}`q`-pseudoconvex exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strongly {lean}`q`-pseudoconvex function
$`f : M \to \mathbb{R}` (not assumed to be Morse), then $`H_n(M; R) = 0` for
{lean}`n > finrank ℂ E + q`. -/
theorem isZero_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
    {f : M → ℝ} {q : ℕ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hq : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [HasCoproducts.{u} 𝒜]
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜] (R : 𝒜) {n : ℕ}
    (hn : finrank ℂ E + q < n) :
    IsZero (((singularHomologyFunctor 𝒜 n).obj R).obj (TopCat.of M)) := by
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := ⟨f, hf⟩
  obtain ⟨g, hgm, hgp, hgbdd, -, -, -, hgidx⟩ :=
    F.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt q hq hp hbdd
      isClosed_empty isMorseOn_empty
  exact hgm.isZero_singularHomology_of_manifoldMorseIndex_le hgp hgbdd hgidx R hn

/-- *Free top homology on manifolds with a smooth strongly {lean}`q`-pseudoconvex exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strongly {lean}`q`-pseudoconvex function
$`f : M \to \mathbb{R}` (not assumed to be Morse), then $`H_{n+q}(M; V)` is free, where
$`n = \operatorname{finrank}(\mathbb{C}, E)`, for every projective module {lean}`V` (for instance a
free module) over a principal ideal ring without zero divisors in any universe. With integral
coefficients it is free abelian, even when it is not finitely generated. -/
theorem free_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
    {f : M → ℝ} {q : ℕ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hq : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) (finrank ℂ E + q)).obj V).obj
      (TopCat.of M)) := by
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := ⟨f, hf⟩
  obtain ⟨g, hgm, hgp, hgbdd, -, -, -, hgidx⟩ :=
    F.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt q hq hp hbdd
      isClosed_empty isMorseOn_empty
  exact hgm.free_singularHomology_of_manifoldMorseIndex_le hgp hgbdd hgidx V

/-- *Cohomology vanishing on manifolds with a smooth strongly {lean}`q`-pseudoconvex exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strongly {lean}`q`-pseudoconvex function
$`f : M \to \mathbb{R}` (not assumed to be Morse), then the singular cohomology $`H^n(M; V, N)`
vanishes for every {lean}`n > finrank ℂ E + q`, every projective module {lean}`V` (for instance a
free module) over a principal ideal ring {lean}`k` without zero divisors (small relative to
{lean}`M`, such as $`k = \mathbb{Z}` or {lean}`k : Type u`), and every {lean}`k`-module {lean}`N`;
for instance $`H^n(M; \mathbb{Z}) = 0` for {lean}`n > finrank ℂ E + q`. -/
theorem isZero_singularCohomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt
    {f : M → ℝ} {q : ℕ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hq : ∀ x, IsManifoldStronglyPseudoconvexAt E q f x)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] [Small.{u} k]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : finrank ℂ E + q < n) :
    IsZero ((TopCat.of M).singularCohomology V k N n) := by
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := ⟨f, hf⟩
  obtain ⟨g, hgm, hgp, hgbdd, -, -, -, hgidx⟩ :=
    F.exists_isMorse_isProperMap_bddBelow_isManifoldStronglyPseudoconvexAt q hq hp hbdd
      isClosed_empty isMorseOn_empty
  exact hgm.isZero_singularCohomology_of_manifoldMorseIndex_le hgp hgbdd hgidx V N hn

end StronglyPseudoconvex

section StrictlyPlurisubharmonic

/-- *Homology vanishing on manifolds with a smooth strictly plurisubharmonic exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strictly plurisubharmonic function,
$`H_n(M; R) = 0` for {lean}`n > finrank ℂ E` (without assuming {lean}`FiniteDimensional ℂ E`, as
properness of $`f : M \to \mathbb{R}` forces {lean}`E` to be finite-dimensional whenever {lean}`M`
is nonempty). -/
theorem isZero_singularHomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x)
    {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [HasCoproducts.{u} 𝒜]
    [HasColimitsOfShape ℕ 𝒜] [HasExactColimitsOfShape ℕ 𝒜] (R : 𝒜) {n : ℕ}
    (hn : finrank ℂ E < n) :
    IsZero (((singularHomologyFunctor 𝒜 n).obj R).obj (TopCat.of M)) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact isZero_singularHomology_of_isEmpty R (TopCat.of M) n
  · have := hp.finiteDimensional_of_manifold 𝓘(ℂ, E)
    exact isZero_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt (q := 0) hf hp
      hbdd (fun x ↦ (hpsh x).isManifoldStronglyPseudoconvexAt 0) R (by omega)

/-- *Free top homology on manifolds with a smooth strictly plurisubharmonic exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strictly plurisubharmonic function, then
$`H_n(M; V)` is free for $`n = \operatorname{finrank}(\mathbb{C}, E)` and every projective module
{lean}`V` (for instance a free module) over a principal ideal ring without zero divisors in any
universe (without assuming {lean}`FiniteDimensional ℂ E`, as properness of {lean}`f` forces
{lean}`E` to be finite-dimensional whenever {lean}`M` is nonempty). -/
theorem free_singularHomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) (finrank ℂ E)).obj V).obj
      (TopCat.of M)) := by
  rcases isEmpty_or_nonempty M with _ | _
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomology_of_isEmpty V (TopCat.of M) (finrank ℂ E))
    infer_instance
  · have := hp.finiteDimensional_of_manifold 𝓘(ℂ, E)
    exact free_singularHomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt (q := 0) hf hp
      hbdd (fun x ↦ (hpsh x).isManifoldStronglyPseudoconvexAt 0) V

/-- *Cohomology vanishing on manifolds with a smooth strictly plurisubharmonic exhaustion.* If
{lean}`M` carries a smooth proper bounded-below everywhere strictly plurisubharmonic function, then
$`H^n(M; V, N) = 0` for {lean}`n > finrank ℂ E`, every projective module {lean}`V` (for instance a
free module) over a principal ideal ring {lean}`k` without zero divisors (small relative to
{lean}`M`), and every {lean}`k`-module {lean}`N` (without assuming {lean}`FiniteDimensional ℂ E`, as
properness of {lean}`f` forces {lean}`E` to be finite-dimensional whenever {lean}`M` is nonempty).
-/
theorem isZero_singularCohomology_of_isProperMap_of_isManifoldStrictlyPlurisubharmonicAt
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] [Small.{u} k]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : finrank ℂ E < n) :
    IsZero ((TopCat.of M).singularCohomology V k N n) := by
  rcases isEmpty_or_nonempty M with _ | _
  · exact isZero_singularCohomology_of_isEmpty V k N (TopCat.of M) n
  · have := hp.finiteDimensional_of_manifold 𝓘(ℂ, E)
    exact isZero_singularCohomology_of_isProperMap_of_isManifoldStronglyPseudoconvexAt (q := 0) hf
      hp hbdd (fun x ↦ (hpsh x).isManifoldStronglyPseudoconvexAt 0) V N (by omega)

end StrictlyPlurisubharmonic

end TauCeti
