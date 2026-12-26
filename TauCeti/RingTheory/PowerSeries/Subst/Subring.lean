/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Subrings of power series in a generator and rescaling integrality

Let $`\mathcal{O}` be a subring of a commutative ring $`K` and let $`y \in K[\![X]\!]` be a power
series with {forward_lean (ns := PowerSeries)}`constantCoeff y = 0`. The *substitution subring*
{forward}`PowerSeries.substSubring` of $`\mathcal{O}`, $`y` and $`hy_0` (written informally as
$`\mathcal{O}[\![y]\!]`) is the image of $`\mathcal{O}[\![X]\!]` under $`g \mapsto g(y)`
(map the coefficients of $`g` into $`K` by
{name}`PowerSeries.map` along {name}`Subring.subtype`, then apply {name}`PowerSeries.subst` at
$`y`).

This file develops the basic properties of $`\mathcal{O}[\![y]\!]` and the rescaling-integrality
mechanism used for isogenies of elliptic curves:

* {forward}`PowerSeries.C_mem_substSubring_iff` and {forward}`PowerSeries.aeval_mem_substSubring`:
  $`\mathcal{O}[\![y]\!]` contains constants from $`\mathcal{O}` and is closed under polynomial
  evaluation with coefficients in $`\mathcal{O}`.
* {forward}`PowerSeries.constantCoeff_mem_of_mem_substSubring` and
  {forward}`PowerSeries.coeff_one_mem_of_mem_substSubring`: every element of $`\mathcal{O}[\![y]\!]`
  has constant term in $`\mathcal{O}`, and linear coefficient in $`\mathcal{O}` whenever
  $`\operatorname{coeff}(1, y) \in \mathcal{O}`.
* {forward}`PowerSeries.coeff_two_mem_of_mem_substSubring`: if moreover
  $`\operatorname{coeff}(1, y)` is right-regular, an element of $`\mathcal{O}[\![y]\!]` with
  vanishing linear coefficient has quadratic coefficient in $`\mathcal{O}`.
* {forward}`PowerSeries.subst_map_subtype_injective`: for $`y \ne 0` over a ring without zero
  divisors, $`g \mapsto g (y)` is injective on $`\mathcal{O}[\![X]\!]`.
* {forward}`PowerSeries.subst_mem_substSubring` and {forward}`PowerSeries.rescale_mem_substSubring`:
  if $`h \in \mathcal{O}[\![y]\!]` has nilpotent (for instance zero) constant term, then
  $`g(h) \in \mathcal{O}[\![y]\!]` for every $`g \in \mathcal{O}[\![X]\!]`; hence
  $`\mathcal{O}[\![y]\!]` is closed under $`f \mapsto f(aX)` whenever
  $`y(aX) \in \mathcal{O}[\![y]\!]`.
* {forward}`PowerSeries.substSubring_le_of_mem` and
  {forward}`PowerSeries.substSubring_map_subtype_subst_eq`: if $`f \in \mathcal{O}[\![y]\!]` has
  zero constant term then $`\mathcal{O}[\![f]\!] \le \mathcal{O}[\![y]\!]`, with equality when
  $`f = g(y)` for some $`g \in \mathcal{O}[\![X]\!]` whose linear coefficient is a unit of
  $`\mathcal{O}` (by Mathlib's compositional inverse {name}`PowerSeries.substInvOfIsUnit` over
  $`\mathcal{O}`); {forward}`PowerSeries.substSubring_eq_of_mem` reads this off the linear
  coefficients of $`f` and $`y`.
* {forward}`PowerSeries.mem_substSubring_iff_coeff_subst_mem` and
  {forward}`PowerSeries.isClosed_substSubring`: if $`\operatorname{coeff}(1, y)` is a unit,
  $`f \in \mathcal{O}[\![y]\!]` exactly when every coefficient of $`f (y^{-1})` lies in
  $`\mathcal{O}`, where $`y^{-1}` is the compositional inverse of $`y`; so $`\mathcal{O}[\![y]\!]`
  is closed for the coefficientwise topology whenever $`\mathcal{O}` is closed.
* {forward}`PowerSeries.exists_mul_eq_one_of_mem_substSubring`: an element
  $`f \in \mathcal{O}[\![y]\!]` whose constant term is a unit of $`\mathcal{O}` (in particular,
  {forward_lean (ns := PowerSeries)}`constantCoeff f = 1`) has an inverse in
  $`\mathcal{O}[\![y]\!]`.
* {forward}`PowerSeries.rescale_mem_substSubring_of_mul_pow`: over any commutative ring $`K`, if
  $`\theta, \theta', y' \in K[\![X]\!]` satisfy
  {forward_lean (ns := PowerSeries)}`constantCoeff θ = 1`,
  {forward_lean (ns := PowerSeries)}`constantCoeff θ' = 1`,
  $`\operatorname{rescale}(a, \theta') = \theta^N \cdot R_1`, and
  $`\operatorname{rescale}(a, y' \cdot \theta'^k) = (\theta^N)^k \cdot R_k` with
  $`R_1, R_k \in \mathcal{O}[\![y]\!]`, then
  $`\operatorname{rescale}(a, y') \in \mathcal{O}[\![y]\!]`.
* {forward}`PowerSeries.mem_of_rescale_mem_substSubring` and
  {forward}`PowerSeries.mem_of_rescale_mul_pow`: if moreover
  $`\operatorname{coeff}(1, y) \in \mathcal{O}` and
  {forward_lean (ns := PowerSeries)}`coeff 1 y' = 1`, then the multiplier $`a` lies in
  $`\mathcal{O}`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[src/Lib/CM/Integrality/IsogenyIntegrality.lean][IsogenyIntegrality]: the source's
rescaling-integrality lemma for the translated coordinate in the integral series ring and the
source's norm-at-most-one lemma for maps into the lattice, generalized from $`\mathbb{C}_p` and
$`k = 3` to arbitrary subrings $`\mathcal{O} \le K` of a commutative ring $`K` and arbitrary
exponent $`k : \mathbb{N}`. {forward}`PowerSeries.coeff_two_mem_of_mem_substSubring` and
{forward}`PowerSeries.subst_map_subtype_injective` are adapted from the source's
quadratic-coefficient norm bound for series generators in
[src/Lib/CM/Integrality/LogTheta.lean][LogTheta] and the source's substitution-injectivity lemma for
series generators in [src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] (same
commit), generalized from series generators over $`\mathbb{C}_p` to arbitrary subrings
$`\mathcal{O} \le K`. {forward}`PowerSeries.rescale_mem_substSubring` is adapted from the source's
rescaling-membership lemma for series generators in
[src/Lib/CM/FormalGroup/IntegralParameter.lean][IntegralParameter] (same commit), with the same
generalization; {forward}`PowerSeries.subst_mem_substSubring` is the substitution statement behind
it. {forward}`PowerSeries.substSubring_le_of_mem` and
{forward}`PowerSeries.substSubring_map_subtype_subst_eq` port the PR's inclusion lemma for
substitution subalgebras of a formal coordinate and the PR's equality criterion for substitution
subalgebras of a formal coordinate from the closed TauCeti PR #47073 (Dharmavati213); the change of
generator is adapted from the source's existence lemma for a substitution inverse of a series
generator in the same grh-lean file, with the same generalization.
{forward}`PowerSeries.isClosed_substSubring` is adapted from the source's closedness lemma for
series generators in [src/Lib/CM/Integrality/LogTheta.lean][LogTheta] (same commit), generalized
from series generators over $`\mathbb{C}_p` to closed subrings $`\mathcal{O}` of a topological ring
$`K`. {forward}`PowerSeries.mem_substSubring_iff_coeff_subst_mem` is the set identity in its proof.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IsogenyIntegrality]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IsogenyIntegrality.lean
[LogTheta]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean
[IntegralParameter]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FormalGroup/IntegralParameter.lean
-/

public section

namespace PowerSeries

section CommRing

variable {K : Type*} [CommRing K] {𝒪 : Subring K} {y : K⟦X⟧}

/-- The subring $`\mathcal{O}[\![y]\!] \le K[\![X]\!]` of power series with coefficients in
{lean}`𝒪` evaluated at a power series {lean}`y` with zero constant term. -/
noncomputable def substSubring (𝒪 : Subring K) (y : K⟦X⟧) (hy₀ : constantCoeff y = 0) :
    Subring K⟦X⟧ :=
  ((substAlgHom (HasSubst.of_constantCoeff_zero' hy₀)).toRingHom.comp (map 𝒪.subtype)).range

/-- Unfolding lemma for {name}`PowerSeries.substSubring`. -/
theorem substSubring_def (𝒪 : Subring K) (y : K⟦X⟧) (hy₀ : constantCoeff y = 0) :
    substSubring 𝒪 y hy₀ =
      ((substAlgHom (HasSubst.of_constantCoeff_zero' hy₀)).toRingHom.comp (map 𝒪.subtype)).range :=
  (rfl)

/-- Membership in {lean}`PowerSeries.substSubring 𝒪 y hy₀`. -/
theorem mem_substSubring_iff {hy₀ : constantCoeff y = 0} {f : K⟦X⟧} :
    f ∈ substSubring 𝒪 y hy₀ ↔ ∃ g : 𝒪⟦X⟧, (g.map 𝒪.subtype).subst y = f := by
  simp [substSubring_def, coe_substAlgHom]

/-- The generator {lean}`y` belongs to {lean}`PowerSeries.substSubring 𝒪 y hy₀`. -/
@[simp]
theorem self_mem_substSubring (𝒪 : Subring K) (hy₀ : constantCoeff y = 0) :
    y ∈ substSubring 𝒪 y hy₀ :=
  mem_substSubring_iff.2 ⟨X, by rw [map_X, subst_X (HasSubst.of_constantCoeff_zero' hy₀)]⟩

/-- Substituting {lean}`y` with {lean}`constantCoeff y = 0` into $`g \in \mathcal{O}[\![X]\!]` keeps
the constant term.
-/
@[simp]
theorem constantCoeff_map_subtype_subst (hy₀ : constantCoeff y = 0) (g : 𝒪⟦X⟧) :
    constantCoeff ((g.map 𝒪.subtype).subst y) = constantCoeff g := by
  rw [constantCoeff_subst_of_constantCoeff_zero' hy₀, constantCoeff_map, Subring.coe_subtype,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Every element of $`\mathcal{O}[\![y]\!]` has constant term in {lean}`𝒪`. -/
theorem constantCoeff_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) : constantCoeff f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [constantCoeff_map_subtype_subst hy₀]
  exact (constantCoeff g).property

/-- A constant series {lean}`C a` lies in {lean}`PowerSeries.substSubring 𝒪 y hy₀` iff
$`a \in \mathcal{O}`. -/
@[simp]
theorem C_mem_substSubring_iff {hy₀ : constantCoeff y = 0} {a : K} :
    C a ∈ substSubring 𝒪 y hy₀ ↔ a ∈ 𝒪 := by
  refine ⟨fun h => by simpa using constantCoeff_mem_of_mem_substSubring h, fun ha => ?_⟩
  exact mem_substSubring_iff.2 ⟨C ⟨a, ha⟩, by rw [map_C, subst_C]; rfl⟩

/-- If {lean}`coeff 1 y ∈ 𝒪`, then every element of $`\mathcal{O}[\![y]\!]` has linear coefficient
in {lean}`𝒪`. -/
theorem coeff_one_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) : coeff 1 f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [coeff_one_subst hy₀, coeff_map]
  exact 𝒪.mul_mem (coeff 1 g).property hy₁

/-- *Quadratic coefficient in $`\mathcal{O}[\![y]\!]`.* If the linear coefficient of {lean}`y` lies
in {lean}`𝒪` and is right-regular, then every $`f \in \mathcal{O}[\![y]\!]` whose linear coefficient
vanishes has quadratic coefficient in {lean}`𝒪`. -/
theorem coeff_two_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    (hreg : IsRightRegular (coeff 1 y)) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀)
    (hf₁ : coeff 1 f = 0) : coeff 2 f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  -- `coeff 1 (g (y)) = coeff 1 g * coeff 1 y`, so regularity kills `coeff 1 g`
  have hg₁ : ((coeff 1 g : 𝒪) : K) = 0 :=
    hreg (by simpa [coeff_one_subst hy₀, coeff_map] using hf₁)
  -- `coeff 2 (g (y)) = coeff 1 g * coeff 2 y + coeff 2 g * coeff 1 y ^ 2`
  rw [coeff_two_subst hy₀]
  simp only [coeff_map, Subring.coe_subtype, smul_eq_mul]
  rw [hg₁, zero_mul, zero_add]
  exact 𝒪.mul_mem (coeff 2 g).property (𝒪.pow_mem hy₁ 2)

/-- For $`y \ne 0` over a ring without zero divisors, $`g \mapsto g (y)` is injective on
{lean}`𝒪⟦X⟧`: every element of $`\mathcal{O}[\![y]\!]` has a unique representative. -/
theorem subst_map_subtype_injective [NoZeroDivisors K] (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) :
    Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y := by
  have h := (substAlgHom_injective (R := K) (HasSubst.of_constantCoeff_zero' hy₀) hy).comp
    (map_injective 𝒪.subtype Subtype.val_injective)
  rwa [coe_substAlgHom] at h

/-- *Unit criterion in $`\mathcal{O}[\![y]\!]`.* If $`f \in \mathcal{O}[\![y]\!]` has constant term
equal to a unit of {lean}`𝒪`, then {lean}`f` is invertible in $`\mathcal{O}[\![y]\!]`. -/
theorem exists_mul_eq_one_of_mem_substSubring {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) {u : 𝒪ˣ} (hu : (u : K) = constantCoeff f) :
    ∃ s ∈ substSubring 𝒪 y hy₀, f * s = 1 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  have hconst : constantCoeff g = (u : 𝒪) :=
    Subtype.ext ((constantCoeff_map_subtype_subst hy₀ g).symm.trans hu.symm)
  have hg : IsUnit g := isUnit_iff_constantCoeff.2 (hconst ▸ u.isUnit)
  obtain ⟨g', hg'⟩ := hg.exists_right_inv
  refine ⟨(g'.map 𝒪.subtype).subst y, mem_substSubring_iff.2 ⟨g', rfl⟩, ?_⟩
  have hsubst : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  rw [← coe_substAlgHom hsubst, ← map_mul, ← map_mul, hg', map_one, map_one]

/-- If {lean}`coeff 1 y ∈ 𝒪`, {lean}`coeff 1 y' = 1`, and
$`\operatorname{rescale}(a, y') \in \mathcal{O}[\![y]\!]`, then $`a \in \mathcal{O}`. -/
theorem mem_of_rescale_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {y' : K⟦X⟧} (hy'₁ : coeff 1 y' = 1) {a : K} (h : y'.rescale a ∈ substSubring 𝒪 y hy₀) :
    a ∈ 𝒪 := by
  have h1 := coeff_one_mem_of_mem_substSubring hy₁ h
  rwa [coeff_rescale, hy'₁, pow_one, mul_one] at h1

/-- *Rescaling integrality of a formal coordinate.* If $`\theta, \theta'` have constant term $`1`,
$`\operatorname{rescale}(a, \theta') = \theta^N \cdot R_1` with $`R_1 \in \mathcal{O}[\![y]\!]`, and
$`\operatorname{rescale}(a, y' \cdot \theta'^k) = (\theta^N)^k \cdot R_k` with
$`R_k \in \mathcal{O}[\![y]\!]`, then $`\operatorname{rescale}(a, y') \in \mathcal{O}[\![y]\!]`. -/
theorem rescale_mem_substSubring_of_mul_pow {hy₀ : constantCoeff y = 0}
    {θ θ' y' : K⟦X⟧} {a : K} {N k : ℕ}
    (hθ : constantCoeff θ = 1) (hθ' : constantCoeff θ' = 1)
    (hθ_rescale : ∃ R₁ ∈ substSubring 𝒪 y hy₀, θ'.rescale a = θ ^ N * R₁)
    (hy_rescale : ∃ Rₖ ∈ substSubring 𝒪 y hy₀, (y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ) :
    y'.rescale a ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨R₁, hR₁, hθ_eq⟩ := hθ_rescale
  obtain ⟨Rₖ, hRₖ, hy_eq⟩ := hy_rescale
  have hR₁_const : constantCoeff R₁ = 1 := by
    have hc := congrArg constantCoeff hθ_eq
    rw [constantCoeff_rescale, hθ', map_mul, map_pow, hθ, one_pow, one_mul] at hc
    exact hc.symm
  obtain ⟨S, hS, hR₁S⟩ :=
    exists_mul_eq_one_of_mem_substSubring hR₁ (u := 1) (by simpa using hR₁_const.symm)
  have hθ_unit : IsUnit ((θ ^ N) ^ k) :=
    ((isUnit_iff_constantCoeff.2 (hθ ▸ isUnit_one)).pow N).pow k
  have hquot : y'.rescale a * R₁ ^ k = Rₖ := by
    rw [map_mul, map_pow, hθ_eq, mul_pow] at hy_eq
    exact hθ_unit.mul_left_cancel (by rw [← hy_eq]; ring)
  have hy_val : y'.rescale a = Rₖ * S ^ k := by
    rw [← hquot, mul_assoc, ← mul_pow, hR₁S, one_pow, mul_one]
  rw [hy_val]
  exact mul_mem hRₖ (pow_mem hS k)

/-- *Multiplier integrality from rescaling.* Under the hypotheses of
{name}`PowerSeries.rescale_mem_substSubring_of_mul_pow`, if {lean}`coeff 1 y ∈ 𝒪` and
{lean}`coeff 1 y' = 1`, then $`a \in \mathcal{O}`. -/
theorem mem_of_rescale_mul_pow {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {θ θ' y' : K⟦X⟧} {a : K} {N k : ℕ}
    (hθ : constantCoeff θ = 1) (hθ' : constantCoeff θ' = 1) (hy'₁ : coeff 1 y' = 1)
    (hθ_rescale : ∃ R₁ ∈ substSubring 𝒪 y hy₀, θ'.rescale a = θ ^ N * R₁)
    (hy_rescale : ∃ Rₖ ∈ substSubring 𝒪 y hy₀, (y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ) :
    a ∈ 𝒪 :=
  mem_of_rescale_mem_substSubring hy₁ hy'₁
    (rescale_mem_substSubring_of_mul_pow hθ hθ' hθ_rescale hy_rescale)

/-- *Substitution stays in $`\mathcal{O}[\![y]\!]`.* If $`h \in \mathcal{O}[\![y]\!]` can be
substituted (its constant term is nilpotent, for instance zero), then
$`g(h) \in \mathcal{O}[\![y]\!]` for every $`g \in \mathcal{O}[\![X]\!]`. -/
theorem subst_mem_substSubring {hy₀ : constantCoeff y = 0} {h : K⟦X⟧}
    (hh : h ∈ substSubring 𝒪 y hy₀) (hh₀ : HasSubst h) (g : 𝒪⟦X⟧) :
    (g.map 𝒪.subtype).subst h ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨k, rfl⟩ := mem_substSubring_iff.1 hh
  -- the representative `k` of `h` has the same constant term, so it can be substituted too
  -- `HasSubst` is nilpotence of the `MvPowerSeries` constant coefficient, which is
  -- definitionally the `PowerSeries` one; `h'` and `hkK` restate it with the latter
  have hk : HasSubst k := by
    have h' : IsNilpotent (constantCoeff ((k.map 𝒪.subtype).subst y)) := hh₀
    rw [constantCoeff_map_subtype_subst hy₀] at h'
    exact (IsNilpotent.map_iff (f := 𝒪.subtype) Subtype.val_injective).1 h'
  have hkK : HasSubst (k.map 𝒪.subtype) :=
    show IsNilpotent (constantCoeff (k.map 𝒪.subtype)) by
      rw [constantCoeff_map]
      exact hk.map 𝒪.subtype
  -- `g (k (y)) = (g (k)) (y)`, and `g (k)` has coefficients in `𝒪`
  -- `map_subst` is stated with `MvPowerSeries.map`, which `PowerSeries.map` unfolds to
  have hmap : PowerSeries.map 𝒪.subtype (g.subst k) =
      (g.map 𝒪.subtype).subst (k.map 𝒪.subtype) :=
    map_subst hk g
  refine mem_substSubring_iff.2 ⟨g.subst k, ?_⟩
  rw [hmap, subst_comp_subst_apply hkK (HasSubst.of_constantCoeff_zero' hy₀)]

/-- *Rescaling stays in $`\mathcal{O}[\![y]\!]`.* If $`y(aX) \in \mathcal{O}[\![y]\!]`, then
$`f(aX) \in \mathcal{O}[\![y]\!]` for every $`f \in \mathcal{O}[\![y]\!]`. -/
theorem rescale_mem_substSubring {hy₀ : constantCoeff y = 0} {a : K}
    (ha : rescale a y ∈ substSubring 𝒪 y hy₀) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) :
    rescale a f ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [rescale_subst (HasSubst.of_constantCoeff_zero' hy₀)]
  refine subst_mem_substSubring ha (HasSubst.of_constantCoeff_zero' ?_) g
  rw [constantCoeff_rescale, hy₀]

/-- *Change of generator, inclusion.* If $`f \in \mathcal{O}[\![y]\!]` has zero constant term, then
$`\mathcal{O}[\![f]\!] \le \mathcal{O}[\![y]\!]`. -/
theorem substSubring_le_of_mem {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : f ∈ substSubring 𝒪 y hy₀) :
    substSubring 𝒪 f hf₀ ≤ substSubring 𝒪 y hy₀ := by
  intro k hk
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hk
  exact subst_mem_substSubring hf (HasSubst.of_constantCoeff_zero' hf₀) g

/-- *Change of generator.* If $`g \in \mathcal{O}[\![X]\!]` has zero constant term and linear
coefficient a unit of {lean}`𝒪`, then $`\mathcal{O}[\![g(y)]\!] = \mathcal{O}[\![y]\!]`: the
compositional inverse of {lean}`g` over {lean}`𝒪` expresses {lean}`y` as a series in $`g(y)`. -/
theorem substSubring_map_subtype_subst_eq {hy₀ : constantCoeff y = 0} {g : 𝒪⟦X⟧}
    (hg₁ : IsUnit (coeff 1 g)) (hf₀ : constantCoeff ((g.map 𝒪.subtype).subst y) = 0) :
    substSubring 𝒪 ((g.map 𝒪.subtype).subst y) hf₀ = substSubring 𝒪 y hy₀ := by
  have hg₀ : constantCoeff g = 0 :=
    Subtype.val_injective ((constantCoeff_map_subtype_subst hy₀ g).symm.trans hf₀)
  refine le_antisymm (substSubring_le_of_mem hf₀ (mem_substSubring_iff.2 ⟨g, rfl⟩))
    (substSubring_le_of_mem hy₀ ?_)
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  have hgK : HasSubst (g.map 𝒪.subtype) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_map, hg₀, map_zero])
  -- `map_subst` is stated with `MvPowerSeries.map`, which `PowerSeries.map` unfolds to
  have hmap : PowerSeries.map 𝒪.subtype ((g.substInvOfIsUnit hg₁).subst g) =
      ((g.substInvOfIsUnit hg₁).map 𝒪.subtype).subst (g.map 𝒪.subtype) :=
    map_subst (HasSubst.of_constantCoeff_zero' hg₀) _
  refine mem_substSubring_iff.2 ⟨g.substInvOfIsUnit hg₁, ?_⟩
  rw [← subst_comp_subst_apply hgK hy, ← hmap, subst_substInvOfIsUnit_left g hg₀ hg₁, map_X,
    subst_X hy]

/-- *Change of generator, by linear coefficients.* Suppose {lean}`coeff 1 y ∈ 𝒪`, and
$`f \in \mathcal{O}[\![y]\!]` has zero constant term and linear coefficient a unit {lean}`u` of
{lean}`𝒪`. Then $`\mathcal{O}[\![f]\!] = \mathcal{O}[\![y]\!]`. -/
theorem substSubring_eq_of_mem {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪) {f : K⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : f ∈ substSubring 𝒪 y hy₀) {u : 𝒪ˣ}
    (hf₁ : (u : K) = coeff 1 f) : substSubring 𝒪 f hf₀ = substSubring 𝒪 y hy₀ := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  -- `coeff 1 f = coeff 1 g * coeff 1 y` is a unit of `𝒪`, so `coeff 1 g` is one too.
  have hgy : ((coeff 1 g : 𝒪) : K) * coeff 1 y = u := by
    rw [hf₁, coeff_one_subst hy₀]
    simp
  have hgyO : coeff 1 g * (⟨coeff 1 y, hy₁⟩ : 𝒪) = u := Subtype.ext hgy
  exact substSubring_map_subtype_subst_eq (isUnit_of_mul_isUnit_left (hgyO ▸ u.isUnit)) hf₀

/-- *Membership through the compositional inverse.* If {lean}`coeff 1 y` is a unit, then
$`f \in \mathcal{O}[\![y]\!]` exactly when every coefficient of $`f (y^{-1})` lies in {lean}`𝒪`,
where $`y^{-1}` is the compositional inverse {lean}`PowerSeries.substInvOfIsUnit y hy₁`. -/
theorem mem_substSubring_iff_coeff_subst_mem {hy₀ : constantCoeff y = 0}
    (hy₁ : IsUnit (coeff 1 y)) {f : K⟦X⟧} :
    f ∈ substSubring 𝒪 y hy₀ ↔ ∀ n, coeff n (f.subst (y.substInvOfIsUnit hy₁)) ∈ 𝒪 := by
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  have hz : HasSubst (y.substInvOfIsUnit hy₁) := HasSubst.substInvOfIsUnit y hy₁
  refine ⟨fun hf n ↦ ?_, fun hf ↦ mem_substSubring_iff.2 ⟨mk fun n ↦ ⟨_, hf n⟩, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
    rw [subst_comp_subst_apply hy hz, subst_substInvOfIsUnit_right y hy₀ hy₁, X_subst, coeff_map]
    exact (coeff n g).property
  · have hmk : (mk fun n ↦ (⟨_, hf n⟩ : 𝒪)).map 𝒪.subtype =
        f.subst (y.substInvOfIsUnit hy₁) := by
      ext n
      simp
    rw [hmk, subst_comp_subst_apply hz hy, subst_substInvOfIsUnit_left y hy₀ hy₁, X_subst]

open scoped WithPiTopology in
/-- *$`\mathcal{O}[\![y]\!]` is closed.* If {lean}`𝒪` is a closed subring of a topological ring
{lean}`K` and {lean}`coeff 1 y` is a unit, then $`\mathcal{O}[\![y]\!]` is closed in {lean}`K⟦X⟧`
for the topology of coefficientwise convergence. -/
theorem isClosed_substSubring [TopologicalSpace K] [IsTopologicalRing K]
    (h𝒪 : IsClosed (𝒪 : Set K)) {hy₀ : constantCoeff y = 0} (hy₁ : IsUnit (coeff 1 y)) :
    IsClosed (substSubring 𝒪 y hy₀ : Set K⟦X⟧) := by
  have hz₀ := constantCoeff_substInvOfIsUnit y hy₁
  have h : (substSubring 𝒪 y hy₀ : Set K⟦X⟧) =
      ⋂ n, (fun f : K⟦X⟧ ↦ coeff n (f.subst (y.substInvOfIsUnit hy₁))) ⁻¹' 𝒪 := by
    ext f
    simp [mem_substSubring_iff_coeff_subst_mem hy₁]
  rw [h]
  refine isClosed_iInter fun n ↦ h𝒪.preimage ?_
  exact (WithPiTopology.continuous_coeff K n).comp
    (continuous_id.powerSeries_subst continuous_const fun _ ↦ hz₀)

/-- A polynomial with coefficients in {lean}`𝒪` evaluated at an element of $`\mathcal{O}[\![y]\!]`
stays in $`\mathcal{O}[\![y]\!]`.
-/
theorem aeval_mem_substSubring {hy₀ : constantCoeff y = 0} {x : K⟦X⟧}
    (hx : x ∈ substSubring 𝒪 y hy₀) {P : Polynomial K} (hP : ∀ i, P.coeff i ∈ 𝒪) :
    Polynomial.aeval x P ∈ substSubring 𝒪 y hy₀ := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, PowerSeries.algebraMap_eq]
  exact mul_mem (C_mem_substSubring_iff.mpr (hP i)) (pow_mem hx i)

end CommRing

end PowerSeries
