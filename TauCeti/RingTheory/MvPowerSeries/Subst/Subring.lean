/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Subst.Subring
import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Subrings of multivariate power series in a family of generators

Let $`\mathcal{O}` be a subring of a commutative ring $`K` and let
{forward_lean}`(a : σ → MvPowerSeries τ K)` be a family that can be substituted. The *substitution
subring* {forward}`MvPowerSeries.substSubring` 𝒪 a ha (written informally as
$`\mathcal{O}[\![a]\!]`) is the image of {forward_lean}`MvPowerSeries σ 𝒪` under the map
sending $`G` to {name}`MvPowerSeries.subst` of $`a` into the image of $`G` under
{name}`MvPowerSeries.map` of {name}`Subring.subtype`: the series $`G(a_1, \ldots, a_k)` with
coefficients of $`G` in $`\mathcal{O}`.
It is the multivariate analogue of {name}`PowerSeries.substSubring`.

* {forward}`MvPowerSeries.C_mem_substSubring`, {forward}`MvPowerSeries.smul_mem_substSubring`:
  $`\mathcal{O}[\![a]\!]` contains the constants from $`\mathcal{O}` and is closed under
  multiplication by them.
* {forward}`MvPowerSeries.constantCoeff_mem_of_mem_substSubring`: if every $`a(i)` has constant term
  zero, every element of $`\mathcal{O}[\![a]\!]` has constant term in $`\mathcal{O}`.
* {forward}`MvPowerSeries.exists_mul_eq_one_of_mem_substSubring`: an element of
  $`\mathcal{O}[\![a]\!]` whose constant term is a unit of $`\mathcal{O}` is invertible in
  $`\mathcal{O}[\![a]\!]`.
* {forward}`MvPowerSeries.powerSeries_subst_mem_substSubring`: if $`a(i) = y(L)` for a one-variable
  series $`y` and some $`L`, then $`v(L) \in \mathcal{O}[\![a]\!]` for every
  $`v \in \mathcal{O}[\![y]\!]`.

## References

* Ported from the source's definition of the series ring multiSeriesRing, the source's membership
  criterion for that ring, the source's lemma that constants lie in that ring, the source's lemma
  that the ring is closed under scalar multiplication, the source's bound on the norm of the
  constant coefficient of its elements, the source's unit criterion for that ring and the source's
  substitution-membership lemma for that ring in [src/Lib/CM/Integrality/LogTheta.lean][LogTheta] of
  https://github.com/leanprover-community/riemann-hypothesis at
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean), generalized from the series $`y(\mu_i z)` of a CM lattice
  over the integers of $`\mathbb{C}_p` to any substitutable family over any subring.

[LogTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/CM/Integrality/LogTheta.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace MvPowerSeries

variable {σ τ K : Type*} [CommRing K] {𝒪 : Subring K} {a : σ → MvPowerSeries τ K}

/-- The subring $`\mathcal{O}[\![a]\!]` of the series $`G(a)` with $`G` a power series in the
variables {lean}`σ` with coefficients in {lean}`𝒪`, for a family {lean}`a` of power series that can
be substituted. -/
noncomputable def substSubring (𝒪 : Subring K) (a : σ → MvPowerSeries τ K) (ha : HasSubst a) :
    Subring (MvPowerSeries τ K) :=
  ((substAlgHom ha).toRingHom.comp (map 𝒪.subtype)).range

/-- Unfolding lemma for {name}`MvPowerSeries.substSubring`. -/
theorem substSubring_def (𝒪 : Subring K) (a : σ → MvPowerSeries τ K) (ha : HasSubst a) :
    substSubring 𝒪 a ha = ((substAlgHom ha).toRingHom.comp (map 𝒪.subtype)).range :=
  (rfl)

/-- Membership in {lean}`MvPowerSeries.substSubring 𝒪 a ha`. -/
theorem mem_substSubring_iff {ha : HasSubst a} {f : MvPowerSeries τ K} :
    f ∈ substSubring 𝒪 a ha ↔ ∃ G : MvPowerSeries σ 𝒪, (G.map 𝒪.subtype).subst a = f := by
  simp [substSubring_def, coe_substAlgHom]

/-- Each generator {lean}`a i` belongs to {lean}`MvPowerSeries.substSubring 𝒪 a ha`. -/
@[simp]
theorem apply_mem_substSubring (𝒪 : Subring K) (ha : HasSubst a) (i : σ) :
    a i ∈ substSubring 𝒪 a ha :=
  mem_substSubring_iff.2 ⟨X i, by rw [map_X, subst_X ha]⟩

/-- A constant series {lean}`C c` with $`c \in \mathcal{O}` belongs to
{lean}`MvPowerSeries.substSubring 𝒪 a ha`. -/
theorem C_mem_substSubring {ha : HasSubst a} {c : K} (hc : c ∈ 𝒪) :
    C c ∈ substSubring 𝒪 a ha :=
  mem_substSubring_iff.2 ⟨C ⟨c, hc⟩, by rw [map_C, subst_C, Subring.subtype_apply]⟩

/-- {lean}`MvPowerSeries.substSubring 𝒪 a ha` is closed under multiplication by elements of
{lean}`𝒪`. -/
theorem smul_mem_substSubring {ha : HasSubst a} {c : K} (hc : c ∈ 𝒪) {f : MvPowerSeries τ K}
    (hf : f ∈ substSubring 𝒪 a ha) : c • f ∈ substSubring 𝒪 a ha := by
  rw [smul_eq_C_mul]
  exact mul_mem (C_mem_substSubring hc) hf

/-- Substituting a family {lean}`a` of series without constant term into {lean}`G` with coefficients
in {lean}`𝒪` keeps the constant term. -/
@[simp]
theorem constantCoeff_map_subtype_subst (ha : HasSubst a) (ha₀ : ∀ i, constantCoeff (a i) = 0)
    (G : MvPowerSeries σ 𝒪) :
    constantCoeff ((G.map 𝒪.subtype).subst a) = constantCoeff G := by
  rw [constantCoeff_subst_of_constantCoeff_zero ha ha₀, constantCoeff_map, Subring.coe_subtype,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- If every generator has constant term zero, every element of
{lean}`MvPowerSeries.substSubring 𝒪 a ha` has constant term in {lean}`𝒪`. -/
theorem constantCoeff_mem_of_mem_substSubring {ha : HasSubst a}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries τ K} (hf : f ∈ substSubring 𝒪 a ha) :
    constantCoeff f ∈ 𝒪 := by
  obtain ⟨G, rfl⟩ := mem_substSubring_iff.1 hf
  rw [constantCoeff_map_subtype_subst ha ha₀]
  exact (constantCoeff G).property

/-- If every generator has constant term zero, a constant series {lean}`C c` belongs to
{lean}`MvPowerSeries.substSubring 𝒪 a ha` exactly when $`c \in \mathcal{O}`. -/
@[simp]
theorem C_mem_substSubring_iff {ha : HasSubst a} (ha₀ : ∀ i, constantCoeff (a i) = 0) {c : K} :
    C c ∈ substSubring 𝒪 a ha ↔ c ∈ 𝒪 :=
  ⟨fun h ↦ by simpa using constantCoeff_mem_of_mem_substSubring ha₀ h, C_mem_substSubring⟩

/-- *Unit criterion in $`\mathcal{O}[\![a]\!]`.* If every generator has constant term zero and
$`f \in \mathcal{O}[\![a]\!]` has constant term equal to a unit of {lean}`𝒪`, then {lean}`f` is
invertible in $`\mathcal{O}[\![a]\!]`. -/
theorem exists_mul_eq_one_of_mem_substSubring {ha : HasSubst a}
    (ha₀ : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries τ K} (hf : f ∈ substSubring 𝒪 a ha)
    {u : 𝒪ˣ} (hu : (u : K) = constantCoeff f) :
    ∃ s ∈ substSubring 𝒪 a ha, f * s = 1 := by
  obtain ⟨G, rfl⟩ := mem_substSubring_iff.1 hf
  have hconst : constantCoeff G = (u : 𝒪) :=
    Subtype.ext ((constantCoeff_map_subtype_subst ha ha₀ G).symm.trans hu.symm)
  obtain ⟨G', hG'⟩ := (isUnit_iff_constantCoeff.2 (hconst ▸ u.isUnit) : IsUnit G).exists_right_inv
  refine ⟨(G'.map 𝒪.subtype).subst a, mem_substSubring_iff.2 ⟨G', rfl⟩, ?_⟩
  rw [← coe_substAlgHom ha, ← map_mul, ← map_mul, hG', map_one, map_one]

/-- If the generator {lean}`a i` is $`y(L)` for a one-variable series {lean}`y` without constant
term, then $`v(L) \in \mathcal{O}[\![a]\!]` for every $`v \in \mathcal{O}[\![y]\!]`. -/
theorem powerSeries_subst_mem_substSubring {ha : HasSubst a} {y : PowerSeries K}
    {hy₀ : PowerSeries.constantCoeff y = 0} {v : PowerSeries K}
    (hv : v ∈ PowerSeries.substSubring 𝒪 y hy₀) {L : MvPowerSeries τ K}
    (hL : PowerSeries.HasSubst L) {i : σ} (hi : a i = y.subst L) :
    v.subst L ∈ substSubring 𝒪 a ha := by
  -- If `v = g(y)` with `g` over `𝒪`, then `v(L) = g(a i)` is `g(X i)` evaluated at `a`.
  obtain ⟨g, rfl⟩ := PowerSeries.mem_substSubring_iff.1 hv
  refine mem_substSubring_iff.2 ⟨g.subst (X i), ?_⟩
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), map_X,
    subst_powerSeriesSubst ha (PowerSeries.HasSubst.X i), subst_X ha, hi,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hy₀) hL]

end MvPowerSeries
