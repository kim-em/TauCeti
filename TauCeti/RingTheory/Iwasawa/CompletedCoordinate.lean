/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Tower
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The Iwasawa algebra $`O[\![T]\!]` as the completed group algebra $`O[[\mathbb{Z}_p]]`

Let $`p` be a prime and let $`O` be a local ring, complete for its maximal ideal $`\mathfrak{m}`, in
which $`p` is not a unit ($`hp : (p : O) \in \mathfrak{m}`); the integers of a finite extension of
$`\mathbb{Q}_p` are the example to keep in mind. The level coordinates
$`O[\![T]\!] \to O[\mathbb{Z}/p^n]`, $`T \mapsto [1] - 1` ({name}`TauCeti.Iwasawa.levelCoordinate`),
are compatible with the reductions $`\mathbb{Z}/p^n \to \mathbb{Z}/p^m`, and the congruence tower
$`\mathbb{Z}_p \to \mathbb{Z}/p^n` is cofinal among the finite quotients of $`\mathbb{Z}_p`. So they
assemble into an $`O`-algebra map into the completed group algebra of $`\mathbb{Z}_p` (written
multiplicatively),

  {forward}`TauCeti.Iwasawa.completedCoordinate` $`hp`, an $`O`-algebra map
  $`O[\![T]\!] \to O[[\mathbb{Z}_p]]`, $`T \mapsto \gamma - 1`, $`1 + T \mapsto \gamma`,

where $`\gamma` is the topological generator $`1 \in \mathbb{Z}_p`. Its projection onto
$`O[\mathbb{Z}/p^n]` is the level coordinate. Like the level coordinates, it is the only
$`O`-algebra map sending $`T` to $`\gamma - 1`, with no continuity assumption: its projections to
the finite levels are pinned down by the uniqueness of the level coordinates.

It is injective because the level coordinates separate points, $`\bigcap_n (\omega_n) = 0`. Over a
noetherian $`O` it is also surjective, because every compatible family of elements of the levels
$`O[\mathbb{Z}/p^n]` comes from a series ({name}`TauCeti.Iwasawa.range_iwasawaCoordinate`), so it is
an $`O`-algebra isomorphism {forward}`TauCeti.Iwasawa.completedCoordinateEquiv` $`hp` from
$`O[\![T]\!]` to $`O[[\mathbb{Z}_p]]`. For $`O = \mathbb{Z}_p` it is the
power-series coordinate {name}`TauCeti.completedGroupAlgebra.powerSeriesCoordinate` attached to
$`\gamma`, constructed there by evaluating power series at the topologically nilpotent element
$`\gamma - 1`; the construction here needs no topology on $`O`. A change of generator
$`\gamma \mapsto \gamma^u` is the substitution $`T \mapsto (1 + T)^u - 1`
({name}`TauCeti.completedGroupAlgebra.powerSeriesCoordinate_padicPow_apply`).

## Main definitions

* {forward}`TauCeti.Iwasawa.completedCoordinate` $`hp`: the $`O`-algebra map from $`O[\![T]\!]` to
  $`O[[\mathbb{Z}_p]]` with $`T \mapsto \gamma - 1`.
* {forward}`TauCeti.Iwasawa.completedCoordinateEquiv` $`hp`: over a noetherian $`O`, the
  $`O`-algebra isomorphism from $`O[\![T]\!]` to $`O[[\mathbb{Z}_p]]`.

## Main results

* {forward}`TauCeti.Iwasawa.towerProj_of_ofAdd`: the projection onto $`O[\mathbb{Z}/p^n]` sends a
  group element $`a \in \mathbb{Z}_p` to its reduction modulo $`p^n`.
* {forward}`TauCeti.Iwasawa.towerProj_completedCoordinate`: the projection onto $`O[\mathbb{Z}/p^n]`
  is the level coordinate.
* {forward}`TauCeti.Iwasawa.completedCoordinate_X`,
  {forward}`TauCeti.Iwasawa.completedCoordinate_one_add_X`,
  {forward}`TauCeti.Iwasawa.completedCoordinate_one_add_X_pow`: $`T \mapsto \gamma - 1`,
  $`1 + T \mapsto \gamma` and $`(1 + T)^k \mapsto \gamma^k`.
* {forward}`TauCeti.Iwasawa.completedCoordinate_unique`: an $`O`-algebra map
  $`O[\![T]\!] \to O[[\mathbb{Z}_p]]` sending $`T` to $`\gamma - 1` is the completed coordinate.
* {forward}`TauCeti.Iwasawa.completedCoordinate_injective`: the completed coordinate is injective.
* {forward}`TauCeti.Iwasawa.completedCoordinate_surjective`: over a noetherian $`O` the completed
  coordinate is surjective.
* {forward}`TauCeti.completedGroupAlgebra.isDomain_of_continuousMulEquiv`: over a complete
  noetherian local domain $`O` in which $`p` is not a unit, the completed group algebra of a copy of
  $`\mathbb{Z}_p` is a domain.
* {forward}`TauCeti.completedGroupAlgebra.infinite_of_continuousMulEquiv`: over a complete
  noetherian local ring $`O` in which $`p` is not a unit, the completed group algebra of a copy of
  $`\mathbb{Z}_p` is infinite.
* {forward}`TauCeti.completedGroupAlgebra.hasFiniteQuotients_of_continuousMulEquiv`: over a finite
  field $`k` of characteristic $`p`, the completed group algebra $`k[[U]] \cong k[\![T]\!]` of a
  copy $`U` of $`\mathbb{Z}_p` has finite quotients by its nonzero ideals.
* {forward}`TauCeti.Iwasawa.completedCoordinate_eq_powerSeriesCoordinate`,
  {forward}`TauCeti.Iwasawa.completedCoordinateEquiv_eq_powerSeriesCoordinate`: over $`\mathbb{Z}_p`
  it is the power-series coordinate attached to $`\gamma`, as a map and as an isomorphism.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Proposition
  (5.3.5), pp. 290–291.
* L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Theorem 7.1.
-/

public section

open IsLocalRing PowerSeries

namespace TauCeti.Iwasawa

open completedGroupAlgebra (of towerProj)

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]

/-- *The Iwasawa coordinate on the completed group algebra of $`\mathbb{Z}_p`.* For a local ring
{lean}`O`, complete for its maximal ideal, in which {lean}`p` is not a unit, the {lean}`O`-algebra
map from $`O[\![T]\!]` to $`O[[\mathbb{Z}_p]]` assembled from the level coordinates
$`O[\![T]\!] \to O[\mathbb{Z}/p^n]` along the congruence tower of $`\mathbb{Z}_p`. It sends $`T` to
$`\gamma - 1` for the topological generator $`\gamma = 1` of $`\mathbb{Z}_p`
({forward}`completedCoordinate_X`), and is the unique {lean}`O`-algebra map doing so
({forward}`completedCoordinate_unique`). -/
noncomputable def completedCoordinate :
    O⟦X⟧ →ₐ[O] completedGroupAlgebra O (Multiplicative ℤ_[p]) :=
  completedGroupAlgebra.towerLift (FiniteQuotientTower.padicTower p) (levelCoordinate hp)
    fun _ _ h F ↦ by rw [← levelTransition_apply, levelTransition_levelCoordinate]

omit [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] in
/-- The projection of $`O[[\mathbb{Z}_p]]` onto $`O[\mathbb{Z}/p^n]` sends a group element
$`a \in \mathbb{Z}_p` to its reduction modulo $`p^n`. This is the simp normal form, reached through
{name}`completedGroupAlgebra.towerProj_of` and {name}`FiniteQuotientTower.padicTower_q_ofAdd`. -/
theorem towerProj_of_ofAdd (n : ℕ) (a : ℤ_[p]) :
    towerProj O (FiniteQuotientTower.padicTower p) n
        (of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd a)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (PadicInt.toZModPow n a)) 1 := by
  rw [completedGroupAlgebra.towerProj_of, FiniteQuotientTower.padicTower_q_ofAdd]

/-- *The finite levels of the completed coordinate*: its projection onto $`O[\mathbb{Z}/p^n]` is the
level coordinate. -/
@[simp]
theorem towerProj_completedCoordinate (n : ℕ) (F : O⟦X⟧) :
    towerProj O (FiniteQuotientTower.padicTower p) n (completedCoordinate hp F) =
      levelCoordinate hp n F :=
  completedGroupAlgebra.towerProj_towerLift _ n F

/-- The completed coordinate sends $`T` to $`\gamma - 1`, for the topological generator
$`\gamma = 1` of $`\mathbb{Z}_p`. -/
@[simp]
theorem completedCoordinate_X :
    completedCoordinate hp X = of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1 :=
  completedGroupAlgebra.ext_towerProj (T := FiniteQuotientTower.padicTower p) fun n ↦ by simp

/-- The completed coordinate sends $`1 + T` to the topological generator $`\gamma = [1]` of
$`\mathbb{Z}_p`. -/
@[simp]
theorem completedCoordinate_one_add_X :
    completedCoordinate hp (1 + X) = of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) := by
  rw [map_add, map_one, completedCoordinate_X, add_sub_cancel]

/-- The completed coordinate sends $`(1 + T)^k` to the group element $`\gamma^k = [k]`. -/
@[simp]
theorem completedCoordinate_one_add_X_pow (k : ℕ) :
    completedCoordinate hp ((1 + X) ^ k) =
      of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd (k : ℤ_[p])) := by
  rw [map_pow, completedCoordinate_one_add_X, ← map_pow, ← ofAdd_nsmul, nsmul_one]

/-- *Uniqueness of the completed coordinate.* An {lean}`O`-algebra map
$`O[\![T]\!] \to O[[\mathbb{Z}_p]]` sending $`T` to $`\gamma - 1` is the completed coordinate; no
continuity is assumed. -/
theorem completedCoordinate_unique
    {φ : O⟦X⟧ →ₐ[O] completedGroupAlgebra O (Multiplicative ℤ_[p])}
    (hφ : φ X = of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1) :
    φ = completedCoordinate hp := by
  refine completedGroupAlgebra.algHom_ext_towerProj (T := FiniteQuotientTower.padicTower p) fun n ↦
    (levelCoordinate_unique hp n ?_).trans (levelCoordinate_unique hp n ?_).symm
  all_goals rw [AlgHom.comp_apply, ← levelCoordinate_X hp n, ← towerProj_completedCoordinate]
  rw [hφ, completedCoordinate_X]

/-- The completed coordinate is injective: the level coordinates separate the points of
$`O[\![T]\!]`. -/
theorem completedCoordinate_injective :
    Function.Injective (completedCoordinate hp) := fun F G h ↦
  iwasawaCoordinate_injective hp <| funext fun n ↦ by
    simpa using congrArg (towerProj O (FiniteQuotientTower.padicTower p) n) h

/-- Over a noetherian {lean}`O`, the completed coordinate is surjective: the projections of an
element of $`O[[\mathbb{Z}_p]]` to the levels $`O[\mathbb{Z}/p^n]` form a compatible family, which
comes from a series. -/
theorem completedCoordinate_surjective [IsNoetherianRing O] :
    Function.Surjective (completedCoordinate hp) := fun x ↦ by
  obtain ⟨F, hF⟩ : ∃ F, iwasawaCoordinate hp F =
      fun n ↦ towerProj O (FiniteQuotientTower.padicTower p) n x := by
    rw [← AlgHom.mem_range, range_iwasawaCoordinate, mem_levelLimit]
    exact fun m n h ↦ by rw [levelTransition_apply, completedGroupAlgebra.mapDomain_t_towerProj]
  refine ⟨F, completedGroupAlgebra.ext_towerProj (T := FiniteQuotientTower.padicTower p) fun n ↦ ?_⟩
  rw [towerProj_completedCoordinate, ← iwasawaCoordinate_apply, hF]

/-- *The Iwasawa algebra is the completed group algebra of $`\mathbb{Z}_p`.* For a noetherian local
ring {lean}`O`, complete for its maximal ideal, in which {lean}`p` is not a unit, the
{lean}`O`-algebra isomorphism from $`O[\![T]\!]` to $`O[[\mathbb{Z}_p]]` sending $`T` to
$`\gamma - 1`, for the topological generator $`\gamma = 1` of $`\mathbb{Z}_p`. -/
noncomputable def completedCoordinateEquiv [IsNoetherianRing O] :
    O⟦X⟧ ≃ₐ[O] completedGroupAlgebra O (Multiplicative ℤ_[p]) :=
  AlgEquiv.ofBijective (completedCoordinate hp)
    ⟨completedCoordinate_injective hp, completedCoordinate_surjective hp⟩

/-- The isomorphism {lean}`completedCoordinateEquiv hp` is the completed coordinate. -/
@[simp]
theorem coe_completedCoordinateEquiv [IsNoetherianRing O] :
    ⇑(completedCoordinateEquiv hp) = completedCoordinate hp :=
  AlgEquiv.coe_ofBijective _ _

/-- The inverse of the completed coordinate sends the group element $`\gamma^k = [k]` to
$`(1 + T)^k`. -/
@[simp]
theorem completedCoordinateEquiv_symm_of_ofAdd_natCast [IsNoetherianRing O] (k : ℕ) :
    (completedCoordinateEquiv hp).symm
        (of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd (k : ℤ_[p]))) = (1 + X) ^ k := by
  rw [AlgEquiv.symm_apply_eq, coe_completedCoordinateEquiv, completedCoordinate_one_add_X_pow]

/-- The inverse of the completed coordinate sends the topological generator $`\gamma = [1]` to
$`1 + T`. -/
@[simp]
theorem completedCoordinateEquiv_symm_of_ofAdd_one [IsNoetherianRing O] :
    (completedCoordinateEquiv hp).symm (of O (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1)) =
      1 + X := by
  rw [AlgEquiv.symm_apply_eq, coe_completedCoordinateEquiv, completedCoordinate_one_add_X]

/-- *Comparison with the power-series coordinate.* Over $`O = \mathbb{Z}_p`, the completed
coordinate is the power-series coordinate (a $`\mathbb{Z}_p`-algebra isomorphism from
$`\mathbb{Z}_p[\![T]\!]` to $`\mathbb{Z}_p[[\mathbb{Z}_p]]`) attached to the topological generator
$`\gamma = 1` of $`\mathbb{Z}_p`, defined by evaluating power series at $`\gamma - 1`. -/
theorem completedCoordinate_eq_powerSeriesCoordinate (hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]) :
    completedCoordinate hp =
      (completedGroupAlgebra.powerSeriesCoordinate (isProP_multiplicative_padicInt p)
        (topologicallyGenerates_ofAdd_one_padicInt p)).toAlgHom :=
  (completedCoordinate_unique hp (by simp)).symm

/-- *Comparison with the power-series coordinate, as isomorphisms.* Over $`O = \mathbb{Z}_p`, the
isomorphism {lean}`completedCoordinateEquiv hp` is the power-series coordinate attached to the
topological generator $`\gamma = 1` of $`\mathbb{Z}_p`. -/
theorem completedCoordinateEquiv_eq_powerSeriesCoordinate
    (hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p]) :
    completedCoordinateEquiv hp =
      completedGroupAlgebra.powerSeriesCoordinate (isProP_multiplicative_padicInt p)
        (topologicallyGenerates_ofAdd_one_padicInt p) :=
  AlgEquiv.coe_toAlgHom_injective <| by
    rw [← completedCoordinate_eq_powerSeriesCoordinate hp]
    exact AlgHom.coe_fn_injective (coe_completedCoordinateEquiv hp)

end TauCeti.Iwasawa

namespace TauCeti.completedGroupAlgebra

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
  [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]

/-- *The completed group algebra of a copy of $`\mathbb{Z}_p` is a domain*, over a complete
noetherian local domain {lean}`O` in which {lean}`p` is not a unit: through the Iwasawa coordinate
it is the power series ring $`O[\![T]\!]`. -/
theorem isDomain_of_continuousMulEquiv (hp : (p : O) ∈ maximalIdeal O) {U : Type*} [Group U]
    [TopologicalSpace U] (e : Multiplicative ℤ_[p] ≃ₜ* U) : IsDomain (completedGroupAlgebra O U) :=
  ((Iwasawa.completedCoordinateEquiv hp).trans (domCongr O e)).symm.toRingEquiv.toMulEquiv
    |>.isDomain _

omit [IsDomain O] in
/-- *The completed group algebra of a copy of $`\mathbb{Z}_p` is infinite*, over a complete
noetherian local ring {lean}`O` in which {lean}`p` is not a unit. -/
theorem infinite_of_continuousMulEquiv (hp : (p : O) ∈ maximalIdeal O) {U : Type*} [Group U]
    [TopologicalSpace U] (e : Multiplicative ℤ_[p] ≃ₜ* U) : Infinite (completedGroupAlgebra O U) :=
  .of_injective _ (((Iwasawa.completedCoordinateEquiv hp).trans (domCongr O e)).injective.comp
    (Polynomial.coe_injective O))

/-- *Finite quotients of $`k[[\mathbb{Z}_p]]`.* Over a finite field {lean}`k` of characteristic
{lean}`p`, the completed group algebra of a copy {lean}`U` of $`\mathbb{Z}_p`, which is isomorphic
to $`k[\![T]\!]`, has finite quotients: $`k[[U]] / I` is finite for every nonzero ideal $`I`. -/
theorem hasFiniteQuotients_of_continuousMulEquiv {k : Type*} [Field k] [Finite k] [CharP k p]
    {U : Type*} [Group U] [TopologicalSpace U] [IsMulCommutative U]
    (e : Multiplicative ℤ_[p] ≃ₜ* U) : Ring.HasFiniteQuotients (completedGroupAlgebra k U) :=
  have hp : (p : k) ∈ maximalIdeal k := by simp
  have : Finite (ResidueField k) := .of_surjective _ residue_surjective
  let φ := (Iwasawa.completedCoordinateEquiv hp).trans (domCongr k e)
  .of_surjective φ.toRingEquiv.toRingHom φ.surjective

end TauCeti.completedGroupAlgebra
