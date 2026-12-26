/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ENat.LeastBound
public import TauCeti.Topology.Algebra.Group.Torsion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomological dimension of a topological group

For a topological group $`G`, a natural number $`p` and $`n : \mathbb{N}`, this file defines the two
vanishing predicates behind cohomological dimension, stated against Mathlib's continuous cohomology
$`H^i(G, M) = \operatorname{continuousCohomology}(i, \operatorname{ofDiscreteModule}(\mathbb{Z}, G, M))`
of discrete $`G`-modules $`M` with a continuous action:

* {forward}`TauCeti.CohomologicalDimensionLE` $`p`, $`G`, $`n`: $`H^i(G, M) = 0` for every $`i > n`
  and every $`p`-primary torsion $`M`;
* {forward}`TauCeti.StrictCohomologicalDimensionLE` $`p`, $`G`, $`n`: the $`p`-primary component of
  $`H^i(G, M)` vanishes for every $`i > n` and *every* $`M`.

The two differ in both places at once: the ordinary predicate restricts the coefficients and asks
the whole group to vanish, the strict one allows all coefficients and asks only the $`p`-primary
part to vanish. The $`p`-cohomological dimension
$`cd_p(G) = \operatorname{cohomologicalDimensionAt}(p, G)` and the strict one
$`scd_p(G) = \operatorname{strictCohomologicalDimensionAt}(p, G)` are the least $`n` in {lean}`ℕ∞`
satisfying them ({lean}`(⊤ : ℕ∞)` when none does), and the cohomological dimension
$`\operatorname{cd}(G) = \operatorname{cohomologicalDimension}(G)` is the supremum of $`cd_p G` over
the primes $`p`.

The first comparison between them is $`cd_p(G) \le scd_p(G)` for compact $`G` (NSW (3.3.3)). It
rests on
{forward (full := TauCeti.isAddPGroup_continuousCohomology)}`isAddPGroup_continuousCohomology`: over
a compact group, the continuous cohomology of a discrete $`p`-primary torsion representation is
$`p`-primary torsion in every degree. A continuous cochain out of a compact group into a discrete
module has finite image, so a single power of $`p` kills it; that bound propagates through the
iterated function spaces of the homogeneous cochain complex, and hence to its homology.

For $`G` in a universe $`u` the coefficient modules $`M` range over {forward_lean}`Type (max u v)`
for an extra universe $`v`: Mathlib's continuous cohomology needs the coefficients in a universe
containing that of $`G`, since its resolution is built from $`C(G, -)`. Since $`v` does not appear
in the arguments, it is the first universe parameter of every definition here and is written
explicitly, as in {forward}`TauCeti.cohomologicalDimensionAt` with the universe $`v` given
explicitly, applied to $`p` and $`G`.

The definitions do not use that $`p` is prime; they are meant for prime $`p`, where $`p`-primary is
the intended notion.

## Main definitions

* {forward}`TauCeti.CohomologicalDimensionLE`, {forward}`TauCeti.StrictCohomologicalDimensionLE`:
  the vanishing predicates.
* {forward}`TauCeti.cohomologicalDimensionAt`, {forward}`TauCeti.strictCohomologicalDimensionAt`,
  {forward}`TauCeti.cohomologicalDimension`: the invariants $`cd_p`, $`scd_p` and
  $`\operatorname{cd}`, valued in {lean}`ℕ∞`.

## Main results

* {forward}`TauCeti.isAddPGroup_continuousCohomology`: continuous cohomology of a discrete
  $`p`-primary torsion representation of a compact group is $`p`-primary torsion.
* {forward}`TauCeti.cohomologicalDimensionAt_le_iff`,
  {forward}`TauCeti.strictCohomologicalDimensionAt_le_iff`,
  {forward}`TauCeti.cohomologicalDimension_le_iff`: each invariant is at most $`n` exactly when the
  corresponding predicate holds at $`n`.
* {forward}`TauCeti.cohomologicalDimensionAt_eq_zero_iff`: $`cd_p G = 0` exactly when continuous
  cohomology vanishes in every positive degree for every discrete $`p`-primary torsion $`G`-module.
* {forward}`TauCeti.cohomologicalDimensionAt_le_strictCohomologicalDimensionAt`:
  $`cd_p(G) \le scd_p(G)` for compact $`G`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Ch. III §3,
  (3.3.1) and (3.3.3).
* J.-P. Serre, _Galois Cohomology_, Ch. I §3.1.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

variable {p : ℕ}

/-! ### Torsion of continuous cochains and of continuous cohomology -/

section Torsion

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (X : TopRep k G) [DiscreteTopology X.V]

/-- Every term of the coinduced resolution of a discrete {lean}`p`-primary torsion representation of
a compact group is {lean}`p`-primary torsion. -/
theorem isAddPGroup_resolutionX (h : IsAddPGroup p X.V) :
    ∀ n : ℕ, IsAddPGroup p (TopRep.resolutionX X n).V
  | 0 => h
  -- the successor term is `TopRep.coind₁`, whose underlying module is `C(G, -)` by definition
  | n + 1 => (isAddPGroup_resolutionX h n).continuousMap G

/-- Every term of the homogeneous cochain complex of a discrete {lean}`p`-primary torsion
representation of a compact group is {lean}`p`-primary torsion. -/
theorem isAddPGroup_homogeneousCochains (h : IsAddPGroup p X.V) (n : ℕ) :
    IsAddPGroup p ((TopRep.homogeneousCochains X).X n) :=
  -- degree `n` of the complex is the invariants of the shifted resolution, an additive subgroup
  (isAddPGroup_resolutionX X h (n + 1)).of_injective
    (TopRep.resolutionX X (n + 1)).ρ.invariants.subtype.toAddMonoidHom Subtype.val_injective

/-- *The continuous cohomology of a discrete {lean}`p`-primary torsion representation of a compact
group is {lean}`p`-primary torsion*, in every degree. -/
theorem isAddPGroup_continuousCohomology (h : IsAddPGroup p X.V) (n : ℕ) :
    IsAddPGroup p (continuousCohomology n X) := by
  set S := (TopRep.homogeneousCochains X).sc n
  have hker : IsAddPGroup p (TopModuleCat.ker S.g) :=
    (isAddPGroup_homogeneousCochains X h n).of_injective
      (TopModuleCat.kerι S.g).hom.toLinearMap.toAddMonoidHom Subtype.val_injective
  have hcycles : IsAddPGroup p S.cycles :=
    hker.of_surjective
      (S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)).hom.hom.toLinearMap.toAddMonoidHom
      (S.isoCyclesOfIsLimit _).toContinuousLinearEquiv.surjective
  exact hcycles.of_surjective S.homologyπ.hom.toLinearMap.toAddMonoidHom S.homologyπ_surjective

end Torsion

/-! ### The vanishing predicates and the invariants -/

section CohomologicalDimension

variable (p) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- {lean}`CohomologicalDimensionLE p G n` says that $`H^i(G, M)` vanishes for every $`i > n` and
every discrete {lean}`p`-primary torsion {lean}`G`-module $`M` in {lean}`Type (max u v)` with a
continuous action. -/
def CohomologicalDimensionLE (n : ℕ) : Prop :=
  ∀ (M : Type (max u v)) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
    ∀ i : ℕ, n < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G M))

/-- {lean}`StrictCohomologicalDimensionLE p G n` says that the {lean}`p`-primary component of
$`H^i(G, M)` vanishes for every $`i > n` and every discrete {lean}`G`-module $`M` in
{lean}`Type (max u v)` with a continuous action. -/
def StrictCohomologicalDimensionLE (n : ℕ) : Prop :=
  ∀ (M : Type (max u v)) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M], ∀ i : ℕ, n < i →
    AddCommGroup.primaryComponent (continuousCohomology i (ofDiscreteModule ℤ G M)) p = ⊥

/-- The {lean}`p`-cohomological dimension of {lean}`G`, written $`cd_p G`: the least $`n` with
{forward}`TauCeti.CohomologicalDimensionLE` $`p`, $`G`, $`n`, and {lean}`(⊤ : ℕ∞)` when there is
none. -/
noncomputable def cohomologicalDimensionAt : ℕ∞ :=
  leastENatBound (CohomologicalDimensionLE.{v} p G)

/-- The strict {lean}`p`-cohomological dimension of {lean}`G`, written $`scd_p G`: the least $`n`
with {forward}`TauCeti.StrictCohomologicalDimensionLE` $`p`, $`G`, $`n`, and {lean}`(⊤ : ℕ∞)` when
there is none. -/
noncomputable def strictCohomologicalDimensionAt : ℕ∞ :=
  leastENatBound (StrictCohomologicalDimensionLE.{v} p G)

/-- The cohomological dimension of {lean}`G`, written $`\operatorname{cd}(G)`: the supremum over the
primes $`q` of the $`q`-cohomological dimension $`\operatorname{cohomologicalDimensionAt}(q, G)`. -/
noncomputable def cohomologicalDimension : ℕ∞ :=
  ⨆ q : Nat.Primes, cohomologicalDimensionAt.{v} q G

variable {p G}

/-- {lean}`CohomologicalDimensionLE p G n` holds exactly when continuous cohomology vanishes above
degree {lean}`n` for every discrete {lean}`p`-primary torsion {lean}`G`-module with continuous
action. -/
theorem cohomologicalDimensionLE_iff {n : ℕ} :
    CohomologicalDimensionLE.{v} p G n ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
        ∀ i : ℕ, n < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G M)) :=
  Iff.rfl

/-- {lean}`StrictCohomologicalDimensionLE p G n` holds exactly when the {lean}`p`-primary component
of continuous cohomology vanishes above degree {lean}`n` for every discrete {lean}`G`-module with
continuous action. -/
theorem strictCohomologicalDimensionLE_iff {n : ℕ} :
    StrictCohomologicalDimensionLE.{v} p G n ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], ∀ i : ℕ, n < i →
        AddCommGroup.primaryComponent (continuousCohomology i (ofDiscreteModule ℤ G M)) p = ⊥ :=
  Iff.rfl

/-- The ordinary vanishing predicate is upward closed in {lean}`n`. -/
theorem CohomologicalDimensionLE.mono {m n : ℕ} (h : CohomologicalDimensionLE.{v} p G m)
    (hmn : m ≤ n) : CohomologicalDimensionLE.{v} p G n :=
  fun M _ _ _ _ _ hM i hi ↦ h M hM i (hmn.trans_lt hi)

/-- The strict vanishing predicate is upward closed in {lean}`n`. -/
theorem StrictCohomologicalDimensionLE.mono {m n : ℕ} (h : StrictCohomologicalDimensionLE.{v} p G m)
    (hmn : m ≤ n) : StrictCohomologicalDimensionLE.{v} p G n :=
  fun M _ _ _ _ _ i hi ↦ h M i (hmn.trans_lt hi)

variable (p G)

/-- {lean}`cohomologicalDimensionAt p G ≤ n` exactly when $`H^i(G, M)` vanishes above {lean}`n` for
every discrete {lean}`p`-primary torsion $`M`. -/
@[simp] theorem cohomologicalDimensionAt_le_iff (n : ℕ) :
    cohomologicalDimensionAt.{v} p G ≤ n ↔ CohomologicalDimensionLE.{v} p G n :=
  leastENatBound_le_iff_of_monotone (fun _ _ hmn h ↦ h.mono hmn) n

/-- *The first value of {lean}`p`-cohomological dimension.* One has $`cd_p G = 0` exactly when
$`H^i(G, M)` vanishes in every positive degree $`i` for every discrete {lean}`p`-primary torsion
{lean}`G`-module $`M` with continuous action. -/
@[simp] theorem cohomologicalDimensionAt_eq_zero_iff :
    cohomologicalDimensionAt.{v} p G = 0 ↔
      ∀ (M : Type (max u v)) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
        [DistribMulAction G M] [ContinuousSMul G M], IsAddPGroup p M →
        ∀ i : ℕ, 0 < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ G M)) :=
  leastENatBound_eq_zero_iff.trans cohomologicalDimensionLE_iff

/-- {lean}`strictCohomologicalDimensionAt p G ≤ n` exactly when the {lean}`p`-primary component of
$`H^i(G, M)` vanishes above {lean}`n` for every discrete $`M`. -/
@[simp] theorem strictCohomologicalDimensionAt_le_iff (n : ℕ) :
    strictCohomologicalDimensionAt.{v} p G ≤ n ↔ StrictCohomologicalDimensionLE.{v} p G n :=
  leastENatBound_le_iff_of_monotone (fun _ _ hmn h ↦ h.mono hmn) n

/-- The {lean}`p`-cohomological dimension is infinite exactly when the ordinary vanishing predicate
holds at no $`n`. -/
@[simp] theorem cohomologicalDimensionAt_eq_top_iff :
    cohomologicalDimensionAt.{v} p G = ⊤ ↔ ∀ n : ℕ, ¬CohomologicalDimensionLE.{v} p G n :=
  leastENatBound_eq_top_iff

/-- The strict {lean}`p`-cohomological dimension is infinite exactly when the strict vanishing
predicate holds at no $`n`. -/
@[simp] theorem strictCohomologicalDimensionAt_eq_top_iff :
    strictCohomologicalDimensionAt.{v} p G = ⊤ ↔
      ∀ n : ℕ, ¬StrictCohomologicalDimensionLE.{v} p G n :=
  leastENatBound_eq_top_iff

/-- {lean}`cohomologicalDimension G ≤ n` exactly when
$`\operatorname{CohomologicalDimensionLE}(q, G, n)` holds for every prime $`q`. -/
@[simp] theorem cohomologicalDimension_le_iff (n : ℕ) :
    cohomologicalDimension.{v} G ≤ n ↔ ∀ q : ℕ, q.Prime → CohomologicalDimensionLE.{v} q G n := by
  simp only [cohomologicalDimension, iSup_le_iff, cohomologicalDimensionAt_le_iff, Nat.Primes,
    Subtype.forall]

/-- The {lean}`p`-cohomological dimension is at most the cohomological dimension, for prime
{lean}`p`. -/
theorem cohomologicalDimensionAt_le_cohomologicalDimension (hp : p.Prime) :
    cohomologicalDimensionAt.{v} p G ≤ cohomologicalDimension.{v} G :=
  le_iSup (fun q : Nat.Primes ↦ cohomologicalDimensionAt.{v} q G) ⟨p, hp⟩

/-- Over a compact group, the strict vanishing predicate implies the ordinary one at the same
{lean}`n`: for {lean}`p`-primary torsion coefficients the cohomology is itself {lean}`p`-primary
torsion, so the vanishing of its {lean}`p`-primary component is the vanishing of the whole group. -/
theorem StrictCohomologicalDimensionLE.cohomologicalDimensionLE [CompactSpace G] {n : ℕ}
    (h : StrictCohomologicalDimensionLE.{v} p G n) : CohomologicalDimensionLE.{v} p G n := by
  intro M _ _ _ _ _ hM i hi
  have hH := isAddPGroup_continuousCohomology (ofDiscreteModule ℤ G M) hM i
  exact subsingleton_of_forall_eq 0 fun x ↦
    AddSubgroup.mem_bot.1 (h M i hi ▸ AddCommGroup.mem_primaryComponent.2 (hH x))

/-- *$`cd_p \le scd_p`* (NSW (3.3.3)): over a compact group, the {lean}`p`-cohomological dimension
is at most the strict {lean}`p`-cohomological dimension. -/
theorem cohomologicalDimensionAt_le_strictCohomologicalDimensionAt [CompactSpace G] :
    cohomologicalDimensionAt.{v} p G ≤ strictCohomologicalDimensionAt.{v} p G :=
  leastENatBound_antitone fun _ h ↦ h.cohomologicalDimensionLE

end CohomologicalDimension

end TauCeti
