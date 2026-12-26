/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Separation.Connected
public import TauCeti.Algebra.Category.ModuleCat.Topology.Iso
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Acyclicity of $`\operatorname{Coind}_1^G` and dimension shifting

For a profinite group $`G`, the coinduced module $`\operatorname{Coind}_1^G A` of the trivial
subgroup, which is the group of all locally constant maps $`G \to A`
({name}`TauCeti.mem_coind_bot_iff`), has vanishing explicit continuous cohomology in degrees one and
two. This is Shapiro's lemma at $`U = \bot`: the trivial subgroup of a totally disconnected group is
closed, and a trivial group has no cohomology in positive degrees. In every positive degree, and for
any compact $`G`, the canonical continuous cohomology of $`\operatorname{Coind}_1^G A` vanishes by
{name}`TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot`.

Every discrete $`G`-module $`M` embeds into this acyclic module by its orbit maps, the unit of
coinduction {name}`TauCeti.DiscreteCoind.unit` of $`G`, $`\bot` and $`M`,

```
M ↪ Coind_1^G M,   m ↦ (x ↦ x • m),
```

and the long exact sequence of
$`0 \to M \to \operatorname{Coind}_1^G M \to \operatorname{Coind}_1^G M / M \to 0`
($`\operatorname{coindShortExact}(G, \bot, M)`, built for an arbitrary subgroup in
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient`) then shifts
degrees:

```
H²(G, M) ≅ H¹(G, Coind_1^G M ⧸ M),
H¹(G, M) ≅ H⁰(G, Coind_1^G M ⧸ M) ⧸ image of H⁰(G, Coind_1^G M).
```

These are the two instances of $`H^{i+1}(G, M) \cong H^i(G, \operatorname{Coind}_1^G M / M)` in
which both sides live in the explicit low-degree complex; in degree zero the source
$`H^0(G, \operatorname{Coind}_1^G M)` need not vanish, and the statement is the cokernel form. The
shift itself is proved for an arbitrary short exact sequence of discrete modules whose middle term
has vanishing $`H^1` and $`H^2`
({name}`TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1_bijective_of_subsingleton`, in
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact`).

In every positive degree the same short exact sequence, fed to the long exact sequence of Mathlib's
canonical continuous cohomology and to the all-degree acyclicity of $`\operatorname{Coind}_1^G M`,
gives

```
Hⁱ⁺¹(G, M) ≅ Hⁱ(G, Coind_1^G M ⧸ M)   (i ≥ 1)
```

for every compact group $`G` ({forward}`TauCeti.ContCohomology.dimensionShiftIso`), inverse to the
connecting map, which is an isomorphism
({forward}`TauCeti.ContCohomology.isIso_coindShortExact_bot_delta`).

## Main definitions

* {forward}`TauCeti.ContCohomology.explicitDimensionShift1`:
  $`H^1(G, \operatorname{Coind}_1^G M / M) \simeq_{+} H^2(G, M)`, the connecting map $`\delta^1`.
* {forward}`TauCeti.ContCohomology.explicitDimensionShift0`: the cokernel of
  $`H^0(G, \operatorname{Coind}_1^G M) \to H^0(G, \operatorname{Coind}_1^G M / M)` is $`H^1(G, M)`,
  through $`\delta^0`.
* {forward}`TauCeti.ContCohomology.dimensionShiftIso`: *dimension shifting in every positive
  degree*, $`H^{i+1}(G, M) \cong H^i(G, \operatorname{Coind}_1^G M / M)` for $`i \ge 1` and the
  canonical continuous cohomology, inverse to the connecting map.

## Main statements

* {forward}`TauCeti.ContCohomology.subsingleton_H1_discreteCoind_bot` and
  {forward (full := TauCeti.ContCohomology.subsingleton_H2_discreteCoind_bot)}`subsingleton_H2_discreteCoind_bot`:
  *acyclicity of $`\operatorname{Coind}_1^G A`* in degrees one and two, for profinite $`G`.
* {forward}`TauCeti.ContCohomology.isIso_coindShortExact_bot_delta`: the connecting map
  $`H^i(G, \operatorname{Coind}_1^G M / M) \longrightarrow H^{i+1}(G, M)` is an isomorphism for
  $`i \ge 1`, for compact $`G`.

## Implementation notes

Compactness of $`G` makes the actions on $`\operatorname{Coind}_1^G M` and on
$`\operatorname{Coind}_1^G M / M` continuous. Total disconnectedness supplies the $`T_1` property
making the trivial subgroup closed, as required by the available Shapiro isomorphisms; the
acyclicity and the two shifts use both profinite hypotheses.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.3.7) and the
  dimension-shifting argument following it; (1.6.4) for Shapiro's lemma, with the footnote on p. 61
  recording that NSW writes $`\operatorname{Ind}` for the coinduced module used here.
* L. Ribes, P. Zalesskii, _Profinite Groups_, Thm. 6.10.5 and Cor. 6.10.6.
-/

public section

namespace TauCeti.ContCohomology

universe u v

/-! ### Acyclicity of $`\operatorname{Coind}_1^G A` -/

section Acyclic

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  (A : Type v) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction (⊥ : Subgroup G) A] [ContinuousSMul (⊥ : Subgroup G) A]

/-- *$`\operatorname{Coind}_1^G A` has vanishing $`H^1`*, for a profinite group {lean}`G`: Shapiro's
lemma identifies $`H^1(G, \operatorname{Coind}_1^G A)` with $`H^1(1, A)`. -/
instance subsingleton_H1_discreteCoind_bot : Subsingleton (H1 G (DiscreteCoind G ⊥ A)) :=
  (explicitShapiro1 G ⊥ A (Subgroup.coe_bot (G := G) ▸ isClosed_singleton)).injective.subsingleton

/-- *$`\operatorname{Coind}_1^G A` has vanishing $`H^2`*, for a profinite group {lean}`G`: Shapiro's
lemma identifies $`H^2(G, \operatorname{Coind}_1^G A)` with $`H^2(1, A)`. -/
instance subsingleton_H2_discreteCoind_bot : Subsingleton (H2 G (DiscreteCoind G ⊥ A)) :=
  (explicitShapiro2 G ⊥ A (Subgroup.coe_bot (G := G) ▸ isClosed_singleton)).injective.subsingleton

end Acyclic

/-! ### Dimension shifting -/

section DimensionShift

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- *Dimension shifting from degree two to degree one*,
$`H^1(G, \operatorname{Coind}_1^G M / M) \cong H^2(G, M)`, for a profinite group {lean}`G`: the
connecting map $`\delta^1` of {lean}`TauCeti.ContCohomology.coindShortExact G ⊥ M` is bijective
because $`\operatorname{Coind}_1^G M` is acyclic.
-/
noncomputable def explicitDimensionShift1 : H1 G (CoindQuotient G ⊥ M) ≃+ H2 G M :=
  AddEquiv.ofBijective (coindShortExact G ⊥ M).explicitDelta1
    (coindShortExact G ⊥ M).explicitDelta1_bijective_of_subsingleton

/-- The dimension-shifting isomorphism $`H^1(G, \operatorname{Coind}_1^G M / M) \simeq H^2(G, M)` is
the connecting map $`\delta^1`. -/
@[simp]
theorem explicitDimensionShift1_apply (x : H1 G (CoindQuotient G ⊥ M)) :
    explicitDimensionShift1 G M x = (coindShortExact G ⊥ M).explicitDelta1 x := (rfl)

/-- *Dimension shifting from degree one to degree zero*, for a profinite group {lean}`G`:
$`H^1(G, M)` is the cokernel of
$`H^0(G, \operatorname{Coind}_1^G M) \to H^0(G, \operatorname{Coind}_1^G M / M)`, through the
connecting map $`\delta^0`, which is surjective because $`\operatorname{Coind}_1^G M` has vanishing
$`H^1`. -/
noncomputable def explicitDimensionShift0 :
    H0 G (CoindQuotient G ⊥ M) ⧸
        (explicitCoeff0 G (DiscreteCoind G ⊥ M)
          (coindShortExact G ⊥ M).projDistribMulActionHom).range ≃+ H1 G M :=
  (QuotientAddGroup.quotientAddEquivOfEq (coindShortExact G ⊥ M).explicitLongExact_H0C).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (coindShortExact G ⊥ M).explicitDelta0_surjective_of_subsingleton)

/-- The dimension-shifting isomorphism onto $`H^1(G, M)` sends the class of
$`x \in H^0(G, \operatorname{Coind}_1^G M / M)` to $`\delta^0 x`. -/
@[simp]
theorem explicitDimensionShift0_mk (x : H0 G (CoindQuotient G ⊥ M)) :
    explicitDimensionShift0 G M x = (coindShortExact G ⊥ M).explicitDelta0 x := by
  rw [explicitDimensionShift0, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk,
    QuotientAddGroup.quotientKerEquivOfSurjective,
    QuotientAddGroup.quotientKerEquivOfRightInverse_apply,
    QuotientAddGroup.kerLift_mk]

end DimensionShift

/-! ### Dimension shifting in every degree -/

section DimensionShiftAll

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

open CategoryTheory Limits

/-- *The connecting map of the dimension-shifting sequence is an isomorphism in every positive
degree*: $`\delta : H^i(G, \operatorname{Coind}_1^G M / M) \longrightarrow H^{i+1}(G, M)` for
$`i \ge 1` and a compact group {lean}`G`, because $`\operatorname{Coind}_1^G M` is acyclic in
degrees {lean}`i` and $`i + 1`. -/
theorem isIso_coindShortExact_bot_delta (i : ℕ) (hi : 0 < i) :
    IsIso ((coindShortExact G ⊥ M).delta i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  exact (coindShortExact G ⊥ M).isIso_delta (n + 1)

/-- *Dimension shifting in every positive degree*,
$`H^{i+1}(G, M) \cong H^i(G, \operatorname{Coind}_1^G M / M)` for $`i \ge 1` and a compact group
{lean}`G`, as an isomorphism of Mathlib's canonical continuous cohomology. Its inverse is the
connecting map of {lean}`TauCeti.ContCohomology.coindShortExact G ⊥ M`
({forward}`dimensionShiftIso_inv`), an isomorphism by {name}`isIso_coindShortExact_bot_delta`. The
analogous statement on the explicit low-degree model, for a profinite {lean}`G` and in the direction
of the connecting map, is
{name}`TauCeti.ContCohomology.explicitDimensionShift1`, an additive equivalence
$`H^1(G, \operatorname{Coind}_1^G M / M) \cong H^2(G, M)`. -/
noncomputable def dimensionShiftIso (i : ℕ) (hi : 0 < i) :
    continuousCohomology (i + 1) (ofDiscreteModule ℤ G M) ≅
      continuousCohomology i (ofDiscreteModule ℤ G (CoindQuotient G ⊥ M)) :=
  (@asIso _ _ _ _ ((coindShortExact G ⊥ M).delta i)
    (isIso_coindShortExact_bot_delta G M i hi)).symm

/-- The inverse of the dimension-shifting isomorphism is the connecting map. -/
@[simp]
theorem dimensionShiftIso_inv (i : ℕ) (hi : 0 < i) :
    (dimensionShiftIso G M i hi).inv = (coindShortExact G ⊥ M).delta i := by
  rw [dimensionShiftIso, Iso.symm_inv, asIso_hom]

end DimensionShiftAll

end TauCeti.ContCohomology
