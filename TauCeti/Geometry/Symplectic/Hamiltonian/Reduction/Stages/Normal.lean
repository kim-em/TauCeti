/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction in stages at zero by a normal subgroup

Let a Lie group $`G` act on a symplectic manifold $`(M, \sigma)` with a coadjoint-equivariant moment
map $`\mu : M \to \mathfrak{g}^*`. Reduction in stages by a normal subgroup $`N \trianglelefteq G`
first reduces by $`N` and then by the residual group $`G / N`. This file proves it for a pair of
homomorphisms of Lie groups

$`K \to\iota G \to p R`,

where $`K` acts on $`M` through $`\iota` and $`R` is the residual group: $`p` is surjective, its
differential $`dp : \mathfrak{g} \to \mathfrak{r}` at the identity is surjective, and
$`\ker dp \le \operatorname{range} d\iota`. No exactness of the groups themselves is needed. For a
closed normal subgroup $`N`, the intended instance is $`K = N` with its inclusion and $`R = G / N`
with the projection; the Lie-algebra conditions are then the exactness of
$`\mathfrak{n} \to \mathfrak{g} \to \operatorname{Lie}(G / N)` of the differentials $`d\iota` and
$`dp` at the identity
({name (scope := "TauCeti.Geometry.Lie.Subgroup.NormalQuotient")}`Subgroup.ker_groupLieAlgebraMap_mk'`
and
{name (scope := "TauCeti.Geometry.Lie.Subgroup.NormalQuotient")}`Subgroup.surjective_groupLieAlgebraMap_mk'`).
The two reductions at zero are:

* *directly*, by $`G` acting on the level $`Z = \mu^{-1}(0)`, with orbit projection
  $`\pi : Z \to Q`;
* *in stages*, first by $`K` acting on the level $`Z_1 = \mu_K^{-1}(0)` of the restricted moment map
  $`\mu_K = \mu \circ d\iota` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_monoidHom`),
  with projection $`\pi_1 : Z_1 \to Q_1` and reduced form $`\eta_1`, on which $`R` acts with a
  moment map $`\mu_1 : Q_1 \to \mathfrak{r}^*` satisfying $`\mu_1(\pi_1(z)) \circ dp = \mu(z)`; then
  by $`R` acting on the level $`Z_2 = \mu_1^{-1}(0)` of $`Q_1`, with projection
  $`\pi_2 : Z_2 \to Q_2` and reduced form $`\eta_2`.

*Reduction in stages* says that the two results agree: there is a diffeomorphism $`\Phi : Q \to Q_2`
with $`\Phi [z] = [[z]]` pulling $`\eta_2` back to the direct reduced form $`\eta`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range)}`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`).

As in the reduction in stages for a product group
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_smul_eq_smul_smul)}`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_smul_eq_smul_smul`),
the theorem is stated for arbitrary presentations of the three reduced spaces: $`\pi`, $`\pi_1` and
$`\pi_2` are surjective submersions out of the regular levels, with the submanifold structures of
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace`, whose fibres are
the orbits of $`G`, of $`K` and of $`R`, and the forms are related by $`\pi^* \eta = i^* \sigma`,
$`\pi_1^* \eta_1 = i_1^* \sigma` and $`\pi_2^* \eta_2 = i_2^* \eta_1` for the inclusions $`i`,
$`i_1`, $`i_2` of the levels. The first-stage moment map $`\mu_1` and the action of $`R` on $`Q_1`
are data of the statement, required to be compatible with $`\pi_1`. When $`p \circ \iota = 1`, there
is a unique $`\mu_1` with $`\mu_1(\pi_1(z)) \circ dp = \mu(z)`, and it is a coadjoint-equivariant
moment map of the action of $`R`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Residual")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_comp_groupLieAlgebraMap_eq_and_isEquivariantMomentMap`
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Residual`). Regularity
is assumed only at the two stages: regularity of $`0` for $`\mu` follows
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range)}`IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range`).

The proof compares the two presentations through the map $`Z \to Z_2`, $`z \mapsto \pi_1 z`. It is
well defined: $`\mu z = 0` gives $`\mu_K(z) = \mu(z) \circ d\iota = 0`, and
$`\mu_1(\pi_1(z)) \circ dp = \mu(z) = 0` gives $`\mu_1(\pi_1(z)) = 0` because $`dp` is surjective.
Its composite $`\Psi : Z \to Q_2` with $`\pi_2` is surjective, since $`\mu_1(\pi_1(z)) = 0` gives
$`\mu z = 0`, and has the fibres of $`\pi`: $`[[z]] = [[z']]` exactly when $`p g \cdot [z'] = [z]`
for some $`g : G`, as $`p` is surjective, that is when $`\iota k \cdot g \cdot z' = z`. It pulls
$`\eta_2` back to $`i^* \sigma` and is a submersion: a tangent vector of $`Z_2` lifts along
$`d\pi_1` to a tangent vector $`v` of $`Z_1` with $`d\mu(v) = d\mu_1(d\pi_1(v)) \circ dp = 0`, so
$`v` is tangent to $`Z`. The diffeomorphism and the comparison of the forms then follow as for a
product group ({name}`TauCeti.SmoothForm.exists_diffeomorph_comp_eq_and_mpullback_eq_of_comp_eq`).

Regularity of $`0` for $`\mu` is where $`\ker dp \le \operatorname{range} d\iota` enters. Given
$`\lambda \in \mathfrak{g}^*`, pick $`w` with $`d\mu_K(w) = \lambda \circ d\iota`. Then
$`\lambda - d\mu(w)` vanishes on $`\operatorname{range} d\iota`, hence on $`\ker dp`, so it is
$`\lambda' \circ dp` for some $`\lambda' \in \mathfrak{r}^*`
({name}`LinearMap.range_dualMap_eq_dualAnnihilator_ker`), and a tangent vector $`v` of $`Z_1` with
$`d\mu_1(d\pi_1(v)) = \lambda'` gives $`d\mu(w + v) = \lambda`.

Conversely, when $`p \circ \iota = 1`, regularity of $`0` for $`\mu` and for $`\mu_K` gives
regularity of $`0` for $`\mu_1`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one)}`IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one`).
Given $`\lambda' \in \mathfrak{r}^*` and $`z \in Z` with $`\mu_1(\pi_1(z)) = 0`, pick $`w` with
$`d\mu(w) = \lambda' \circ dp`. Since $`dp \circ d\iota = 0`, $`d\mu_K(w) = 0`, so $`w` is tangent
to $`Z_1`, and its image $`d\pi_1(w)` has $`d\mu_1(d\pi_1(w)) = \lambda'`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range)}`IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range`:
  regularity at both stages gives regularity of $`0` for $`\mu`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one)}`IsEquivariantMomentMap.forall_differential_surjective_of_mdifferentiable_of_comp_eq_one`:
  regularity of $`0` for $`\mu` and for $`\mu_K` gives regularity of $`0` for $`\mu_1`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range)}`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`:
  *reduction in stages* by a normal subgroup.

## References

* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages for a
  normal subgroup, and the induced moment map $`\mu_1` of the residual group).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction in stages).
-/

public section

noncomputable section

open Module Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup IK ∞ K]
  {ER HR : Type*} [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER]
  [TopologicalSpace HR] {IR : ModelWithCorners ℝ ER HR}
  {R : Type*} [TopologicalSpace R] [ChartedSpace HR R] [Group R] [LieGroup IR ∞ R]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [MulAction K M] [ContMDiffSMul IK I' ∞ K M]
  {EQ₁ HQ₁ : Type*} [NormedAddCommGroup EQ₁] [NormedSpace ℝ EQ₁] [FiniteDimensional ℝ EQ₁]
  [TopologicalSpace HQ₁] {IQ₁ : ModelWithCorners ℝ EQ₁ HQ₁} [IQ₁.Boundaryless]
  {Q₁ : Type*} [TopologicalSpace Q₁] [ChartedSpace HQ₁ Q₁] [IsManifold IQ₁ ∞ Q₁]
  [MulAction R Q₁] [ContMDiffSMul IR IQ₁ ∞ R Q₁]
  {EQ₂ HQ₂ : Type*} [NormedAddCommGroup EQ₂] [NormedSpace ℝ EQ₂] [FiniteDimensional ℝ EQ₂]
  [TopologicalSpace HQ₂] {IQ₂ : ModelWithCorners ℝ EQ₂ HQ₂}
  {Q₂ : Type*} [TopologicalSpace Q₂] [ChartedSpace HQ₂ Q₂] [IsManifold IQ₂ ∞ Q₂]
  {EQ HQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ι : K →* G} {p : G →* R} {n₁ n₂ n : ℕ}

section Level

variable (hμ : σ.IsEquivariantMomentMap μ) (hι : MDifferentiableAt IK I ι 1)
  (hsmul : ∀ (k : K) (x : M), k • x = ι k • x)

omit [I'.Boundaryless] in
/-- The level $`\mu^{-1}(0)` lies in the level $`\mu_K^{-1}(0)` of the restricted moment map
$`\mu_K = \mu \circ d\iota`. -/
private theorem mem_levelSubMulAction_comp_monoidHom {x : M}
    (hx : x ∈ hμ.levelSubMulAction 0) :
    x ∈ (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 := by
  rw [mem_levelSubMulAction] at hx ⊢
  rw [hx, LinearMap.zero_comp]

/-- The inclusion of the level $`\mu^{-1}(0)` into the level $`\mu_K^{-1}(0)`. -/
private abbrev levelToLevelComp (z : hμ.levelSubMulAction 0) :
    (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 :=
  ⟨z, mem_levelSubMulAction_comp_monoidHom hμ hι hsmul z.property⟩

variable {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
  (h₁ : η₁.IsEquivariantMomentMap μ₁)
  {π₁ : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁}

omit [FiniteDimensional ℝ ER] [LieGroup IR ∞ R] [I'.Boundaryless] [TopologicalSpace Q₁]
  [MulAction R Q₁] in
/-- On the first-stage level, {lean}`μ₁ (π₁ z) = 0` exactly when {lean}`μ z = 0`, since
$`\mu_1(\pi_1(z)) \circ dp = \mu(z)` and $`dp` is surjective. -/
private theorem apply_eq_zero_iff (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z) (z) :
    μ₁ (π₁ z) = 0 ↔ μ z = 0 := by
  rw [← hμ₁ z, ← LinearMap.zero_comp (p.groupLieAlgebraMap I IR).toLinearMap]
  exact (LinearMap.cancel_right hdp).symm

/-- The map from the level $`\mu^{-1}(0)` to the level of {lean}`μ₁` at $`0` in the first-stage
reduced space, $`z \mapsto \pi_1 z`. -/
private abbrev levelToLevelSnd (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z)
    (z : hμ.levelSubMulAction 0) : h₁.levelSubMulAction 0 :=
  ⟨π₁ (levelToLevelComp hμ hι hsmul z), h₁.mem_levelSubMulAction.2
    ((apply_eq_zero_iff hμ hι hsmul hdp hμ₁ _).2 (hμ.mem_levelSubMulAction.1 z.property))⟩

omit [I'.Boundaryless] [IQ₁.Boundaryless] [TopologicalSpace Q₂] in
/-- Every point of the second-stage reduced space is the image of a point of the level
$`\mu^{-1}(0)`. -/
private theorem surjective_comp_levelToLevelSnd {π₂ : h₁.levelSubMulAction 0 → Q₂}
    (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z)
    (hπ₁surj : Surjective π₁) (hπ₂surj : Surjective π₂) :
    Surjective (π₂ ∘ levelToLevelSnd hμ hι hsmul h₁ hdp hμ₁) := by
  intro q
  obtain ⟨y, rfl⟩ := hπ₂surj q
  obtain ⟨z₁, hz₁⟩ := hπ₁surj y
  have h0 : μ z₁ = 0 := (apply_eq_zero_iff hμ hι hsmul hdp hμ₁ z₁).1
    (hz₁ ▸ h₁.mem_levelSubMulAction.1 y.property)
  exact ⟨⟨z₁, hμ.mem_levelSubMulAction.2 h0⟩, congrArg π₂ (Subtype.ext hz₁)⟩

omit [I'.Boundaryless] [IQ₁.Boundaryless] [TopologicalSpace Q₂] in
/-- Two points of the level $`\mu^{-1}(0)` have the same image in the second-stage reduced space
exactly when they lie in the same orbit of {lean}`G`: $`[[z]] = [[z']]` exactly when
$`p g \cdot [z'] = [z]` for some $`g : G`, that is when $`\iota k \cdot g \cdot z' = z` for some
$`k : K`. -/
private theorem comp_levelToLevelSnd_eq_iff {π₂ : h₁.levelSubMulAction 0 → Q₂}
    (hp : Surjective p) (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z)
    (hπ₁fib : ∀ z z', π₁ z = π₁ z' ↔ ∃ k : K, k • (z' : M) = z)
    (hπ₁G : ∀ (g : G) (z z' : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0),
      (z' : M) = g • (z : M) → π₁ z' = p g • π₁ z)
    (hπ₂fib : ∀ y y', π₂ y = π₂ y' ↔ ∃ r : R, r • (y' : Q₁) = y) (z z') :
    (π₂ ∘ levelToLevelSnd hμ hι hsmul h₁ hdp hμ₁) z =
        (π₂ ∘ levelToLevelSnd hμ hι hsmul h₁ hdp hμ₁) z' ↔
      ∃ g : G, g • (z' : M) = z := by
  -- The level `μ⁻¹(0)` is `G`-invariant, by equivariance of `μ`.
  have hw (g : G) : g • (z' : M) ∈ hμ.levelSubMulAction 0 := hμ.mem_levelSubMulAction.2 <| by
    rw [hμ.apply_smul, hμ.mem_levelSubMulAction.1 z'.property, map_zero]
  rw [comp_apply, comp_apply, hπ₂fib]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨p g, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := hp r
    obtain ⟨k, hk⟩ := (hπ₁fib (levelToLevelComp hμ hι hsmul z)
      (levelToLevelComp hμ hι hsmul ⟨_, hw g⟩)).1 <| by
        rw [hπ₁G g (levelToLevelComp hμ hι hsmul z') (levelToLevelComp hμ hι hsmul ⟨_, hw g⟩) rfl]
        exact hr.symm
    exact ⟨ι k * g, by rw [mul_smul, ← hsmul]; exact hk⟩
  · rw [← hπ₁G g (levelToLevelComp hμ hι hsmul z') (levelToLevelComp hμ hι hsmul z) hg.symm]

end Level

omit [I'.Boundaryless] [IQ₁.Boundaryless] in
/-- Differentiating $`\mu_1(\pi_1(z)) \circ dp = \mu(z)` along the first-stage level: for a tangent
vector {lean}`v` of the level, $`d\mu_1(d\pi_1(v))(dp(\xi)) = d\mu(di_1(v))(\xi)`, where {lean}`i₁`
is the inclusion of the level. -/
private theorem differential_mfderiv_apply_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Fin n₁ → ℝ) N] {i₁ : N → M} {η₁ : SmoothTwoForm IQ₁ Q₁}
    {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)} (hμ : σ.IsEquivariantMomentMap μ)
    (h₁ : η₁.IsEquivariantMomentMap μ₁) {π₁ : N → Q₁}
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ (i₁ z)) (z : N)
    (hi : MDifferentiableAt 𝓘(ℝ, Fin n₁ → ℝ) I' i₁ z)
    (hπ : MDifferentiableAt 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ π₁ z)
    (v : TangentSpace 𝓘(ℝ, Fin n₁ → ℝ) z) (ξ : GroupLieAlgebra I G) :
    h₁.differential (π₁ z) (mfderiv 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ π₁ z v)
        (p.groupLieAlgebraMap I IR ξ) =
      hμ.differential (i₁ z) (mfderiv 𝓘(ℝ, Fin n₁ → ℝ) I' i₁ z v) ξ := by
  have hcomp : (fun q ↦ μ₁ q (p.groupLieAlgebraMap I IR ξ)) ∘ π₁ = (fun x ↦ μ x ξ) ∘ i₁ :=
    funext fun y ↦ LinearMap.congr_fun (hμ₁ y) ξ
  rw [IsMomentMap.differential_apply, IsMomentMap.differential_apply,
    ← mvfderiv_comp_apply z (h₁.mdifferentiableAt _ (π₁ z)) hπ, hcomp,
    mvfderiv_comp_apply z (hμ.mdifferentiableAt ξ (i₁ z)) hi]

omit [IQ₁.Boundaryless] in
/-- *Regularity in stages gives regularity at zero.* Let {lean}`K` act on {lean}`M` through
{lean}`ι : K →* G`, let $`0` be a regular value of the restricted moment map
$`\mu_K = \mu \circ d\iota`, let $`\pi_1 : \mu_K^{-1}(0) \to Q_1` be a submersion out of the level
with its submanifold structure, and let {lean}`μ₁` be a moment map of an action of {lean}`R` on
{lean}`Q₁` with $`\mu_1(\pi_1(z)) \circ dp = \mu(z)` having $`0` as a regular value. If
$`\ker dp \le \operatorname{range} d\iota`, then $`0` is a regular value of {lean}`μ`. -/
theorem forall_differential_surjective_of_isSubmersion_of_ker_le_range
    (hμ : σ.IsEquivariantMomentMap μ) (hι : MDifferentiableAt IK I ι 1)
    (hsmul : ∀ (k : K) (x : M), k • x = ι k • x) (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hker : LinearMap.ker (p.groupLieAlgebraMap I IR).toLinearMap ≤
      LinearMap.range (ι.groupLieAlgebraMap IK I).toLinearMap)
    (hreg₁ : ∀ x, (μ x).comp (ι.groupLieAlgebraMap IK I).toLinearMap = 0 →
      Surjective ((hμ.comp_monoidHom ι hι hsmul).differential x))
    (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra IK K) = n₁)
    {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
    (h₁ : η₁.IsEquivariantMomentMap μ₁) (hreg₂ : ∀ y, μ₁ y = 0 → Surjective (h₁.differential y))
    {π₁ : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁}
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z) :
    letI := (hμ.comp_monoidHom ι hι hsmul).levelSubMulActionChartedSpace 0 hreg₁ hn₁
    Manifold.IsSubmersion 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ ∞ π₁ →
      ∀ x, μ x = 0 → Surjective (hμ.differential x) := by
  have hK := hμ.comp_monoidHom ι hι hsmul
  let := hK.levelSubMulActionChartedSpace 0 hreg₁ hn₁
  intro hπ₁ x hx φ
  have hemb₁ := hK.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁
  let x₁ : hK.levelSubMulAction 0 :=
    ⟨x, hK.mem_levelSubMulAction.2 (by rw [hx, LinearMap.zero_comp])⟩
  -- Pick `w` with `dμ_K w = φ ∘ dι`; then `φ - dμ w` vanishes on `range dι ≥ ker dp`.
  obtain ⟨w, hw⟩ := hreg₁ x (by rw [hx, LinearMap.zero_comp])
    (φ.comp (ι.groupLieAlgebraMap IK I).toLinearMap)
  have hψ : φ - hμ.differential x w ∈
      (LinearMap.ker (p.groupLieAlgebraMap I IR).toLinearMap).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro ξ hξ
    obtain ⟨κ, rfl⟩ := hker hξ
    have hwκ := LinearMap.congr_fun hw κ
    rw [IsMomentMap.differential_apply] at hwκ
    rw [LinearMap.sub_apply, IsMomentMap.differential_apply, sub_eq_zero]
    exact hwκ.symm
  -- So `φ - dμ w = φ' ∘ dp`, and `φ'` is `dμ₁ (dπ₁ u)` for a tangent vector `u` of the level.
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hψ
  obtain ⟨φ', hφ'⟩ := hψ
  obtain ⟨w', hw'⟩ := hreg₂ (π₁ x₁) ((apply_eq_zero_iff hμ hι hsmul hdp hμ₁ x₁).2 hx) φ'
  obtain ⟨u, rfl⟩ := hπ₁.surjective_mfderiv (by simp) x₁ w'
  refine ⟨w + mfderiv _ I' Subtype.val x₁ u, LinearMap.ext fun ξ ↦ ?_⟩
  have hu := differential_mfderiv_apply_eq hμ h₁ hμ₁ x₁
    (hemb₁.contMDiff.mdifferentiableAt (by simp))
    ((hπ₁.contMDiff x₁).mdifferentiableAt (by simp)) u ξ
  rw [hw'] at hu
  have hφξ := LinearMap.congr_fun hφ' ξ
  rw [LinearMap.dualMap_apply, LinearMap.sub_apply] at hφξ
  rw [map_add, LinearMap.add_apply, ← hu]
  simp only [ContinuousLinearMap.coe_coe] at hφξ
  rw [hφξ, add_sub_cancel]

omit [IQ₁.Boundaryless] in
/-- *Regularity at zero gives regularity of the residual moment map.* Let {lean}`K` act on {lean}`M`
through {lean}`ι : K →* G` with $`p \circ \iota = 1`, let $`0` be a regular value of the restricted
moment map $`\mu_K = \mu \circ d\iota`, let $`\pi_1 : \mu_K^{-1}(0) \to Q_1` be a surjective map out
of the level with its submanifold structure, and let {lean}`μ₁` be a moment map of an action of
{lean}`R` on {lean}`Q₁` with $`\mu_1(\pi_1(z)) \circ dp = \mu(z)`. If {lean}`π₁` is differentiable,
$`dp` is surjective and $`0` is a regular value of {lean}`μ`, then $`0` is a regular value of
{lean}`μ₁`. -/
theorem forall_differential_surjective_of_mdifferentiable_of_comp_eq_one
    (hμ : σ.IsEquivariantMomentMap μ) (hι : MDifferentiableAt IK I ι 1)
    (hsmul : ∀ (k : K) (x : M), k • x = ι k • x) (hpι : p.comp ι = 1)
    (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hreg₁ : ∀ x, (μ x).comp (ι.groupLieAlgebraMap IK I).toLinearMap = 0 →
      Surjective ((hμ.comp_monoidHom ι hι hsmul).differential x))
    (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra IK K) = n₁)
    (hreg : ∀ x, μ x = 0 → Surjective (hμ.differential x))
    {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
    (h₁ : η₁.IsEquivariantMomentMap μ₁)
    {π₁ : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁} (hπ₁surj : Surjective π₁)
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z) :
    letI := (hμ.comp_monoidHom ι hι hsmul).levelSubMulActionChartedSpace 0 hreg₁ hn₁
    MDifferentiable 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ π₁ →
      ∀ y, μ₁ y = 0 → Surjective (h₁.differential y) := by
  have hK := hμ.comp_monoidHom ι hι hsmul
  let := hK.levelSubMulActionChartedSpace 0 hreg₁ hn₁
  intro hπ₁ y hy φ
  obtain ⟨z, rfl⟩ := hπ₁surj y
  -- Pick `w` with `dμ w = φ ∘ dp`. Then `dμ_K w = φ ∘ dp ∘ dι = 0`, as `p ∘ ι = 1`.
  obtain ⟨w, hw⟩ := hreg z ((apply_eq_zero_iff hμ hι hsmul hdp hμ₁ z).1 hy)
    (φ.comp (p.groupLieAlgebraMap I IR).toLinearMap)
  have hwK : w ∈ LinearMap.ker (hK.differential z) := by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun κ ↦ ?_)
    have h0 : p.groupLieAlgebraMap I IR (ι.groupLieAlgebraMap IK I κ) = 0 := by
      rw [← ContinuousLinearMap.comp_apply,
        p.groupLieAlgebraMap_comp_groupLieAlgebraMap_eq_zero ι hpι, zero_apply]
    have hwκ := LinearMap.congr_fun hw (ι.groupLieAlgebraMap IK I κ)
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, h0, map_zero,
      IsMomentMap.differential_apply] at hwκ
    rw [LinearMap.zero_apply, IsMomentMap.differential_apply]
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] using hwκ
  -- So `w` is tangent to the level, `w = di₁ u`, and `dμ₁ (dπ₁ u) ∘ dp = dμ w = φ ∘ dp`.
  rw [← hK.range_mfderiv_coe_levelSubMulAction hreg₁ hn₁] at hwK
  obtain ⟨u, rfl⟩ := hwK
  refine ⟨mfderiv 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ π₁ z u,
    (LinearMap.cancel_right hdp).1 (LinearMap.ext fun ξ ↦ ?_)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    differential_mfderiv_apply_eq hμ h₁ hμ₁ z
      ((hK.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff.mdifferentiableAt
        (by simp)) (hπ₁ z) u ξ]
  exact LinearMap.congr_fun hw ξ

/-- *Reduction in stages by a normal subgroup.* Let {lean}`G` act on $`(M, \sigma)` with a
coadjoint-equivariant moment map {lean}`μ`, let {lean}`K` act on {lean}`M` through a homomorphism
{lean}`ι : K →* G`, $`k \cdot x = \iota k \cdot x`, with the restricted moment map
$`\mu_K = \mu \circ d\iota`, and let {lean}`p : G →* R` be a surjective homomorphism whose
differential $`dp` at the identity is surjective with $`\ker dp \le \operatorname{range} d\iota`;
for a closed normal subgroup $`N \trianglelefteq G`, these are $`K = N` and $`R = G / N`.

* Let $`0` be a regular value of $`\mu_K`, with the level $`Z_1 = \mu_K^{-1}(0)` carrying its
  submanifold structure, and let $`\pi_1 : Z_1 \to Q_1` be a surjective submersion onto a manifold
  with an action of {lean}`R`, whose fibres are the {lean}`K`-orbits, with
  $`\pi_1 (g \cdot z) = p g \cdot \pi_1 z`, carrying a form {lean}`η₁` with
  $`\pi_1^* \eta_1 = i_1^* \sigma` and a coadjoint-equivariant moment map {lean}`μ₁` of {lean}`R`
  with $`\mu_1(\pi_1(z)) \circ dp = \mu(z)`. This is the first stage of the reduction, by {lean}`K`
  at $`0`.
* Let $`0` be a regular value of {lean}`μ₁`, and $`\pi_2 : Z_2 \to Q_2` a surjective submersion out
  of the level $`Z_2 = \mu_1^{-1}(0)` whose fibres are the {lean}`R`-orbits, carrying a form
  {lean}`η₂` with $`\pi_2^* \eta_2 = i_2^* \eta_1`. This is the second stage, by {lean}`R` at $`0`.
* Then $`0` is a regular value of {lean}`μ`
  ({name}`IsEquivariantMomentMap.forall_differential_surjective_of_isSubmersion_of_ker_le_range`),
  so the level $`Z = \mu^{-1}(0)` carries its submanifold structure. Let $`\pi : Z \to Q` be a
  surjective submersion whose fibres are the {lean}`G`-orbits, carrying a form {lean}`η` with
  $`\pi^* \eta = i^* \sigma`. This is the direct reduction by {lean}`G` at $`0`.

Then there is a diffeomorphism $`\Phi : Q \to Q_2` with $`\Phi [z] = [[z]]` and
$`\Phi^* \eta_2 = \eta`. -/
theorem exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range
    (hμ : σ.IsEquivariantMomentMap μ) (hι : MDifferentiableAt IK I ι 1)
    (hsmul : ∀ (k : K) (x : M), k • x = ι k • x) (hp : Surjective p)
    (hdp : Surjective (p.groupLieAlgebraMap I IR))
    (hker : LinearMap.ker (p.groupLieAlgebraMap I IR).toLinearMap ≤
      LinearMap.range (ι.groupLieAlgebraMap IK I).toLinearMap)
    (hreg₁ : ∀ x, (μ x).comp (ι.groupLieAlgebraMap IK I).toLinearMap = 0 →
      Surjective ((hμ.comp_monoidHom ι hι hsmul).differential x))
    (hn₁ : finrank ℝ E' - finrank ℝ (GroupLieAlgebra IK K) = n₁)
    (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
    {η₁ : SmoothTwoForm IQ₁ Q₁} {μ₁ : Q₁ → Module.Dual ℝ (GroupLieAlgebra IR R)}
    (h₁ : η₁.IsEquivariantMomentMap μ₁) (hreg₂ : ∀ y, μ₁ y = 0 → Surjective (h₁.differential y))
    (hn₂ : finrank ℝ EQ₁ - finrank ℝ (GroupLieAlgebra IR R) = n₂)
    {π₁ : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0 → Q₁}
    {π₂ : h₁.levelSubMulAction 0 → Q₂} {π : hμ.levelSubMulAction 0 → Q}
    {η₂ : SmoothTwoForm IQ₂ Q₂} {η : SmoothTwoForm IQ Q}
    (hπ₁surj : Surjective π₁) (hπ₁fib : ∀ z z', π₁ z = π₁ z' ↔ ∃ k : K, k • (z' : M) = z)
    (hπ₁G : ∀ (g : G) (z z' : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0),
      (z' : M) = g • (z : M) → π₁ z' = p g • π₁ z)
    (hμ₁ : ∀ z, (μ₁ (π₁ z)).comp (p.groupLieAlgebraMap I IR).toLinearMap = μ z)
    (hπ₂surj : Surjective π₂) (hπ₂fib : ∀ y y', π₂ y = π₂ y' ↔ ∃ r : R, r • (y' : Q₁) = y)
    (hπsurj : Surjective π) (hπfib : ∀ z z', π z = π z' ↔ ∃ g : G, g • (z' : M) = z) :
    letI := (hμ.comp_monoidHom ι hι hsmul).levelSubMulActionChartedSpace 0 hreg₁ hn₁
    letI := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
    haveI := (hμ.comp_monoidHom ι hι hsmul).isManifold_levelSubMulAction hreg₁ hn₁
    haveI := h₁.isManifold_levelSubMulAction hreg₂ hn₂
    ∀ (hπ₁ : Manifold.IsSubmersion 𝓘(ℝ, Fin n₁ → ℝ) IQ₁ ∞ π₁),
      letI := hμ.levelSubMulActionChartedSpace 0
        (hμ.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp hker
          hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁) hn
      haveI := hμ.isManifold_levelSubMulAction
        (hμ.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp hker
          hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁) hn
      ∀ (hπ₂ : Manifold.IsSubmersion 𝓘(ℝ, Fin n₂ → ℝ) IQ₂ ∞ π₂)
        (hπ : Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) IQ ∞ π),
        SmoothForm.mpullback π₁ hπ₁.contMDiff η₁ = SmoothForm.mpullback Subtype.val
          ((hμ.comp_monoidHom ι hι hsmul).isSmoothEmbedding_coe_levelSubMulAction hreg₁
            hn₁).contMDiff σ →
        SmoothForm.mpullback π₂ hπ₂.contMDiff η₂ = SmoothForm.mpullback Subtype.val
          (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂).contMDiff η₁ →
        SmoothForm.mpullback π hπ.contMDiff η = SmoothForm.mpullback Subtype.val
          (hμ.isSmoothEmbedding_coe_levelSubMulAction
            (hμ.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp hker
              hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁) hn).contMDiff σ →
        ∃ Φ : Q ≃ₘ⟮IQ, IQ₂⟯ Q₂,
          (∀ (z : hμ.levelSubMulAction 0)
            (z₁ : (hμ.comp_monoidHom ι hι hsmul).levelSubMulAction 0)
            (y : h₁.levelSubMulAction 0),
            (z₁ : M) = z → (y : Q₁) = π₁ z₁ → Φ (π z) = π₂ y) ∧
          SmoothForm.mpullback Φ Φ.contMDiff η₂ = η := by
  have hK := hμ.comp_monoidHom ι hι hsmul
  let := hK.levelSubMulActionChartedSpace 0 hreg₁ hn₁
  let := h₁.levelSubMulActionChartedSpace 0 hreg₂ hn₂
  have := hK.isManifold_levelSubMulAction hreg₁ hn₁
  have := h₁.isManifold_levelSubMulAction hreg₂ hn₂
  intro hπ₁
  have hreg := hμ.forall_differential_surjective_of_isSubmersion_of_ker_le_range hι hsmul hdp hker
    hreg₁ hn₁ h₁ hreg₂ hμ₁ hπ₁
  let := hμ.levelSubMulActionChartedSpace 0 hreg hn
  have := hμ.isManifold_levelSubMulAction hreg hn
  intro hπ₂ hπ hη₁ hη₂ hη
  refine (SmoothForm.exists_diffeomorph_comp_eq_and_mpullback_eq_of_comp_eq
    (j := levelToLevelComp hμ hι hsmul) (k := levelToLevelSnd hμ hι hsmul h₁ hdp hμ₁)
    hπ hπsurj hπ₁ hπ₂ (hμ.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
    (hK.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁)
    (h₁.isSmoothEmbedding_coe_levelSubMulAction hreg₂ hn₂) rfl rfl
    (surjective_comp_levelToLevelSnd hμ hι hsmul h₁ hdp hμ₁ hπ₁surj hπ₂surj)
    (fun z z' ↦ (comp_levelToLevelSnd_eq_iff hμ hι hsmul h₁ hp hdp hμ₁ hπ₁fib hπ₁G hπ₂fib z
      z').trans (hπfib z z').symm) hη₁ hη₂ hη fun z v w hvw ↦ ?_).imp
    fun Φ hΦ ↦ ⟨fun z z₁ y hz₁ hy ↦ ?_, hΦ.2⟩
  · -- A tangent vector `w` of the level of `μ₁` lifts along `dπ₁` to a tangent vector `v` of
    -- `μ_K⁻¹(0)`; then `dμ v = dμ₁ (dπ₁ v) ∘ dp = dμ₁ w ∘ dp = 0`, so `v` is tangent to `μ⁻¹(0)`.
    let j₁ := levelToLevelComp hμ hι hsmul z
    have hv := differential_mfderiv_apply_eq hμ h₁ hμ₁ j₁
      ((hK.isSmoothEmbedding_coe_levelSubMulAction hreg₁ hn₁).contMDiff.mdifferentiableAt (by simp))
      ((hπ₁.contMDiff j₁).mdifferentiableAt (by simp)) v
    refine LinearMap.mem_range.1 ((hμ.range_mfderiv_coe_levelSubMulAction hreg hn z).ge
      (LinearMap.mem_ker.2 (LinearMap.ext fun ξ ↦ (hv ξ).symm.trans ?_)))
    rw [← hvw]
    exact LinearMap.congr_fun (h₁.differential_mfderiv_eq_zero
      (fun y ↦ h₁.mem_levelSubMulAction.1 y.property) _ w) _
  rw [← comp_apply (f := Φ), hΦ.1, comp_apply]
  exact congrArg π₂ (Subtype.ext (hy.trans (congrArg π₁ (Subtype.ext hz₁))).symm)

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
