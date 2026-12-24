/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.ReducedForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifting theorem

Let a Lie group $`G` act smoothly and properly by symplectomorphisms on a symplectic manifold
$`(M, \sigma)`, with coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, let $`c` be a
regular value of $`\mu` whose coadjoint stabilizer $`G_c` acts freely on the level $`\mu^{-1}(c)`,
and let $`O = G / G_c` be the coadjoint orbit of $`c`, with its Kirillov–Kostant–Souriau form
$`\omega_{\mathrm{KKS}}` and orbit map $`\iota_O([g]) = \operatorname{Ad}^*_g c`.

The *shifting theorem* says that reducing $`M` at $`c` is the same as reducing $`M \times O^-` at
zero, where $`O^-` is the orbit with the reversed form $`-\omega_{\mathrm{KKS}}`. This file proves
it for the Marsden–Weinstein–Meyer reduced spaces of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace`.

Unless stated otherwise, the declarations named below are in the namespace
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* $`\Psi(x, o) = \mu(x) - \iota_O(o)` is a coadjoint-equivariant moment map of
  $`\sigma \boxplus (-\omega_{\mathrm{KKS}})` for the diagonal action of $`G` on $`M \times O`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_neg_coadjointOrbitForm)}`prod_neg_coadjointOrbitForm`).
  Its zero level is the set of pairs with $`\mu(x) = \iota_O(o)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_neg_coadjointOrbitForm)}`mem_levelSubMulAction_prod_neg_coadjointOrbitForm`).
* The opposite sign $`\Psi^+(x, o) = \mu(x) + \iota_O(o)` is a coadjoint-equivariant moment map of
  $`\sigma \boxplus \omega_{\mathrm{KKS}}`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_coadjointOrbitForm)}`prod_coadjointOrbitForm`),
  whose zero level is the set of pairs with $`\mu(x) = -\iota_O(o)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_coadjointOrbitForm)}`mem_levelSubMulAction_prod_coadjointOrbitForm`):
  it reduces $`M` at the orbit of $`-c`. When $`c` is fixed by the coadjoint action, as for a
  commutative group, $`O` is the point $`c`, and the two zero levels are $`\mu^{-1}(c) \times O` and
  $`\mu^{-1}(-c) \times O`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall)}`mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall)}`mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall`).
* Zero is a regular value of $`\Psi`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_prod_neg_coadjointOrbitForm)}`forall_differential_surjective_prod_neg_coadjointOrbitForm`),
  and the coadjoint stabilizer $`G_0`, which is all of $`G`, acts freely on $`\Psi^{-1}(0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm)}`isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm`,
  and
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_eq_bot_of_sub_orbitMap_eq_zero)}`stabilizer_eq_bot_of_sub_orbitMap_eq_zero`
  for the stabilizers in $`G`): if $`k` fixes $`(x, g G_c)`, then $`g^{-1} k g` lies in $`G_c` and
  fixes the point $`g^{-1} \cdot x` of $`\mu^{-1}(c)`. So the Marsden–Weinstein–Meyer theorem
  applies to $`M \times O^-` at zero.
* The map $`\Psi^{-1}(0) \to \mu^{-1}(c) / G_c`, $`(x, g G_c) \mapsto [g^{-1} \cdot x]`, is a
  surjective smooth submersion whose fibres are the orbits of $`G_0`: on points it is the orbit
  projection of the orbit fibre product $`W_O`, whose transverse fibre-product atlas agrees with the
  regular-level atlas of $`\Psi^{-1}(0)`: the identity of points is a diffeomorphism
  $`j : \Psi^{-1}(0) \simeq W_O`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct)}`levelDiffeomorphOrbitFiberProduct`).
  It therefore descends to a diffeomorphism of reduced spaces

  $`\Phi : \Psi^{-1}(0) / G_0 \simeq \mu^{-1}(c) / G_c`, $`\Phi [(x, g G_c)] = [g^{-1} \cdot x]`

  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph)}`shiftingReducedSpaceDiffeomorph`),
  with inverse $`[z] \mapsto [(z, G_c)]`, and $`\Phi \circ \pi_0 = q_W \circ j` for the orbit
  projections $`\pi_0` of $`\Psi^{-1}(0)` and $`q_W` of $`W_O`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_comp_quotientMk)}`shiftingReducedSpaceDiffeomorph_comp_quotientMk`).
* The map $`q_W \circ j : \Psi^{-1}(0) \to \mu^{-1}(c) / G_c` itself presents the reduction of
  $`M \times O^-` at zero, without passing through the quotient $`\Psi^{-1}(0) / G_0`: it is a
  submersion
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph)}`isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph`),
  surjective since $`q_W` is
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_surjective)}`orbitFiberProductProj_surjective`),
  whose fibres are the $`G`-orbits
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul)}`orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul`),
  and for an action preserving $`\sigma` it pulls a reduced form $`\eta` of $`M` at $`c`,
  $`\pi^* \eta = i^* \sigma`, back to the restriction of $`\sigma \boxplus (-\omega_{\mathrm{KKS}})`
  to $`\Psi^{-1}(0)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_orbitFiberProductProj_comp_levelDiffeomorph)}`mpullback_orbitFiberProductProj_comp_levelDiffeomorph`).
  These are the inputs that reduction in stages
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.Normal")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range`)
  takes for the direct reduction of $`M \times O^-` at zero. Applying it to $`\Psi` would compare
  reduction of $`M \times O^-` in stages with the reduction of $`M` at $`c`; that comparison is not
  proved here.
* $`\Phi` pulls the reduced form of $`M` at $`c` back to the reduced form of $`M \times O^-` at zero
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_shiftingReducedSpaceDiffeomorph)}`mpullback_shiftingReducedSpaceDiffeomorph`):
  the section $`z \mapsto (z, G_c)` of $`\Psi^{-1}(0)` over $`\mu^{-1}(c)` satisfies
  $`\Phi^{-1} \circ \pi = \pi_0 \circ (z \mapsto (z, G_c))`, and it pulls
  $`\sigma \boxplus (-\omega_{\mathrm{KKS}})` back to the restriction of $`\sigma`, since its orbit
  component is constant. So $`\Phi` is a symplectomorphism between the two reduced spaces. This
  comparison needs neither closedness, nondegeneracy nor invariance of $`\sigma`.
* Conversely, for an action preserving $`\sigma`, $`\Phi` carries a reduced form $`\eta` of $`M` at
  $`c` to a reduced form of $`M \times O^-` at zero,
  $`\pi_0^* (\Phi^* \eta) = i_0^* (\sigma \boxplus (-\omega_{\mathrm{KKS}}))`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph)}`mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph`),
  because $`\Phi \circ \pi_0 = q_W \circ j`. So the reduced form of $`M` at $`c` alone supplies the
  direct reduced form of $`M \times O^-` at zero, without invoking the existence part of the
  Marsden–Weinstein–Meyer theorem for $`M \times O^-`; this is the form that reduction in stages at
  zero
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.ReducedSpace")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.NormalSecondStageData.exists_diffeomorph_quotientMk_eq_and_mpullback_eq_subtypeLevel`)
  takes for $`\Psi`.

All Lie group structures on the stabilizers $`G_c` and $`G_0` are arbitrary, and the theorem holds
for every value $`c`, whether or not it is fixed by the coadjoint action.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_neg_coadjointOrbitForm)}`prod_neg_coadjointOrbitForm`:
  $`\Psi` is a coadjoint-equivariant moment map on $`M \times O^-`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.prod_coadjointOrbitForm)}`prod_coadjointOrbitForm`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_coadjointOrbitForm)}`mem_levelSubMulAction_prod_coadjointOrbitForm`:
  the moment map $`\mu + \iota_O` of the opposite sign on $`M \times O` and its zero level.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall)}`mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall)}`mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall`:
  the two zero levels for a coadjoint-fixed value $`c`, as for a commutative group.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_prod_neg_coadjointOrbitForm)}`forall_differential_surjective_prod_neg_coadjointOrbitForm`:
  zero is a regular value of $`\Psi`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm)}`isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm`:
  $`G_0` acts freely on $`\Psi^{-1}(0)`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct)}`levelDiffeomorphOrbitFiberProduct`:
  the identity of points $`j : \Psi^{-1}(0) \simeq W_O` is a diffeomorphism.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphShiftingLevel)}`levelDiffeomorphShiftingLevel`:
  the identity of points is a diffeomorphism from $`\Psi^{-1}(0)` to {name}`TauCeti.ShiftingLevel`,
  the same zero level with $`\Psi` read in a basis.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph)}`shiftingReducedSpaceDiffeomorph`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_mk)}`shiftingReducedSpaceDiffeomorph_mk`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_symm_mk)}`shiftingReducedSpaceDiffeomorph_symm_mk`:
  the diffeomorphism of reduced spaces.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_comp_quotientMk)}`shiftingReducedSpaceDiffeomorph_comp_quotientMk`:
  $`\Phi \circ \pi_0 = q_W \circ j`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_eq_bot_of_sub_orbitMap_eq_zero)}`stabilizer_eq_bot_of_sub_orbitMap_eq_zero`:
  $`G` acts freely at the points of $`\Psi^{-1}(0)`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph)}`isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul)}`orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_orbitFiberProductProj_comp_levelDiffeomorph)}`mpullback_orbitFiberProductProj_comp_levelDiffeomorph`:
  $`q_W \circ j` is a surjective submersion with the $`G`-orbits as fibres, pulling a reduced form
  at $`c` back to the restriction of $`\sigma \boxplus (-\omega_{\mathrm{KKS}})`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_shiftingReducedSpaceDiffeomorph)}`mpullback_shiftingReducedSpaceDiffeomorph`:
  *the shifting theorem*, it is a symplectomorphism.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph)}`mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph`:
  for an action preserving $`\sigma`, $`\Phi` carries a reduced form of $`M` at $`c` to a reduced
  form of $`M \times O^-` at zero.

## References

* E. Meinrenken, _Symplectic geometry_, lecture notes, University of Toronto, 2000,
  Proposition 8.6 (the shifting trick).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.4 (the shifting trick for compact groups).
* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and the shifting theorem).
* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 5 (reduction by stages, for
  which the shifting construction presents the direct reduction at zero).
-/

public section

noncomputable section

open Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)

/-! ### The shifting moment map -/

section Level

include h in
variable (c) in
/-- *The shifting moment map.* For the diagonal action of {lean}`G` on $`M \times O`, where
$`O = G / G_c` is the coadjoint orbit of {lean}`c`, the map $`\Psi(x, o) = \mu(x) - \iota_O(o)` is a
coadjoint-equivariant moment map of the product form $`\sigma \boxplus (-\omega_{\mathrm{KKS}})`:
the sum of {lean}`μ` and of the moment map $`-\iota_O` of the reversed Kirillov–Kostant–Souriau
form. -/
theorem prod_neg_coadjointOrbitForm :
    (σ.prod (-c.coadjointOrbitForm)).IsEquivariantMomentMap
      fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
        μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  simpa only [sub_eq_add_neg] using h.prod c.isEquivariantMomentMap_coadjointOrbitForm.neg

/-- *The zero level of the shifting moment map* consists of the pairs $`(x, o)` of $`M \times O`
with $`\mu(x) = \iota_O(o)`. -/
theorem mem_levelSubMulAction_prod_neg_coadjointOrbitForm
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ↔
      μ p.1 = (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  rw [mem_levelSubMulAction, sub_eq_zero]

/-- *The section of the zero level of the shifting moment map*: for {lean}`x` in the level
$`\mu^{-1}(c)`, the pair $`(x, G_c)` lies in $`\Psi^{-1}(0)`, since $`\iota_O(G_c) = c = \mu(x)`. -/
theorem prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm [FiniteDimensional ℝ E']
    (x : h.levelSubMulAction c) :
    ((x : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) ∈
      (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :=
  h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.2 ((h.apply_eq_orbitMap_iff (g := 1)).2
    (by simpa using h.mem_levelSubMulAction.1 x.property))

/-- *Zero is a regular value of the shifting moment map* $`\Psi(x, o) = \mu(x) - \iota_O(o)` when
{lean}`c` is a regular value of {lean}`μ`. -/
theorem forall_differential_surjective_prod_neg_coadjointOrbitForm
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x)) :
    ∀ p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 = 0 →
        Function.Surjective ((h.prod_neg_coadjointOrbitForm c).differential p) := by
  intro p hp
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hreg₀ := isRegularValue_iff.1 (h.isRegularValue_sub_orbitMap hreg b) p
    (funext fun i ↦ by simp [← LinearMap.sub_apply, hp])
  rw [← (h.prod_neg_coadjointOrbitForm c).isRegularPoint_components_iff b]
  simpa only [LinearMap.sub_apply] using hreg₀

include h in
variable (c) in
/-- *The moment map of the opposite sign.* For the diagonal action of {lean}`G` on $`M \times O`,
the map $`\Psi^+(x, o) = \mu(x) + \iota_O(o)` is a coadjoint-equivariant moment map of
$`\sigma \boxplus \omega_{\mathrm{KKS}}`, with the Kirillov–Kostant–Souriau form not reversed. Its
zero level is $`\{(x, o) \mid \mu(x) = -\iota_O(o)\}`
({forward}`mem_levelSubMulAction_prod_coadjointOrbitForm`), so reducing it at zero reduces {lean}`M`
at the orbit of $`-c`, not of {lean}`c`. -/
theorem prod_coadjointOrbitForm :
    (σ.prod c.coadjointOrbitForm).IsEquivariantMomentMap
      fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
        μ p.1 + (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 :=
  h.prod c.isEquivariantMomentMap_coadjointOrbitForm

/-- *The zero level of the moment map of the opposite sign* consists of the pairs $`(x, o)` of
$`M \times O` with $`\mu(x) = -\iota_O(o)`. -/
theorem mem_levelSubMulAction_prod_coadjointOrbitForm
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_coadjointOrbitForm c).levelSubMulAction 0 ↔
      μ p.1 = -(Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 := by
  rw [mem_levelSubMulAction, add_eq_zero_iff_eq_neg]

/-! When $`c` is fixed by the coadjoint action, for instance when the coadjoint action is trivial,
as for a commutative group ({name}`TauCeti.Lie.coadjointRepresentation_eq_one`), the coadjoint orbit
$`O` of $`c` is the single point $`c` ({name}`Representation.orbitMap_eq_self_of_forall`,
{name}`Representation.subsingleton_quotient_stabilizer_of_forall`), so the shifting moment map is
$`\Psi(x, o) = \mu(x) - c` and its zero level is $`\mu^{-1}(c) \times O`, while the zero level of
$`\Psi^+(x, o) = \mu(x) + c` is $`\mu^{-1}(-c) \times O`. -/

/-- *The zero level of the shifting moment map at a coadjoint-fixed value* {lean}`c`, for instance
of a commutative group, is $`\mu^{-1}(c) \times O`, where the coadjoint orbit $`O` of {lean}`c` is a
point. -/
theorem mem_levelSubMulAction_prod_neg_coadjointOrbitForm_of_forall
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ↔ μ p.1 = c := by
  rw [h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm,
    Representation.orbitMap_eq_self_of_forall hc]

/-- *The zero level of the moment map of the opposite sign at a coadjoint-fixed value* {lean}`c`,
for instance of a commutative group, is $`\mu^{-1}(-c) \times O`, where the coadjoint orbit $`O` of
{lean}`c` is a point. -/
theorem mem_levelSubMulAction_prod_coadjointOrbitForm_of_forall
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c)
    {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c} :
    p ∈ (h.prod_coadjointOrbitForm c).levelSubMulAction 0 ↔ μ p.1 = -c := by
  rw [h.mem_levelSubMulAction_prod_coadjointOrbitForm,
    Representation.orbitMap_eq_self_of_forall hc]

end Level

/-! ### The reduced space of $`M \times O^-` at zero -/

section Reduced

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [ProperSMul G M]
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  {n : ℕ} (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  {n₀ : ℕ} (hn₀ : finrank ℝ (E' × Subgroup.QuotientModelSpace I
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) - finrank ℝ (GroupLieAlgebra I G) = n₀)
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  (d₀ : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer 0) F₀)
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ (GroupLieAlgebra I G))

omit [I'.Boundaryless] [ProperSMul G M] in
/-- *The coadjoint stabilizer of zero acts freely on the zero level of the shifting moment map* when
$`G_c` acts freely on the level $`\mu^{-1}(c)`: the zero level is the orbit fibre product, on which
{lean}`G` acts freely
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_orbitFiberProduct`). -/
theorem isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
      ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) := by
  let _ := h.orbitFiberProductMulAction c (Module.finBasis ℝ (GroupLieAlgebra I G))
  have := h.isCancelSMul_orbitFiberProduct (c := c) (Module.finBasis ℝ (GroupLieAlgebra I G))
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun k p hk ↦ Subtype.ext ?_
  -- `k` fixes `p`, read as a point of the orbit fibre product.
  let q : OrbitFiberProduct μ c (Module.finBasis ℝ (GroupLieAlgebra I G)) :=
    ⟨p.val, (components_eq_orbitMap_iff_apply_eq _).2
      (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 p.property)⟩
  have hk' : (k : G) • p.val = p.val := congrArg Subtype.val hk
  exact IsCancelSMul.eq_one_of_smul (x := q)
    (Subtype.ext ((h.coe_smul_orbitFiberProduct _ (k : G) q).trans hk'))

omit [I'.Boundaryless] [ProperSMul G M] in
include h in
/-- *{lean}`G` acts freely on the zero level of the shifting moment map*
$`\Psi(x, o) = \mu(x) - \iota_O(o)` when $`G_c` acts freely on the level $`\mu^{-1}(c)`: the
stabilizer in {lean}`G` of every point of $`\Psi^{-1}(0)` is trivial. This is the freeness
hypothesis of the reduction of $`M \times O^-` at zero, stated for {lean}`G` itself rather than for
the coadjoint stabilizer $`G_0` of zero. -/
theorem stabilizer_eq_bot_of_sub_orbitMap_eq_zero
    (p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (hp : μ p.1 - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 = 0) :
    MulAction.stabilizer G p = ⊥ := by
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  -- The stabilizer in `G_0`, which acts freely on `Ψ⁻¹(0)`, is the stabilizer in `G`.
  exact ((h.prod_neg_coadjointOrbitForm c).stabilizer_levelSubMulAction_eq_bot_iff
    ⟨p, (h.prod_neg_coadjointOrbitForm c).mem_levelSubMulAction.2 hp⟩).1
    (IsCancelSMul.stabilizer_eq_bot _)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- *The zero level of the shifting moment map is the orbit fibre product.* The identity of points
is a diffeomorphism $`j` from the regular-level atlas of the zero level $`\Psi^{-1}(0)` of the
shifting moment map to the transverse fibre-product atlas of the orbit fibre product $`W_O`, read in
a basis {lean}`b` of $`\mathfrak{g}`: both make the inclusion into $`M \times O` a smooth embedding.
Composed with
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`, it
identifies $`\Psi^{-1}(0)` with {name}`TauCeti.ShiftingLevel`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphShiftingLevel`). -/
def levelDiffeomorphOrbitFiberProduct :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ≃ₘ⟮𝓘(ℝ, Fin n₀ → ℝ),
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ (Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)⟯
      OrbitFiberProduct μ c b :=
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := h.orbitFiberProductChartedSpace c hreg b
  (Diffeomorph.refl _ (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∞).subtypeOfIsSmoothEmbedding
    (s := ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :
      Set (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)))
    (t := {p | (fun i ↦ μ p.1 (b i)) =
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)})
    ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀)
    (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b) fun _ ↦
      h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.trans
        (components_eq_orbitMap_iff_apply_eq _).symm

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The identification of the zero level of the shifting moment map with the orbit fibre product
is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphOrbitFiberProduct
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe ..

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The inverse identification of the orbit fibre product with the zero level of the shifting
moment map is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphOrbitFiberProduct_symm
    (q : OrbitFiberProduct μ c b) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    ((h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).symm q :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = q.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_symm_apply_coe ..

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- *The two models of the zero level of the shifting moment map agree.* The identity of points is a
diffeomorphism from the regular-level atlas of the zero level $`\Psi^{-1}(0)` of the moment map
$`\Psi` of $`M \times O^-` to the regular-fibre atlas of {name}`TauCeti.ShiftingLevel`, with $`\Psi`
read in a basis {lean}`b` of $`\mathfrak{g}`: it is
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct` followed by
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`. -/
def levelDiffeomorphShiftingLevel :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 ≃ₘ⟮𝓘(ℝ, Fin n₀ → ℝ),
      𝓘(ℝ, Fin (finrank ℝ (E' × Subgroup.QuotientModelSpace I
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)⟯
      ShiftingLevel μ c b :=
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := h.orbitFiberProductChartedSpace c hreg b
  letI := h.shiftingLevelChartedSpace c hreg b
  (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).trans
    (h.orbitFiberProductDiffeomorphShiftingLevel hreg b)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The identification of the two models of the zero level of the shifting moment map is the
identity of points. -/
@[simp]
theorem coe_levelDiffeomorphShiftingLevel
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    (h.levelDiffeomorphShiftingLevel hreg hn₀ b p :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact (h.coe_orbitFiberProductDiffeomorphShiftingLevel hreg b _).trans
    (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The inverse identification of {name}`TauCeti.ShiftingLevel` with the zero level of the shifting
moment map is the identity of points. -/
@[simp]
theorem coe_levelDiffeomorphShiftingLevel_symm (q : ShiftingLevel μ c b) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.shiftingLevelChartedSpace c hreg b
    ((h.levelDiffeomorphShiftingLevel hreg hn₀ b).symm q :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = q.val := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact (h.coe_levelDiffeomorphOrbitFiberProduct_symm hreg hn₀ b _).trans
    (h.coe_orbitFiberProductDiffeomorphShiftingLevel_symm hreg b q)

/-- The map $`\Psi^{-1}(0) \to \mu^{-1}(c) / G_c`, $`(x, g G_c) \mapsto [g^{-1} \cdot x]`, is a
smooth submersion: it is the orbit projection of the orbit fibre product read through the
identification of points. -/
theorem isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    IsSubmersion 𝓘(ℝ, Fin n₀ → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞
      (h.orbitFiberProductProj c b ∘ h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b) := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  exact (h.isSubmersion_orbitFiberProductProj hreg hn d b).comp_diffeomorph
    (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b) (by simp)

/-- *The reduced form on the zero level of the shifting moment map.* With the hypotheses of the
Marsden–Weinstein–Meyer theorem at {lean}`c`, and for an action of {lean}`G` preserving {lean}`σ`,
let {lean}`η` be a reduced form of $`\mu^{-1}(c) / G_c`, $`\pi^* \eta = i^* \sigma`. Then {lean}`η`
pulls back along the map $`\Psi^{-1}(0) \to \mu^{-1}(c) / G_c`,
$`(x, g G_c) \mapsto [g^{-1} \cdot x]`, to the restriction of the form
$`\sigma \boxplus (-\omega_{\mathrm{KKS}})` of $`M \times O^-` to the zero level $`\Psi^{-1}(0)` of
the shifting moment map. So this map is a presentation of the reduction of $`M \times O^-` at zero,
with reduced form {lean}`η`. Neither closedness nor nondegeneracy of {lean}`σ` or {lean}`η` is
needed. -/
theorem mpullback_orbitFiberProductProj_comp_levelDiffeomorph
    -- The basis is bound here rather than taken from the section: the unused section variable
    -- check searches the statement for each section variable without caching, and `κ`, its
    -- `Fintype` instance and `b` occur only deep in this statement, costing minutes for each.
    {κ : Type*} [Fintype κ] (b : Basis κ ℝ (GroupLieAlgebra I G))
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b).contMDiff
            η =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) := by
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitFiberProduct hreg b
  have := h.isManifold_orbitRelQuotient hreg hn d
  intro η hη
  have hval := ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
  -- The identification `j : Ψ⁻¹(0) ≃ W_O` is the identity of points, so it carries `pr_M` and
  -- `pr_O` on the orbit fibre product `W_O` to the two projections on `Ψ⁻¹(0)`.
  have hM : (fun p : OrbitFiberProduct μ c b ↦ p.val.1) ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b = Prod.fst ∘ Subtype.val :=
    funext fun p ↦ congrArg Prod.fst (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)
  have hO : (fun p : OrbitFiberProduct μ c b ↦ p.val.2) ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b = Prod.snd ∘ Subtype.val :=
    funext fun p ↦ congrArg Prod.snd (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p)
  -- On `W_O` the form `η` pulls back to `pr_M^* σ - pr_O^* ω_KKS`.
  rw [← SmoothForm.mpullback_mpullback (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b)
      (h.orbitFiberProductProj c b) (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b).contMDiff
      (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff η,
    (h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg hn d b hG η).1 hη,
    map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ (contMDiff_fst.comp hval) hM,
    SmoothForm.mpullback_congr _ (contMDiff_snd.comp hval) hO]
  -- The product form is `pr₁^* σ + pr₂^* (-ω_KKS)`; it occurs in the type of the zero level, so it
  -- is unfolded with `simp` rather than `rw`.
  simp only [prod_def, map_add, map_neg, SmoothForm.mpullback_mpullback, sub_eq_add_neg]

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- *The fibres of $`(x, g G_c) \mapsto [g^{-1} \cdot x]` on the zero level of the shifting moment
map are the {lean}`G`-orbits*: two points of $`\Psi^{-1}(0)` have the same image in
$`\mu^{-1}(c) / G_c` exactly when some element of {lean}`G` carries the second to the first in
$`M \times O`. -/
theorem orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul
    (p p' : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) =
        h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p') ↔
      ∃ g : G, g • (p' : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p := by
  rw [h.orbitFiberProductProj_eq_orbitFiberProductProj_iff, coe_levelDiffeomorphOrbitFiberProduct,
    coe_levelDiffeomorphOrbitFiberProduct]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k⁻¹, inv_smul_eq_iff.2 hk.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The fibres of $`(x, g G_c) \mapsto [g^{-1} \cdot x]` on the zero level of the shifting moment
map are the orbits of the coadjoint stabilizer $`G_0`, which is all of {lean}`G`. -/
private theorem orbitFiberProductProj_levelDiffeomorph_eq_iff
    (p p' : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) =
        h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p') ↔
      ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer 0, k • p' = p := by
  rw [h.orbitFiberProductProj_levelDiffeomorph_eq_iff_exists_smul]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, Representation.mem_stabilizer.2 (map_zero _)⟩, Subtype.ext hg⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

variable (c) in
/-- *The shifting diffeomorphism of reduced spaces.* With the hypotheses of the
Marsden–Weinstein–Meyer theorem at {lean}`c` ({lean}`G` acts properly on {lean}`M`, {lean}`c` is a
regular value of the coadjoint-equivariant moment map {lean}`μ`, and $`G_c`, with the Lie group
structure {lean}`d`, acts freely on the level $`\mu^{-1}(c)`), and any Lie group structure
{lean}`d₀` on the coadjoint stabilizer $`G_0` of zero, the map

$`\Phi : \Psi^{-1}(0) / G_0 \simeq \mu^{-1}(c) / G_c`, $`\Phi [(x, g G_c)] = [g^{-1} \cdot x]`

({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_mk`) is a
diffeomorphism from the reduced space of $`M \times O^-` at zero, for the shifting moment map
$`\Psi(x, o) = \mu(x) - \iota_O(o)`, onto the reduced space of {lean}`M` at {lean}`c`. Its inverse
sends $`[z]` to the orbit of $`(z, G_c)`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph_symm_mk`).
-/
def shiftingReducedSpaceDiffeomorph :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
        ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace F₀ (Fin n₀ → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))⟯
      MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  -- `(x, g G_c) ↦ [g⁻¹ • x]` is a surjective submersion out of `Ψ⁻¹(0)` whose fibres are the
  -- `G_0`-orbits.
  (h.prod_neg_coadjointOrbitForm c).diffeomorphOfOrbitSubmersion 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    (h.orbitFiberProductProj c _ ∘
      h.levelDiffeomorphOrbitFiberProduct hreg hn₀ (Module.finBasis ℝ (GroupLieAlgebra I G)))
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ _)
    ((h.orbitFiberProductProj_surjective _).comp
      (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ _).surjective)
    (h.orbitFiberProductProj_levelDiffeomorph_eq_iff hreg hn₀ _)

/-- *The shifting diffeomorphism on a point of the zero level*: $`\Phi([p]) = q_W(j(p))`, where $`j`
identifies $`\Psi^{-1}(0)` with the orbit fibre product $`W_O`, read in any basis {lean}`b` of
$`\mathfrak{g}`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`), and
$`q_W(x, g G_c) = [g^{-1} \cdot x]` is the orbit projection of the orbit fibre product. -/
theorem shiftingReducedSpaceDiffeomorph_quotientMk
    (p : (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀ (Quotient.mk _ p) =
      h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b p) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.orbitFiberProductChartedSpace c hreg (Module.finBasis ℝ (GroupLieAlgebra I G))
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  -- By definition `Φ` is induced by `q_W ∘ j` in the basis `Module.finBasis`, and in every basis
  -- `q_W (j p)` is `[g⁻¹ • x]` for `p = (x, g G_c)`.
  refine (congrFun ((h.prod_neg_coadjointOrbitForm c).diffeomorphOfOrbitSubmersion_comp_mk
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀ _
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ _)
    ((h.orbitFiberProductProj_surjective _).comp
      (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ _).surjective)
    (h.orbitFiberProductProj_levelDiffeomorph_eq_iff hreg hn₀
      (Module.finBasis ℝ (GroupLieAlgebra I G)))) p).trans ?_
  have hfin := h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀
    (Module.finBasis ℝ (GroupLieAlgebra I G)) p
  have hb := h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ b p
  rw [Function.comp_apply,
    h.orbitFiberProductProj_eq _ _ ((QuotientGroup.out_eq' _).trans (congrArg Prod.snd hfin).symm),
    h.orbitFiberProductProj_eq _ _ ((QuotientGroup.out_eq' _).trans (congrArg Prod.snd hb).symm)]
  exact congrArg _ (Subtype.ext (congrArg (fun y ↦ (p.val.2.out)⁻¹ • y.1) (hfin.trans hb.symm)))

/-- *The shifting diffeomorphism on the zero level*: $`\Phi \circ \pi_0 = q_W \circ j`, where
$`\pi_0` is the orbit projection of $`\Psi^{-1}(0)`, $`j` identifies $`\Psi^{-1}(0)` with the orbit
fibre product $`W_O`, read in any basis {lean}`b` of $`\mathfrak{g}`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`), and
$`q_W(x, g G_c) = [g^{-1} \cdot x]` is the orbit projection of the orbit fibre product. -/
theorem shiftingReducedSpaceDiffeomorph_comp_quotientMk :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ⇑(h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀) ∘ Quotient.mk _ =
      h.orbitFiberProductProj c b ∘ h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b :=
  funext (h.shiftingReducedSpaceDiffeomorph_quotientMk hreg hn d hn₀ d₀ b)

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- *The map $`\Psi^{-1}(0) \to \mu^{-1}(c) / G_c` on an explicit point*:
$`q_W(j(x, g G_c)) = [g^{-1} \cdot x]`, where $`j` identifies $`\Psi^{-1}(0)` with the orbit fibre
product $`W_O`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelDiffeomorphOrbitFiberProduct`). -/
@[simp]
theorem orbitFiberProductProj_levelDiffeomorphOrbitFiberProduct_mk (x : M) (g : G)
    (hx : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∈
        (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitFiberProductChartedSpace c hreg b
    h.orbitFiberProductProj c b (h.levelDiffeomorphOrbitFiberProduct hreg hn₀ b ⟨_, hx⟩) =
      Quotient.mk _ ⟨g⁻¹ • x, h.mem_levelSubMulAction.2 (h.apply_eq_orbitMap_iff.1
        (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 hx))⟩ := by
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitFiberProductChartedSpace c hreg b
  rw [h.orbitFiberProductProj_eq _ _
      (congrArg Prod.snd (h.coe_levelDiffeomorphOrbitFiberProduct hreg hn₀ _ ⟨_, hx⟩)).symm]
  exact congrArg _ (Subtype.ext (by simp))

/-- *The formula for the shifting diffeomorphism*: $`\Phi [(x, g G_c)] = [g^{-1} \cdot x]`. -/
@[simp]
theorem shiftingReducedSpaceDiffeomorph_mk (x : M) (g : G)
    (hx : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∈
        (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀ (Quotient.mk _ ⟨_, hx⟩) =
      Quotient.mk _ ⟨g⁻¹ • x, h.mem_levelSubMulAction.2 (h.apply_eq_orbitMap_iff.1
        (h.mem_levelSubMulAction_prod_neg_coadjointOrbitForm.1 hx))⟩ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitFiberProductChartedSpace c hreg (Module.finBasis ℝ (GroupLieAlgebra I G))
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  rw [h.shiftingReducedSpaceDiffeomorph_quotientMk hreg hn d hn₀ d₀
      (Module.finBasis ℝ (GroupLieAlgebra I G)),
    orbitFiberProductProj_levelDiffeomorphOrbitFiberProduct_mk]

/-- *The inverse of the shifting diffeomorphism* sends the orbit $`[z]` of a point {lean}`z` of the
level $`\mu^{-1}(c)` to the orbit of $`(z, G_c)`. -/
@[simp]
theorem shiftingReducedSpaceDiffeomorph_symm_mk (z : h.levelSubMulAction c) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm (Quotient.mk _ z) =
      Quotient.mk _ ⟨_, h.prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm z⟩ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  -- `Φ [(z, G_c)] = [1⁻¹ • z] = [z]` (`shiftingReducedSpaceDiffeomorph_mk`).
  refine Eq.trans ?_ ((h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm_apply_apply _)
  rw [shiftingReducedSpaceDiffeomorph_mk]
  exact congrArg _ (congrArg _ (Subtype.ext (by simp)))

omit [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- Along the section $`z \mapsto (z, G_c)` of the zero level of the shifting map over the level
$`\mu^{-1}(c)`, the form $`\sigma \boxplus (-\omega_{\mathrm{KKS}})` of $`M \times O` pulls back to
the restriction of {lean}`σ`, since the second component of the section is constant. -/
private theorem mpullback_prodMk_one_prod_neg_coadjointOrbitForm :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    SmoothForm.mpullback
        (fun z : h.levelSubMulAction c ↦
          ((z : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)))
        ((h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff.prodMk contMDiff_const)
        (σ.prod (-c.coadjointOrbitForm)) =
      SmoothForm.mpullback Subtype.val (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
        σ := by
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  rw [prod_def, map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  -- The first summand is the right-hand side: `Prod.fst ∘ (fun z ↦ (↑z, 1))` is `Subtype.val` by
  -- unfolding `Function.comp` and `Prod.fst`, so it remains to kill the second summand.
  refine add_eq_left.2 (Subtype.ext ?_)
  rw [SmoothForm.coe_mpullback]
  exact mpullback_const two_ne_zero _ _

/-- *The shifting theorem.* Let a Lie group {lean}`G` act smoothly and properly on $`(M, \sigma)`
with coadjoint-equivariant moment map {lean}`μ`, let {lean}`c` be a regular value of {lean}`μ` at
which $`G_c` acts freely on the level, and let $`O = G / G_c` be the coadjoint orbit of {lean}`c`,
with its Kirillov–Kostant–Souriau form $`\omega_{\mathrm{KKS}}`. Reduction of {lean}`M` at {lean}`c`
is reduction at zero of $`M \times O^- = (M \times O, \sigma \boxplus (-\omega_{\mathrm{KKS}}))`,
for the shifting moment map $`\Psi(x, o) = \mu(x) - \iota_O(o)`: the diffeomorphism
$`[(x, g G_c)] \mapsto [g^{-1} \cdot x]` of reduced spaces
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph`) pulls a
reduced form {lean}`η` of $`\mu^{-1}(c) / G_c`, characterized by $`\pi^* \eta = i^* \sigma`, back to
the reduced form {lean}`η₀` of $`\Psi^{-1}(0) / G`, characterized by
$`\pi_0^* \eta_0 = i_0^* (\sigma \boxplus (-\omega_{\mathrm{KKS}}))`. In particular the
Marsden–Weinstein–Meyer reduced spaces of {lean}`M` at {lean}`c` and of $`M \times O^-` at zero are
symplectomorphic. Neither closedness nor nondegeneracy of {lean}`σ`, nor invariance of {lean}`σ`, is
needed for this comparison. -/
theorem mpullback_shiftingReducedSpaceDiffeomorph :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    ∀ (η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
      (η₀ : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F₀ (Fin n₀ → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer 0)
          ((h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0))),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            ((h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
                d₀).contMDiff η₀ =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) →
        SmoothForm.mpullback _ (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).contMDiff η =
          η₀ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  intro η η₀ hη hη₀
  have hπ := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  have hπ₀ := (h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have hi := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hi₀ := (h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  -- The section `j z = (z, G_c)` of the zero level over the level `μ⁻¹(c)`; by the inverse
  -- formula, `Φ⁻¹ ∘ π = π₀ ∘ j`.
  let j : h.levelSubMulAction c → (h.prod_neg_coadjointOrbitForm c).levelSubMulAction 0 :=
    fun z ↦ ⟨_, h.prodMk_one_mem_levelSubMulAction_prod_neg_coadjointOrbitForm z⟩
  have hj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n₀ → ℝ) ∞ j :=
    hi₀.contMDiff_iff_comp.2 (hi.contMDiff.prodMk contMDiff_const)
  have hΦj : ⇑(h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm ∘ Quotient.mk _ =
      Quotient.mk _ ∘ j :=
    funext (h.shiftingReducedSpaceDiffeomorph_symm_mk hreg hn d hn₀ d₀)
  -- So `Φ⁻¹` carries `η₀` to `η`: `j` carries the restricted form of `M × O⁻` to that of `M`, and
  -- `Φ⁻¹ ∘ π = π₀ ∘ j`.
  have hsymm :=
    SmoothForm.mpullback_eq_of_mpullback_eq hi.contMDiff hπ.contMDiff hi₀.contMDiff hπ₀.contMDiff
      hη hη₀ Quotient.mk_surjective (hπ.surjective_mfderiv (by simp)) hj
      ((SmoothForm.mpullback_mpullback _ _ _ _ _).trans
        (h.mpullback_prodMk_one_prod_neg_coadjointOrbitForm hreg hn))
      (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).symm.contMDiff hΦj
  rw [← hsymm, SmoothForm.mpullback_mpullback_symm]

/-- *The shifting diffeomorphism carries reduced forms at {lean}`c` to reduced forms at zero.* With
the hypotheses of the Marsden–Weinstein–Meyer theorem at {lean}`c`, and for an action of {lean}`G`
preserving {lean}`σ`, let {lean}`η` be a reduced form of $`\mu^{-1}(c) / G_c`,
$`\pi^* \eta = i^* \sigma`. Then its pullback $`\Phi^* \eta` along the shifting diffeomorphism
$`\Phi : \Psi^{-1}(0) / G_0 \simeq \mu^{-1}(c) / G_c`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingReducedSpaceDiffeomorph`) is a reduced
form of $`M \times O^-` at zero:
$`\pi_0^* (\Phi^* \eta) = i_0^* (\sigma \boxplus (-\omega_{\mathrm{KKS}}))`. Neither closedness nor
nondegeneracy of {lean}`σ` or {lean}`η` is needed. -/
theorem mpullback_quotientMk_mpullback_shiftingReducedSpaceDiffeomorph
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
      (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ →
        SmoothForm.mpullback _
            ((h.prod_neg_coadjointOrbitForm c).isSubmersion_quotientMk_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
                d₀).contMDiff
            (SmoothForm.mpullback _
              (h.shiftingReducedSpaceDiffeomorph c hreg hn d hn₀ d₀).contMDiff η) =
          SmoothForm.mpullback Subtype.val
            ((h.prod_neg_coadjointOrbitForm c).isSmoothEmbedding_coe_levelSubMulAction
              (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀).contMDiff
            (σ.prod (-c.coadjointOrbitForm)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have := h.isCancelSMul_levelSubMulAction_prod_neg_coadjointOrbitForm (c := c)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  let _ := (h.prod_neg_coadjointOrbitForm c).levelSubMulActionChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  let _ := (h.prod_neg_coadjointOrbitForm c).orbitRelQuotientChartedSpace 0
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  have := h.isManifold_levelSubMulAction hreg hn
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_levelSubMulAction
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀
  have := h.isManifold_orbitRelQuotient hreg hn d
  have := (h.prod_neg_coadjointOrbitForm c).isManifold_orbitRelQuotient
    (h.forall_differential_surjective_prod_neg_coadjointOrbitForm hreg) hn₀ d₀
  intro η hη
  let b₀ := Module.finBasis ℝ (GroupLieAlgebra I G)
  let _ := h.orbitFiberProductChartedSpace c hreg b₀
  -- `Φ ∘ π₀ = q_W ∘ j`, and `q_W ∘ j` pulls `η` back to the restriction of `σ ⊞ (-ω_KKS)`.
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
    (h.isSubmersion_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b₀).contMDiff
    (h.shiftingReducedSpaceDiffeomorph_comp_quotientMk hreg hn d hn₀ d₀ b₀)]
  exact h.mpullback_orbitFiberProductProj_comp_levelDiffeomorph hreg hn d hn₀ b₀ hG η hη

end Reduced

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
