/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Shifting
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.BalancedProduct
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct

import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
import TauCeti.Geometry.Manifold.Submersion.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit reduction on the orbit fibre product and the shifting construction

Let a Lie group $`G` act smoothly by symplectomorphisms on $`(M, \sigma)`, with
coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, let $`c` be a regular value of
$`\mu`, and let $`O = G / G_c` be the coadjoint orbit of $`c`, with its Kirillov–Kostant–Souriau
form $`\omega_{KKS}` and orbit map $`\iota_O [g] = \operatorname{Ad}^*_g c`. The orbit fibre product

$`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`

({name}`TauCeti.OrbitFiberProduct`) is an embedded submanifold of $`M \times O` parametrizing
$`\mu^{-1}(O)`. This file carries the orbit-reduction identity from the balanced product
$`Y_O = G \times_{G_c} \mu^{-1}(c)` over to $`W_O`, through the diffeomorphism
$`\Phi : Y_O \to W_O`, $`[g, z] \mapsto (g \cdot z, g G_c)`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorph`), and from there
to the zero level of the shifting map.

The *orbit projection* of $`W_O` onto the reduced space $`Q = \mu^{-1}(c) / G_c` is

$`q_W : W_O \to Q`, $`q_W (x, g G_c) = [g^{-1} \cdot x]`

({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj`). It does not depend
on the representative $`g`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq`): replacing $`g`
by $`g h` with $`h \in G_c` moves $`g^{-1} \cdot x` inside its $`G_c`-orbit. It satisfies
$`q_W \circ \Phi = q_Y` for the projection $`q_Y [g, z] = [z]` of the balanced product
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_orbitFiberProductDiffeomorph`),
so it is a smooth surjective submersion, and its fibres are the orbits of the diagonal action
$`k \cdot (x, o) = (k \cdot x, k \cdot o)` of $`G`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq_orbitFiberProductProj_iff`).

When $`G` acts properly and $`G_c` acts freely on the level, the Marsden–Weinstein–Meyer reduced
form $`\omega_{red}` on $`Q` is the unique symplectic form with

$`q_W^* \omega_{red} = pr_M^* \sigma - pr_O^* \omega_{KKS}` on $`W_O`

({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub)}`existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), where $`pr_M` and $`pr_O`
are the two projections of $`W_O \subseteq M \times O`. This is the form
$`\omega - \mu^* \omega_{KKS}` of orbit reduction on $`\mu^{-1}(O)`, read on the manifold $`W_O`.
More generally, for an action preserving $`\sigma`, a two-form $`\eta` on $`Q` satisfies
$`\pi^* \eta = i^* \sigma` exactly when $`q_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub)}`mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub`):
pulled back along $`\Phi`, the two sides become the two sides of the orbit-reduction identity
$`q_Y^* \eta = i_Y^* \sigma - pr_Y^* \omega_{KKS}` on $`Y_O`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_quotientMk_eq_iff_mpullback_orbitProj_eq_sub`),
and pullback along a diffeomorphism is injective. Consequently
$`pr_M^* \sigma - pr_O^* \omega_{KKS}` is a closed two-form on $`W_O` whose null space at each point
is the kernel of the differential of $`q_W`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isClosed_and_ker_bilinFormAt_sub_eq_ker_mfderiv_orbitFiberProductProj)}`isClosed_and_ker_bilinFormAt_sub_eq_ker_mfderiv_orbitFiberProductProj`):
its null spaces are the tangent spaces of the fibres of $`q_W`, which are the $`G`-orbits of $`W_O`.

*The shifting construction.* The points of $`W_O` are the zeros of the shifting map
$`\Psi(x, o) = \mu(x) - \iota_O(o)` on $`M \times O`, the moment map of the diagonal action on
$`M \times O^-`, where $`O^-` carries $`-\omega_{KKS}`. Zero is a regular value of $`\Psi`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_sub_orbitMap`), and the
identity of points is a diffeomorphism from the transverse fibre-product atlas of $`W_O` to the
regular-fibre atlas of $`\Psi^{-1}(0)` ({forward}`TauCeti.ShiftingLevel`,
{forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`)
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`),
since both make the inclusion into $`M \times O` a smooth embedding. Read on $`\Psi^{-1}(0)` through
it, the orbit projection $`q_O (x, g G_c) = [g^{-1} \cdot x]` satisfies
$`q_O^* \omega_{red} = pr_M^* \sigma - pr_O^* \omega_{KKS}`, and $`\omega_{red}` is the unique
symplectic form doing so
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_comp_symm_eq_sub)}`existsUnique_isSymplectic_mpullback_orbitFiberProductProj_comp_symm_eq_sub`):
the reduced space of $`M` at $`c` is reduced from $`M \times O^-` along the zero level of $`\Psi`.
The Marsden–Weinstein–Meyer reduced space of $`M \times O^-` at zero, and its symplectomorphism with
the reduced space of $`M` at $`c`, are in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Shifting`.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj`: the orbit
  projection $`q_W : W_O \to \mu^{-1}(c) / G_c`, $`(x, g G_c) \mapsto [g^{-1} \cdot x]`.
* {forward}`TauCeti.ShiftingLevel`: the zero level $`\Psi^{-1}(0)` of the shifting map, as a subtype
  of $`M \times G / G_c`.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`: the
  regular-fibre atlas of the zero level $`\Psi^{-1}(0)` of the shifting map.
* {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`:
  the identity of points $`W_O \simeq \Psi^{-1}(0)` as a diffeomorphism of the two atlases.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_orbitFiberProductDiffeomorph)}`orbitFiberProductProj_orbitFiberProductDiffeomorph`:
  $`q_W \circ \Phi = q_Y`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq_orbitFiberProductProj_iff)}`orbitFiberProductProj_eq_orbitFiberProductProj_iff`:
  the fibres of $`q_W` are the $`G`-orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSubmersion_orbitFiberProductProj)}`isSubmersion_orbitFiberProductProj`:
  $`q_W` is a smooth submersion.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub)}`mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub`:
  a two-form $`\eta` on the reduced space satisfies $`\pi^* \eta = i^* \sigma` exactly when
  $`q_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub)}`existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub`:
  the reduced form is the unique symplectic form with
  $`q_W^* \omega_{red} = pr_M^* \sigma - pr_O^* \omega_{KKS}`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isClosed_and_ker_bilinFormAt_sub_eq_ker_mfderiv_orbitFiberProductProj)}`isClosed_and_ker_bilinFormAt_sub_eq_ker_mfderiv_orbitFiberProductProj`:
  the form $`pr_M^* \sigma - pr_O^* \omega_{KKS}` on $`W_O` is closed with null spaces
  $`\ker d q_W`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_comp_symm_eq_sub)}`existsUnique_isSymplectic_mpullback_orbitFiberProductProj_comp_symm_eq_sub`:
  the same identity on the zero level $`\Psi^{-1}(0)` of the shifting map, with its regular-fibre
  atlas.

## References

* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and the shifting theorem).
* E. Meinrenken, _Symplectic geometry_, lecture notes, University of Toronto, 2000,
  Proposition 8.6 (the shifting trick).
* L. Bates, E. Lerman, _Proper group actions and symplectic stratified spaces_, Pacific Journal of
  Mathematics 181 (1997), 201–229, Proposition 11 (the form $`\omega - \mu^* \omega_{KKS}` on
  $`\mu^{-1}(O)`).
-/

public section

noncomputable section

open Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*}

variable (μ c) in
/-- *The zero level of the shifting map*
$`\Psi^{-1}(0) = \{(x, o) \in M \times O \mid \mu(x) - \iota_O(o) = 0\}`, for the shifting map
$`\Psi(x, o) = \mu(x) - \iota_O(o)` of a moment map {lean}`μ` and the orbit map
$`\iota_O [g] = \operatorname{Ad}^*_g c` of the coadjoint orbit $`O = G / G_c`, with both maps read
in a basis {lean}`b` of $`\mathfrak{g}`. For a coadjoint-equivariant moment map and a regular value
{lean}`c`, it is a manifold
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`) diffeomorphic to
the orbit fibre product
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel`).
-/
abbrev ShiftingLevel (b : Basis κ ℝ (GroupLieAlgebra I G)) : Type _ :=
  {p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c //
    (fun i ↦ μ p.1 (b i) - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)) = 0}

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

/-! ### The orbit projection -/

section Proj

variable (h : σ.IsEquivariantMomentMap μ) (b : Basis κ ℝ (GroupLieAlgebra I G))

/-- For a point $`(x, g G_c)` of the orbit fibre product, $`g^{-1} \cdot x` lies in the level
$`\mu^{-1}(c)`. -/
theorem inv_smul_mem_levelSubMulAction (p : OrbitFiberProduct μ c b) {g : G}
    (hg : (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val.2) :
    g⁻¹ • p.val.1 ∈ h.levelSubMulAction c :=
  h.mem_levelSubMulAction.2 ((h.components_eq_orbitMap_iff b).1 (hg ▸ p.property))

variable (c) in
/-- *The orbit projection of the orbit fibre product* $`q_W : W_O \to \mu^{-1}(c) / G_c`,
$`(x, g G_c) \mapsto [g^{-1} \cdot x]`, for any representative $`g`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq`). Composed with
the diffeomorphism $`G \times_{G_c} \mu^{-1}(c) \simeq W_O` it is the projection
$`[g, z] \mapsto [z]`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_orbitFiberProductDiffeomorph`),
and its fibres are the orbits of the diagonal action of {lean}`G`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq_orbitFiberProductProj_iff`).
-/
def orbitFiberProductProj (p : OrbitFiberProduct μ c b) :
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (h.levelSubMulAction c) :=
  Quotient.mk _ ⟨_, h.inv_smul_mem_levelSubMulAction b p (QuotientGroup.out_eq' p.val.2)⟩

/-- *The orbit projection in a representative*: $`q_W (x, g G_c) = [g^{-1} \cdot x]` for every
{lean}`g` representing the second component. -/
theorem orbitFiberProductProj_eq (p : OrbitFiberProduct μ c b) {g : G}
    (hg : (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val.2) :
    h.orbitFiberProductProj c b p =
      Quotient.mk _ ⟨_, h.inv_smul_mem_levelSubMulAction b p hg⟩ := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul _ g
  rw [hg] at hk
  -- `p.2.out = g k`, so `(p.2.out)⁻¹ • x = k⁻¹ • g⁻¹ • x`.
  refine Quotient.sound ⟨k⁻¹, Subtype.ext ?_⟩
  simp [hk, Subgroup.smul_def, mul_smul]

/-- *The orbit projection on an explicit point*: $`q_W (x, g G_c) = [g^{-1} \cdot x]`. -/
@[simp]
theorem orbitFiberProductProj_mk (x : M) (g : G)
    (hp : ((x, (g : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ∈
        {p | (fun i ↦ μ p.1 (b i)) =
          fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)}) :
    h.orbitFiberProductProj c b ⟨(x, g), hp⟩ =
      Quotient.mk _ ⟨g⁻¹ • x, h.inv_smul_mem_levelSubMulAction b ⟨(x, g), hp⟩ rfl⟩ :=
  h.orbitFiberProductProj_eq b _ rfl

/-- The orbit projection is surjective: $`q_W (z, G_c) = [z]` for $`z` in the level. -/
theorem orbitFiberProductProj_surjective : Surjective (h.orbitFiberProductProj c b) := by
  rintro ⟨z⟩
  refine ⟨⟨((z : M), ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)),
    (h.components_eq_orbitMap_iff b).2 (by simpa using h.mem_levelSubMulAction.1 z.property)⟩, ?_⟩
  rw [h.orbitFiberProductProj_eq b _ rfl]
  exact congrArg _ (Subtype.ext (by simp))

/-- *The fibres of the orbit projection are the {lean}`G`-orbits.* Two points of the orbit fibre
product have the same image in $`\mu^{-1}(c) / G_c` exactly when they lie in the same orbit of the
diagonal action $`k \cdot (x, o) = (k \cdot x, k \cdot o)` of {lean}`G` on $`M \times G / G_c`. -/
theorem orbitFiberProductProj_eq_orbitFiberProductProj_iff {p p' : OrbitFiberProduct μ c b} :
    h.orbitFiberProductProj c b p = h.orbitFiberProductProj c b p' ↔
      ∃ k : G, k • p.val = p'.val := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.val.2
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective p'.val.2
  rw [h.orbitFiberProductProj_eq b p hg, h.orbitFiberProductProj_eq b p' hg']
  constructor
  · intro hq
    -- `k • g'⁻¹ • x' = g⁻¹ • x` for some `k ∈ G_c`, so `g' k⁻¹ g⁻¹` moves `(x, g G_c)` to
    -- `(x', g' G_c)`.
    obtain ⟨k, hk⟩ := Quotient.exact hq
    have hk' : (k : G) • g'⁻¹ • p'.val.1 = g⁻¹ • p.val.1 := congrArg Subtype.val hk
    refine ⟨g' * (k : G)⁻¹ * g⁻¹, Prod.ext ?_ ?_⟩
    · simp [mul_smul, ← hk']
    · simp [← hg, ← hg', mul_assoc]
  · rintro ⟨k, hk⟩
    -- `k g G_c = g' G_c`, so `g' = k g h` for some `h ∈ G_c`, and `g'⁻¹ • x' = h⁻¹ • g⁻¹ • x`.
    have hx : k • p.val.1 = p'.val.1 := congrArg Prod.fst hk
    have ho : k • p.val.2 = p'.val.2 := congrArg Prod.snd hk
    rw [← hg, ← hg', MulAction.Quotient.smul_mk, QuotientGroup.eq] at ho
    refine Quotient.sound ⟨⟨_, ho⟩, Subtype.ext ?_⟩
    simp [Subgroup.smul_def, ← hx, mul_smul]

end Proj

/-! ### Comparison with the balanced product -/

section BalancedProduct

variable [Fintype κ] [I.Boundaryless] [I'.Boundaryless] [T2Space M]
  (h : σ.IsEquivariantMomentMap μ) {n : ℕ}
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  (b : Basis κ ℝ (GroupLieAlgebra I G))

/-- The diffeomorphism $`\Phi : G \times_{G_c} \mu^{-1}(c) \simeq W_O` is
$`[g, z] \mapsto (g \cdot z, g G_c)` on every point, read as the map
{name}`TauCeti.BalancedProduct.liftProjRightTranslation` into $`M \times G / G_c`. -/
theorem coe_orbitFiberProductDiffeomorph
    (y : BalancedProduct ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c).RightTranslation
      (h.levelSubMulAction c)) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (M := G) (I'' := I)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    letI := BalancedProduct.rightTranslationChartedSpace
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) I
      𝓘(ℝ, Fin n → ℝ) F
    letI := h.orbitFiberProductChartedSpace c hreg b
    (h.orbitFiberProductDiffeomorph hreg hn d b y :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) =
      BalancedProduct.liftProjRightTranslation (h.levelSubMulActionSubtype c) y := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (M := G) (I'' := I)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  let _ := h.orbitFiberProductChartedSpace c hreg b
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g z =>
    rw [h.coe_orbitFiberProductDiffeomorph_mk, BalancedProduct.liftProjRightTranslation_mk,
      coe_levelSubMulActionSubtype]

/-- *$`q_W \circ \Phi = q_Y`.* The orbit projection of the orbit fibre product, composed with the
diffeomorphism $`\Phi : G \times_{G_c} \mu^{-1}(c) \simeq W_O`, is the projection
$`[g, z] \mapsto [z]` of the balanced product onto $`\mu^{-1}(c) / G_c`. -/
@[simp]
theorem orbitFiberProductProj_orbitFiberProductDiffeomorph
    (y : BalancedProduct ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c).RightTranslation
      (h.levelSubMulAction c)) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.contMDiffSMul (M := G) (I'' := I)
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    letI := BalancedProduct.rightTranslationChartedSpace
      ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) I
      𝓘(ℝ, Fin n → ℝ) F
    letI := h.orbitFiberProductChartedSpace c hreg b
    h.orbitFiberProductProj c b (h.orbitFiberProductDiffeomorph hreg hn d b y) =
      BalancedProduct.orbitProj y := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (M := G) (I'' := I)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  let _ := h.orbitFiberProductChartedSpace c hreg b
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g z =>
    have hΦ := h.coe_orbitFiberProductDiffeomorph_mk hreg hn d b g z
    rw [h.orbitFiberProductProj_eq b _ (g := g) (by rw [hΦ]), BalancedProduct.orbitProj_mk]
    exact congrArg _ (Subtype.ext (by simp [hΦ]))

end BalancedProduct

/-! ### The reduced form on the orbit fibre product -/

section Reduced

variable [Fintype κ] [I.Boundaryless] [I'.Boundaryless] [ProperSMul G M]
  (h : σ.IsEquivariantMomentMap μ) {n : ℕ}
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)
  (b : Basis κ ℝ (GroupLieAlgebra I G))

/-- *The orbit projection of the orbit fibre product is a smooth submersion*
$`q_W : W_O \to \mu^{-1}(c) / G_c`, for the transverse fibre-product atlas of $`W_O` and the atlas
of the quotient manifold theorem on the reduced space, when {lean}`G` acts properly and $`G_c` acts
freely on the regular level $`\mu^{-1}(c)`. -/
theorem isSubmersion_orbitFiberProductProj :
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    IsSubmersion 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ
        (Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)
      𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ (h.orbitFiberProductProj c b) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (M := G) (I'' := I)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let _ := BalancedProduct.rightTranslationChartedSpace
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) I
    𝓘(ℝ, Fin n → ℝ) F
  have := BalancedProduct.isManifold_rightTranslation
    (K := (Lie.coadjointRepresentation ℝ I G).stabilizer c) (Z := h.levelSubMulAction c)
    (I := I) (IZ := 𝓘(ℝ, Fin n → ℝ)) (F := F)
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  have hq := BalancedProduct.isSubmersion_orbitProj_rightTranslation (I := I) (F := F)
    (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d)
  -- `q_W = q_Y ∘ Φ⁻¹`, and a submersion precomposed with a diffeomorphism is a submersion.
  set Φ := h.orbitFiberProductDiffeomorph hreg hn d b
  have hqΦ : h.orbitFiberProductProj c b = BalancedProduct.orbitProj ∘ Φ.symm :=
    funext fun p ↦ by
      rw [Function.comp_apply,
        ← h.orbitFiberProductProj_orbitFiberProductDiffeomorph hreg hn d b (Φ.symm p),
        Φ.apply_symm_apply]
  rw [hqΦ]
  exact hq.comp_diffeomorph Φ.symm (by simp)

/-- *Reduced forms read on the orbit fibre product.* With the hypotheses of the
Marsden–Weinstein–Meyer theorem, and for an action of {lean}`G` preserving {lean}`σ`, a two-form
{lean}`η` on the reduced space $`\mu^{-1}(c) / G_c` is a reduced form, $`\pi^* \eta = i^* \sigma`
for the orbit projection $`\pi` and the inclusion $`i` of the level, exactly when

$`q_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}`

on the orbit fibre product $`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`, for the
orbit projection $`q_W (x, g G_c) = [g^{-1} \cdot x]` and the two projections $`pr_M (x, o) = x` and
$`pr_O (x, o) = o`. Neither closedness nor nondegeneracy of {lean}`σ` or {lean}`η` is needed. -/
theorem mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (η : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c))) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := h.isManifold_levelSubMulAction hreg hn
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ ↔
      SmoothForm.mpullback (h.orbitFiberProductProj c b)
          (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff η =
        SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
            (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
          SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
            (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
            c.coadjointOrbitForm := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.contMDiffSMul (M := G) (I'' := I)
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let _ := BalancedProduct.rightTranslationChartedSpace
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) I
    𝓘(ℝ, Fin n → ℝ) F
  have := BalancedProduct.isManifold_rightTranslation
    (K := (Lie.coadjointRepresentation ℝ I G).stabilizer c) (Z := h.levelSubMulAction c)
    (I := I) (IZ := 𝓘(ℝ, Fin n → ℝ)) (F := F)
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  set Φ := h.orbitFiberProductDiffeomorph hreg hn d b
  -- Pulled back along `Φ`, `q_W`, `pr_M` and `pr_O` become `q_Y`, `i_Y` and `pr_Y`.
  have hq : h.orbitFiberProductProj c b ∘ Φ = BalancedProduct.orbitProj :=
    funext (h.orbitFiberProductProj_orbitFiberProductDiffeomorph hreg hn d b)
  have hM : (fun p : OrbitFiberProduct μ c b ↦ p.val.1) ∘ Φ =
      BalancedProduct.liftRightTranslation (h.levelSubMulActionSubtype c) :=
    funext fun y ↦ by
      rw [Function.comp_apply, h.coe_orbitFiberProductDiffeomorph hreg hn d b y,
        BalancedProduct.fst_liftProjRightTranslation]
  have hO : (fun p : OrbitFiberProduct μ c b ↦ p.val.2) ∘ Φ =
      BalancedProduct.proj (h.levelSubMulAction c) Subgroup.RightTranslation.quotientMk_smul :=
    funext fun y ↦ by
      rw [Function.comp_apply, h.coe_orbitFiberProductDiffeomorph hreg hn d b y,
        BalancedProduct.snd_liftProjRightTranslation]
  -- Pullback along the diffeomorphism `Φ` is injective, so the identity on `W_O` is the
  -- orbit-reduction identity on the balanced product.
  have hΦ := SmoothForm.mpullback_injective_of_rightInverse (F := ℝ) (k := 2) Φ.contMDiff
    Φ.symm.contMDiff Φ.apply_symm_apply
  have key := h.toIsMomentMap.mpullback_quotientMk_eq_iff_mpullback_orbitProj_eq_sub (F := F)
    (ι := h.levelSubMulActionSubtype c) hG (h.contMDiff_levelSubMulActionSubtype hreg hn)
    (fun z ↦ by simpa using h.mem_levelSubMulAction.1 z.property)
    (fun _ ↦ h.momentCocycle_eq_zero _)
    (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η
  simp only [coe_levelSubMulActionSubtype] at key
  refine key.trans ?_
  rw [← hΦ.eq_iff, map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  simp only [hq, hM, hO]

/-- *The Marsden–Weinstein–Meyer reduced form on the orbit fibre product.* Let a Lie group {lean}`G`
act smoothly and properly by symplectomorphisms on a symplectic manifold $`(M, \sigma)`, with
coadjoint-equivariant moment map {lean}`μ`, let {lean}`c` be a regular value of {lean}`μ`, and let
the coadjoint stabilizer $`G_c`, with the Lie group structure {lean}`d`, act freely on the level
$`\mu^{-1}(c)`. Then the reduced space $`Q = \mu^{-1}(c) / G_c` carries a unique symplectic form
$`\omega_{red}` with

$`q_W^* \omega_{red} = pr_M^* \sigma - pr_O^* \omega_{KKS}`

on the orbit fibre product $`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`, for the
orbit projection $`q_W (x, g G_c) = [g^{-1} \cdot x]` and the two projections $`pr_M (x, o) = x` and
$`pr_O (x, o) = o`, with the Kirillov–Kostant–Souriau form $`\omega_{KKS}` on $`O = G / G_c`. It is
the reduced form $`\pi^* \omega_{red} = i^* \sigma` of
{name}`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`. -/
theorem existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∃! η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback (h.orbitFiberProductProj c b)
            (h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff η =
          SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
              (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
            SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
              (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
              c.coadjointOrbitForm := by
  let _ := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  exact (existsUnique_congr fun η ↦ and_congr_right fun _ ↦
    h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg hn d b hG η).1
      (h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg hn d hσ hG)

/-- *The null foliation of $`pr_M^* \sigma - pr_O^* \omega_{KKS}` on the orbit fibre product.* With
the hypotheses of the Marsden–Weinstein–Meyer theorem, the two-form
$`pr_M^* \sigma - pr_O^* \omega_{KKS}` on
$`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}` is closed, and its null space at each
point is the kernel of the differential of the orbit projection $`q_W : W_O \to \mu^{-1}(c) / G_c`.
So the null distribution of this form is $`\ker d q_W`, the tangent distribution to the fibres of
$`q_W`, which are the {lean}`G`-orbits of $`W_O`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj_eq_orbitFiberProductProj_iff`).
-/
theorem isClosed_and_ker_bilinFormAt_sub_eq_ker_mfderiv_orbitFiberProductProj
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
          (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
        SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
          (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
          c.coadjointOrbitForm).IsClosed ∧
      ∀ p, LinearMap.ker ((SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
          (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
        SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
          (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
          c.coadjointOrbitForm).bilinFormAt p) =
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ
            (Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
              finrank ℝ (κ → ℝ)) → ℝ)
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (h.orbitFiberProductProj c b) p).ker := by
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hq := h.isSubmersion_orbitFiberProductProj hreg hn d b
  -- A symplectic form on the base of a surjective submersion pulls back to a closed form whose
  -- null spaces are the vertical directions.
  obtain ⟨η, ⟨hη, hηq⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub hreg hn d b hσ hG
  exact (isSymplectic_iff_of_mpullback_eq hq.contMDiff (h.orbitFiberProductProj_surjective b)
    (hq.surjective_mfderiv (by simp)) hηq).1 hη

end Reduced

/-! ### The zero level of the shifting map -/

section ShiftingLevel

variable [Fintype κ] [I.Boundaryless] [I'.Boundaryless]
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (b : Basis κ ℝ (GroupLieAlgebra I G))

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
include hreg in
/-- *Zero is a regular value of the shifting map along the coadjoint orbit*
$`\Psi(x, o) = \mu(x) - \iota_O(o)` on $`M \times G / G_c`, read in the basis {lean}`b`, when
{lean}`c` is a regular value of the coadjoint-equivariant moment map {lean}`μ`. -/
theorem isRegularValue_sub_orbitMap :
    IsRegularValue (I'.prod
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
      𝓘(ℝ, κ → ℝ)
      (fun p : M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
        fun i ↦ μ p.1 (b i) - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)) 0 :=
  h.isRegularValue_sub hreg b
    (fun o ↦ (c.contMDiff_orbitMap_coadjointRepresentation_components b o).mdifferentiableAt
      (by simp))
    fun o ↦ ⟨o.out, by rw [← Representation.orbitMap_mk, QuotientGroup.out_eq']⟩

variable (c) in
/-- *The regular-fibre atlas on the zero level of the shifting map*
$`\Psi(x, o) = \mu(x) - \iota_O(o)` on $`M \times G / G_c`, read in the basis {lean}`b`: the atlas
{name}`TauCeti.regularFiberChartedSpace` of the regular value zero
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isRegularValue_sub_orbitMap`). -/
@[instance_reducible]
def shiftingLevelChartedSpace :
    ChartedSpace (Fin (finrank ℝ
        (E' × Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)
      (ShiftingLevel μ c b) :=
  regularFiberChartedSpace (by simp)
    (h.toIsMomentMap.contMDiff_sub b (c.contMDiff_orbitMap_coadjointRepresentation_components b))
    BoundarylessManifold.isInteriorPoint (h.isRegularValue_sub_orbitMap hreg b)

/-- *The zero level of the shifting map is a smooth manifold*, for the atlas
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`. -/
theorem isManifold_shiftingLevel :
    letI := h.shiftingLevelChartedSpace c hreg b
    IsManifold 𝓘(ℝ, Fin (finrank ℝ
        (E' × Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ) ∞
      (ShiftingLevel μ c b) :=
  isManifold_regularFiber (by simp)
    (h.toIsMomentMap.contMDiff_sub b (c.contMDiff_orbitMap_coadjointRepresentation_components b))
    BoundarylessManifold.isInteriorPoint (h.isRegularValue_sub_orbitMap hreg b)

/-- *The zero level of the shifting map is an embedded submanifold* of $`M \times G / G_c`: for the
atlas {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`, its inclusion
is a smooth embedding. -/
theorem isSmoothEmbedding_coe_shiftingLevel :
    letI := h.shiftingLevelChartedSpace c hreg b
    IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ
        (E' × Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)
      (I'.prod
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)))
      ∞ (Subtype.val : ShiftingLevel μ c b →
          M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) :=
  isSmoothEmbedding_coe_regularFiber (by simp)
    (h.toIsMomentMap.contMDiff_sub b (c.contMDiff_orbitMap_coadjointRepresentation_components b))
    BoundarylessManifold.isInteriorPoint (h.isRegularValue_sub_orbitMap hreg b)

/-- *The orbit fibre product is the zero level of the shifting map.* The pairs $`(x, o)` of
$`M \times G / G_c` with $`\mu(x) = \iota_O(o)` are the zeros of the shifting map
$`\Psi(x, o) = \mu(x) - \iota_O(o)`, and the identity of these points is a diffeomorphism from the
transverse fibre-product atlas of $`W_O`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductChartedSpace`) to the
regular-fibre atlas of $`\Psi^{-1}(0)`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.shiftingLevelChartedSpace`), both maps being
read in the basis {lean}`b`. -/
def orbitFiberProductDiffeomorphShiftingLevel :
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.shiftingLevelChartedSpace c hreg b
    OrbitFiberProduct μ c b ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ
        (Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ
        (E' × Subgroup.QuotientModelSpace I ((Lie.coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ)⟯
      (ShiftingLevel μ c b) :=
  letI := h.orbitFiberProductChartedSpace c hreg b
  letI := h.shiftingLevelChartedSpace c hreg b
  -- Both atlases make the inclusion into `M × G ⧸ G_c` a smooth embedding, so the identity of
  -- `M × G ⧸ G_c` restricts to a diffeomorphism between them.
  (Diffeomorph.refl _ (M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∞).subtypeOfIsSmoothEmbedding
    (s := {p | (fun i ↦ μ p.1 (b i)) =
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)})
    (t := {p | (fun i ↦ μ p.1 (b i) - (Lie.coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)) =
      0})
    (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b)
    (h.isSmoothEmbedding_coe_shiftingLevel hreg b) fun _ ↦ by simp [funext_iff, sub_eq_zero]

/-- The identification of the orbit fibre product with the zero level of the shifting map is the
identity on points. -/
@[simp]
theorem coe_orbitFiberProductDiffeomorphShiftingLevel (p : OrbitFiberProduct μ c b) :
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.shiftingLevelChartedSpace c hreg b
    (h.orbitFiberProductDiffeomorphShiftingLevel hreg b p :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = p.val := by
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe ..

/-- The inverse identification of the zero level of the shifting map with the orbit fibre product
is the identity on points. -/
@[simp]
theorem coe_orbitFiberProductDiffeomorphShiftingLevel_symm
    (q : ShiftingLevel μ c b) :
    letI := h.orbitFiberProductChartedSpace c hreg b
    letI := h.shiftingLevelChartedSpace c hreg b
    (((h.orbitFiberProductDiffeomorphShiftingLevel hreg b).symm q : OrbitFiberProduct μ c b) :
        M × G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) = q.val := by
  let _ := h.orbitFiberProductChartedSpace c hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  exact Diffeomorph.subtypeOfIsSmoothEmbedding_symm_apply_coe ..

variable [ProperSMul G M]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] {n : ℕ}
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-- *The reduced form on the zero level of the shifting map.* With the hypotheses of the
Marsden–Weinstein–Meyer theorem, give the zero level $`\Psi^{-1}(0)` of the shifting map
$`\Psi(x, o) = \mu(x) - \iota_O(o)` on $`M \times O`, $`O = G / G_c`, its regular-fibre atlas, and
let $`q_O : \Psi^{-1}(0) \to \mu^{-1}(c) / G_c`, $`(x, g G_c) \mapsto [g^{-1} \cdot x]`, be the
orbit projection {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductProj` read
through the identification
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductDiffeomorphShiftingLevel` of
$`\Psi^{-1}(0)` with the orbit fibre product. Then the reduced space carries a unique symplectic
form $`\omega_{red}` with

$`q_O^* \omega_{red} = pr_M^* \sigma - pr_O^* \omega_{KKS}`

on $`\Psi^{-1}(0)`, for the two projections $`pr_M (x, o) = x` and $`pr_O (x, o) = o`. This is the
form of $`M \times O^-`, with the reversed Kirillov–Kostant–Souriau form, restricted to the zero
level of its moment map $`\Psi`: the shifting construction. -/
theorem existsUnique_isSymplectic_mpullback_orbitFiberProductProj_comp_symm_eq_sub
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.shiftingLevelChartedSpace c hreg b
    haveI := h.isManifold_shiftingLevel hreg b
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∃! η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback
            (h.orbitFiberProductProj c b ∘
              (h.orbitFiberProductDiffeomorphShiftingLevel hreg b).symm)
            ((h.isSubmersion_orbitFiberProductProj hreg hn d b).contMDiff.comp
              (h.orbitFiberProductDiffeomorphShiftingLevel hreg b).symm.contMDiff) η =
          SmoothForm.mpullback
              (fun p : ShiftingLevel μ c b ↦ p.val.1)
              (contMDiff_fst.comp (h.isSmoothEmbedding_coe_shiftingLevel hreg b).contMDiff)
              σ -
            SmoothForm.mpullback
              (fun p : ShiftingLevel μ c b ↦ p.val.2)
              (contMDiff_snd.comp (h.isSmoothEmbedding_coe_shiftingLevel hreg b).contMDiff)
              c.coadjointOrbitForm := by
  let _ := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let _ := h.shiftingLevelChartedSpace c hreg b
  have := h.isManifold_shiftingLevel hreg b
  let _ := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  set e := h.orbitFiberProductDiffeomorphShiftingLevel hreg b
  -- Pulled back along `e`, the three maps become `q_W`, `pr_M` and `pr_O` on the orbit fibre
  -- product, and pullback along the diffeomorphism `e` is injective.
  have he := SmoothForm.mpullback_injective_of_rightInverse (F := ℝ) (k := 2) e.contMDiff
    e.symm.contMDiff e.apply_symm_apply
  refine (existsUnique_congr fun η ↦ and_congr_right fun _ ↦ ?_).1
    (h.existsUnique_isSymplectic_mpullback_orbitFiberProductProj_eq_sub hreg hn d b hσ hG)
  rw [← he.eq_iff, map_sub, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  have hq : (h.orbitFiberProductProj c b ∘ e.symm) ∘ e = h.orbitFiberProductProj c b :=
    funext fun p ↦ by simp
  have hM : (fun p : ShiftingLevel μ c b ↦ p.val.1) ∘ e = fun p ↦ p.val.1 :=
    funext fun p ↦ congrArg Prod.fst (h.coe_orbitFiberProductDiffeomorphShiftingLevel hreg b p)
  have hO : (fun p : ShiftingLevel μ c b ↦ p.val.2) ∘ e = fun p ↦ p.val.2 :=
    funext fun p ↦ congrArg Prod.snd (h.coe_orbitFiberProductDiffeomorphShiftingLevel hreg b p)
  simp only [hq, hM, hO]

end ShiftingLevel

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
