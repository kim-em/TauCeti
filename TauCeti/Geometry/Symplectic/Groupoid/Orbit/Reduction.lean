/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.Orbit.FiberProduct
public import TauCeti.Geometry.Symplectic.Groupoid.Reduction
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Groupoid reduction and orbit reduction

Let a Lie group $`G` act smoothly and properly by symplectomorphisms on a symplectic manifold
$`(M, \sigma)`, with coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, let $`c` be a
regular value of $`\mu`, and let the coadjoint stabilizer $`G_c` act freely on the level
$`\mu^{-1}(c)`. Let $`O = G / G_c` be the coadjoint orbit of $`c`, with orbit map
$`\iota_O([g]) = \operatorname{Ad}^*_g c`. There are three reduced spaces:

* the reduced space $`Z_c / \Gamma_c` of the action of the cotangent groupoid
  $`T^*G \rightrightarrows \mathfrak{g}^*` at $`c`, the orbit space of its isotropy group
  $`\Gamma_c` acting on the fibre $`Z_c` of the anchor over $`c`
  ({name}`TauCeti.GroupoidAction.IsotropyQuotient`), with the reduced form
  {name}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm` descended from the restriction of
  $`\sigma` to the fibre;
* the Marsden–Weinstein–Meyer reduced space $`\mu^{-1}(c) / G_c`, with the form $`\omega_{red}`
  descended from the restriction of $`\sigma` to the level;
* the orbit-reduced space $`W_O / G`, the quotient by the diagonal action of $`G` of the orbit fibre
  product $`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`
  ({name}`TauCeti.OrbitFiberProduct`), which parametrizes $`\mu^{-1}(O)`, with the form $`\eta` such
  that $`\pi_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}`.

The groupoid reduced space is diffeomorphic to the other two, and the diffeomorphisms match the
reduced forms. Through the diffeomorphism $`\Phi : Z_c / \Gamma_c \simeq \mu^{-1}(c) / G_c`,
$`[x] \mapsto [x]`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`),
the groupoid reduced form is the Marsden–Weinstein–Meyer form
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff)}`mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). This file composes $`\Phi`
with the inverse of the diffeomorphism $`e : W_O / G \simeq \mu^{-1}(c) / G_c`,
$`e [(x, g G_c)] = [g^{-1} \cdot x]`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientDiffeomorph`), to
obtain

$`\Psi : Z_c / \Gamma_c \simeq W_O / G`, $`\Psi [x] = [(x, G_c)]`

({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitFiberProductQuotient)}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient`),
and proves that it matches the reduced forms: a two-form $`\eta` on $`W_O / G` satisfies
$`\pi_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}` exactly when $`\Psi^* \eta` is the groupoid
reduced form
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff)}`mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff`).
All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. So
reduction by the isotropy of the cotangent groupoid at the point $`c` of the orbit recovers the
reduction of $`\mu^{-1}(O)` by all of $`G`, $`\mu^{-1}(O) / G \cong \mu^{-1}(c) / G_c`, with
diffeomorphisms that match the reduced forms.

As a map, $`\Psi` is induced by the restriction $`G \ltimes O \to T^*G` of the cotangent groupoid to
the orbit ({name}`TauCeti.CotangentGroupoid.orbitFunctor`): it is inverse to the bijection
$`W_O / G \simeq Z_c / \Gamma_c` that identifies $`W_O / G` with the isotropy quotient at $`G_c` of
the action of $`G \ltimes O` on $`W_O` along $`(x, o) \mapsto o`, and that isotropy quotient with
the isotropy quotient of the action of $`T\cdot G` on $`M` at $`c`
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient)}`coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`,
with the bijection
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`).

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitFiberProductQuotient)}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient`:
  the diffeomorphism $`Z_c / \Gamma_c \simeq W_O / G`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk)}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitFiberProductQuotient_symm_mk)}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient_symm_mk`:
  the formulas $`\Psi [x] = [(x, G_c)]` and $`\Psi^{-1} [(x, g G_c)] = [g^{-1} \cdot x]`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff)}`mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff`:
  $`\Psi` matches the orbit-reduced forms with the groupoid reduced form.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient)}`coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`:
  $`\Psi` is the map of orbit spaces induced by the action of $`G \ltimes O = (T\cdot G)|_O` on
  $`W_O`.

## References

* K. Mikami and A. Weinstein, _Moments and reduction for symplectic groupoids_, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* J.-P. Ortega, T. S. Ratiu, _Momentum Maps and Hamiltonian Reduction_, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (orbit reduction and its equivalence with point reduction).
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Lie.isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*} [Fintype κ]
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (b : Basis κ ℝ (GroupLieAlgebra I G))

/-- *The groupoid reduced space is the orbit-reduced space.* With the hypotheses of the
Marsden–Weinstein–Meyer theorem, the reduced space $`Z_c / \Gamma_c` of the cotangent groupoid
action at {lean}`c` is diffeomorphic to the quotient $`W_O / G` of the orbit fibre product
$`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`, which parametrizes $`\mu^{-1}(O)` for
the coadjoint orbit $`O` of {lean}`c`, by $`[x] \mapsto [(x, G_c)]`
({forward}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk`, in the namespace
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). It is the composite of the diffeomorphisms of
both spaces with the Marsden–Weinstein–Meyer reduced space $`\mu^{-1}(c) / G_c`, which is built here
with the closed-subgroup Lie group structure on $`G_c`
({name}`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`). -/
def isotropyQuotientDiffeomorphOrbitFiberProductQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
      (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c) ≃ₘ⟮
      𝓘(ℝ, ProperSMul.QuotientModelSpace
          (Fin (finrank ℝ (Fin (finrank ℝ (E × CoadjointModule I G) -
            finrank ℝ (CoadjointModule I G)) → ℝ) -
              IsLieGroupoid.anchorRank 𝓘(ℝ, CoadjointModule I G)
                (I.prod 𝓘(ℝ, CoadjointModule I G)) (CotangentGroupoid.objOf I G c)) → ℝ)
          (Fin (finrank ℝ E' - finrank ℝ (CoadjointModule I G)) → ℝ)),
      𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin (finrank ℝ E' + finrank ℝ
        (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer c)) -
          finrank ℝ (κ → ℝ)) → ℝ))⟯
      MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b) :=
  haveI : T2Space G := I.t2Space_of_lieGroup ∞
  letI := h.isotropyQuotientChartedSpace hreg
  letI := h.orbitRelQuotientChartedSpace c hreg rfl
    (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))
  letI := h.orbitFiberProductMulAction c b
  letI := h.orbitFiberProductQuotientChartedSpace c hreg b
  (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl
      (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))).trans
    (h.orbitFiberProductQuotientDiffeomorph hreg b rfl
      (EmbeddedLieSubgroupData.ofIsClosed (isClosed_stabilizer_coadjointRepresentation I c))).symm

/-- *The formula for the diffeomorphism $`Z_c / \Gamma_c \simeq W_O / G`*: it sends the orbit of a
point {lean}`x` of the fibre under the isotropy group to the orbit of $`(x, G_c)` under {lean}`G`.
-/
@[simp]
theorem isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c}) :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b (Quotient.mk'' x) =
      Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b))
        ⟨((x : M), ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)),
          (h.components_eq_orbitMap_iff b).2 (by
            simpa using (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 x.property)⟩ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient, Diffeomorph.coe_trans,
    Function.comp_apply, isotropyQuotientDiffeomorphOrbitRelQuotient_mk,
    orbitFiberProductQuotientDiffeomorph_symm_mk]

/-- *The formula for the inverse diffeomorphism $`W_O / G \simeq Z_c / \Gamma_c`*: it sends the
orbit of $`(x, g G_c)` under {lean}`G` to the orbit of $`g^{-1} \cdot x`, a point of the fibre over
{lean}`c`, under the isotropy group. -/
theorem isotropyQuotientDiffeomorphOrbitFiberProductQuotient_symm_mk (x : M) (g : G)
    (hp : ((x, (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)) :
      M × G ⧸ (coadjointRepresentation ℝ I G).stabilizer c) ∈
        {p | (fun i ↦ μ p.1 (b i)) =
          fun i ↦ (coadjointRepresentation ℝ I G).orbitMap c p.2 (b i)}) :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).symm
        (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)) ⟨(x, g), hp⟩) =
      Quotient.mk'' ⟨g⁻¹ • x, (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
        (h.mem_levelSubMulAction.1 (h.inv_smul_mem_levelSubMulAction b ⟨(x, g), hp⟩ rfl))⟩ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient, Diffeomorph.symm_trans',
    Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_symm,
    orbitFiberProductQuotientDiffeomorph_mk, isotropyQuotientDiffeomorphOrbitRelQuotient_symm_mk]

/-- *The groupoid reduction diffeomorphism comes from the restricted groupoid.* As a map, the
diffeomorphism $`\Psi : Z_c / \Gamma_c \simeq W_O / G`, $`[x] \mapsto [(x, G_c)]`, is the inverse of
the bijection $`W_O / G \simeq Z_c / \Gamma_c` at the base point $`G_c` of the orbit
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`),
the composite of the identification of $`W_O / G` with the isotropy quotient at $`G_c` of the action
of $`G \ltimes O` on $`W_O` and of the identification of that isotropy quotient with the isotropy
quotient of the cotangent groupoid action at {lean}`c`, through the restriction
$`G \ltimes O \to T^*G`. -/
theorem coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient :
    letI := h.isotropyQuotientChartedSpace hreg
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    ⇑(h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b) =
      ⇑(h.orbitFiberProductQuotientEquivIsotropyQuotient b
        ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
        (by rw [Representation.orbitMap_mk, map_one, one_apply_eq_self])).symm := by
  let := h.isotropyQuotientChartedSpace hreg
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  funext q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  rw [isotropyQuotientDiffeomorphOrbitFiberProductQuotient_mk, Equiv.eq_symm_apply]
  exact h.orbitFiberProductQuotientEquivIsotropyQuotient_mk b _ _ x

/-- *The groupoid reduced form is the orbit-reduced form.* Let {lean}`G` act properly, by maps
preserving {lean}`σ`, with equivariant moment map {lean}`μ`, let {lean}`c` be a regular value of
{lean}`μ`, and let $`G_c` act freely on the level $`\mu^{-1}(c)`. A two-form {lean}`η` on the
quotient $`W_O / G` of the orbit fibre product satisfies

$`\pi_W^* \eta = pr_M^* \sigma - pr_O^* \omega_{KKS}`

on $`W_O`, for the quotient map $`\pi_W`, the projections $`pr_M (x, o) = x` and $`pr_O (x, o) = o`
and the Kirillov–Kostant–Souriau form $`\omega_{KKS}` on $`O`, exactly when the diffeomorphism
$`\Psi : Z_c / \Gamma_c \simeq W_O / G`
({name}`isotropyQuotientDiffeomorphOrbitFiberProductQuotient`, in the namespace
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) pulls it back to the reduced form of the
cotangent groupoid action ({name}`TauCeti.SmoothTwoForm.IsMultiplicativeAction.reducedForm`). So
$`\Psi` pulls the orbit-reduced form back to the groupoid reduced form. -/
theorem mpullback_isotropyQuotientDiffeomorphOrbitFiberProductQuotient_eq_reducedForm_iff
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (η : letI := h.orbitFiberProductMulAction c b
      letI := h.orbitFiberProductQuotientChartedSpace c hreg b
      haveI := h.isManifold_orbitFiberProductQuotient hreg b
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace E (Fin (finrank ℝ E' + finrank ℝ
          (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer c)) -
            finrank ℝ (κ → ℝ)) → ℝ))
        (MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b))) :
    letI := h.isotropyQuotientChartedSpace hreg
    haveI := h.isManifold_isotropyQuotient hreg
    letI := h.orbitFiberProductChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProduct hreg b
    letI := h.orbitFiberProductMulAction c b
    letI := h.orbitFiberProductQuotientChartedSpace c hreg b
    haveI := h.isManifold_orbitFiberProductQuotient hreg b
    haveI := h.isLieGroupoidAction
    haveI := h.properSMul_isotropy (c := c)
    haveI := h.isCancelSMul_isotropy (c := c)
    SmoothForm.mpullback _
        (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).contMDiff η =
        (h.isMultiplicativeAction hG).reducedForm (h.isRegularValue_anchor hreg) ↔
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)))
          (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff η =
        SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.1)
            (contMDiff_fst.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff) σ -
          SmoothForm.mpullback (fun p : OrbitFiberProduct μ c b ↦ p.val.2)
            (contMDiff_snd.comp (h.isSmoothEmbedding_coe_orbitFiberProduct hreg b).contMDiff)
            c.coadjointOrbitForm := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let d :=
    EmbeddedLieSubgroupData.ofIsClosed (I := I) (isClosed_stabilizer_coadjointRepresentation I c)
  let := h.isotropyQuotientChartedSpace hreg
  have := h.isManifold_isotropyQuotient hreg
  let := h.orbitRelQuotientChartedSpace c hreg rfl d
  have := h.isManifold_orbitRelQuotient hreg rfl d
  let := h.orbitFiberProductChartedSpace c hreg b
  have := h.isManifold_orbitFiberProduct hreg b
  let := h.orbitFiberProductMulAction c b
  let := h.orbitFiberProductQuotientChartedSpace c hreg b
  have := h.isManifold_orbitFiberProductQuotient hreg b
  set e := h.orbitFiberProductQuotientDiffeomorph hreg b rfl d
  -- `Ψ = e⁻¹ ∘ Φ`, so `Ψ^* η = Φ^* (e⁻¹)^* η`, and `(e⁻¹)^* η` is compared with the
  -- Marsden–Weinstein–Meyer form on `μ⁻¹(c) / G_c`, read on `W_O` through `q_W = e ∘ π_W`.
  have he : ⇑e ∘ Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b)) =
      h.orbitFiberProductProj c b :=
    funext (h.orbitFiberProductQuotientDiffeomorph_quotientMk hreg b rfl d)
  have hΨ : SmoothForm.mpullback _
      (h.isotropyQuotientDiffeomorphOrbitFiberProductQuotient hreg b).contMDiff η =
      SmoothForm.mpullback _ (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl d).contMDiff
        (SmoothForm.mpullback _ e.symm.contMDiff η) :=
    SmoothForm.mpullback_trans (h.isotropyQuotientDiffeomorphOrbitRelQuotient hreg rfl d) e.symm η
  have hπ := (h.isSubmersion_quotientMk_orbitFiberProduct hreg b).contMDiff
  have hq : SmoothForm.mpullback (h.orbitFiberProductProj c b)
      (h.isSubmersion_orbitFiberProductProj hreg rfl d b).contMDiff
      (SmoothForm.mpullback _ e.symm.contMDiff η) =
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G (OrbitFiberProduct μ c b))) hπ η := by
    rw [SmoothForm.mpullback_congr _ (e.contMDiff.comp hπ) he.symm,
      ← SmoothForm.mpullback_mpullback _ _ hπ e.contMDiff, SmoothForm.mpullback_mpullback_symm]
  rw [hΨ, h.mpullback_isotropyQuotientDiffeomorphOrbitRelQuotient_eq_reducedForm_iff hreg rfl d hG,
    h.mpullback_quotientMk_eq_iff_mpullback_orbitFiberProductProj_eq_sub hreg rfl d b hG, hq]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
