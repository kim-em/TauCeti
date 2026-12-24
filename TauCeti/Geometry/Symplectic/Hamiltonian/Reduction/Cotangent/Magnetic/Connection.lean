/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.ReducedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Magnetic cotangent reduction from a principal connection

Let a Lie group $`G` act smoothly, freely and properly on a manifold $`Q`, with orbit projection
$`\rho : Q \to Q / G` and cotangent moment map $`\langle\mu(q, p), \xi\rangle = p(\xi_Q(q))`
({name}`TauCeti.CotangentBundle.momentMap`), and let $`\nu \in \mathfrak{g}^*` be fixed by the
coadjoint action. Magnetic cotangent reduction
({name}`TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm`)
identifies the reduced space $`T^*Q /\!\!/_{\nu} G = \mu^{-1}(\nu) / G_{\nu}` with the cotangent
bundle $`T\cdot(Q / G)` carrying the twisted symplectic form $`\omega + \pi^* \beta`, once a
$`G`-invariant one-form $`\alpha` on $`Q` with $`\alpha(\xi_Q) = -\nu(\xi)` is given; the magnetic
term $`\beta` is the two-form on $`Q / G` with $`\rho^* \beta = d\alpha`.

This file produces $`\alpha` from a principal connection. The orbit projection is a smooth principal
$`G`-bundle for the right action $`x \cdot g = g^{-1} \cdot x`
({name}`ProperSMul.principalBundle_orbitRelFiber`), and a connection form $`A` of it, read on $`Q`
({name}`ProperSMul.orbitConnectionForm`), satisfies $`A_Q(\xi_Q) = -\xi` and
$`(g \cdot -)^* A_Q = \operatorname{Ad}(g) \circ A_Q`. So the pairing
$`\alpha = \langle\nu, A_Q\rangle` has $`\alpha(\xi_Q) = -\nu(\xi)` and, as $`\nu` is
coadjoint-fixed, it is $`G`-invariant
({name}`ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField`,
{name}`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm`). Passing these two facts to
{name}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph` gives magnetic cotangent reduction
for the connection $`A`, with magnetic term the two-form $`\beta` on $`Q / G` with
$`\rho^* \beta = d\langle\nu, A_Q\rangle`. A coadjoint-fixed $`\nu` annihilates the brackets
$`[\xi, \eta]`, so $`d\langle\nu, A_Q\rangle` is the pairing $`\langle\nu, F_A\rangle` of $`\nu`
with the curvature $`F_A = dA_Q + \tfrac{1}{2} [A_Q \wedge A_Q]` of $`A_Q`
({name}`TauCeti.Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ`), which is the curvature of $`A` read on
$`Q` ({name}`TauCeti.mpullback_gaugeCurvature`). So the magnetic term is the two-form $`\beta` on
$`Q / G` with $`\rho^* \beta = \langle\nu, F_A\rangle`
({forward (full := TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature)}`CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature`).

Since every principal bundle over a Hausdorff σ-compact base has a connection form
({name}`TauCeti.PrincipalBundle.exists_isConnectionForm`), this gives *magnetic cotangent reduction
at every coadjoint-fixed value*: for a σ-compact $`Q`, the reduced space $`T^*Q /\!\!/_{\nu} G` is
symplectomorphic to $`(T^*(Q / G), \omega + \pi^* \beta)` for a closed two-form $`\beta` on $`Q / G`
({forward}`TauCeti.CotangentBundle.exists_isClosed_and_exists_mpullback_twistedSymplecticForm_eq`),
with no one-form $`\alpha` supplied. Changing the connection changes $`\beta` by an exact form and
the diffeomorphism by a fibre translation
({name}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph_eq_vectorBundleTranslateDiffeomorph`,
applied to the pairings of the two connection forms).

## Main results

* {forward (full := TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature)}`CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature`:
  magnetic cotangent reduction for a connection $`A`, with the magnetic term $`\beta` given by
  $`\rho^* \beta = \langle\nu, F_A\rangle` for the curvature $`F_A` of $`A`.
* {forward}`TauCeti.CotangentBundle.exists_isClosed_and_exists_mpullback_twistedSymplecticForm_eq`:
  magnetic cotangent reduction at every coadjoint-fixed value of a free proper action on a
  σ-compact manifold.

## References

* Juan-Pablo Ortega and Tudor S. Ratiu, _Cotangent bundle reduction_, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the embedding version of cotangent reduction, with the
  magnetic term of a principal connection).
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.2.
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [IsCancelSMul G Q] [ProperSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {ν : Module.Dual ℝ (GroupLieAlgebra IG G)} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

variable (hreg : ∀ z, momentMap IG G z = ν → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν) F)

/-- *Magnetic cotangent reduction with the curvature as magnetic term.* Let {lean}`A` be a
connection form of the bundle of orbits $`Q \to Q / G`, read on {lean}`Q` as $`A_Q`, let {lean}`β`
be the bracket of $`\mathfrak{g}` on the model space, and let $`\nu \in \mathfrak{g}^*` be fixed by
the coadjoint action. The diffeomorphism $`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot(Q / G)` of magnetic
reduction for the one-form $`\langle\nu, A_Q\rangle` pulls the twisted form $`\omega + \pi^* b` back
to the reduced symplectic form {lean}`η`, where {lean}`b` is the two-form on $`Q / G` whose pullback
along the orbit projection $`\rho` is the pairing $`\langle\nu, F_A\rangle` of {lean}`ν` with the
curvature $`F_A = dA_Q + \tfrac{1}{2} [A_Q \wedge A_Q]` of $`A_Q`. Such a {lean}`b` exists, is
unique and is closed
({name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`,
{name}`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mapCoeff_gaugeCurvature`). -/
theorem mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature
    {A : letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
      letI := ProperSMul.orbitRelFiberBundle IG G I Q
      haveI := ProperSMul.contMDiffFiberBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
      SmoothForm (𝓘(ℝ, ProperSMul.QuotientModelSpace EG E).prod IG)
        (ManifoldTotalSpace G (orbitRelFiber G Q)) EG 1}
    (hA : letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
      letI := ProperSMul.orbitRelFiberBundle IG G I Q
      haveI := ProperSMul.contMDiffFiberBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
      PrincipalBundle.IsConnectionForm A)
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.levelSubMulActionChartedSpace ν hreg hn
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ {b : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (MulAction.orbitRel.Quotient G Q)},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Q))
          (ProperSMul.contMDiff_quotientMk (I := IG) (G := G) (I' := I) (M := Q)) b =
        SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν)
          (gaugeCurvature β (ProperSMul.orbitConnectionForm A)) →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
            (h.levelSubMulAction ν)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback (magneticReducedSpaceDiffeomorph h
              (fun g ↦ ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm hA (hν g))
              (ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA ν) hreg hn d)
              (magneticReducedSpaceDiffeomorph h
                (fun g ↦ ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm hA (hν g))
                (ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA ν) hreg hn
                d).contMDiff
              (twistedSymplecticForm b) = η := by
  intro b hb
  rw [Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν] at hb
  exact mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm hreg hn d hb

/-- *Magnetic cotangent reduction at every coadjoint-fixed value.* Let a Lie group {lean}`G` act
smoothly, freely and properly on a σ-compact manifold {lean}`Q`, and let $`\nu \in \mathfrak{g}^*`
be fixed by the coadjoint action. Then the reduced space
$`T^*Q /\!\!/_{\nu} G = \mu^{-1}(\nu) / G_{\nu}`, with the atlas and the reduced symplectic form
{lean}`η` of the Marsden–Weinstein–Meyer theorem, is symplectomorphic to the cotangent bundle
$`T\cdot(Q / G)` with the twisted symplectic form $`\omega + \pi^* \beta` of some closed two-form
$`\beta` on $`Q / G`.

The two-form $`\beta` is the magnetic term of a principal connection: for a connection form $`A` of
the bundle of orbits, which exists by {name}`TauCeti.PrincipalBundle.exists_isConnectionForm`, it is
the form with $`\rho^* \beta = d\langle\nu, A_Q\rangle`, the pairing of {lean}`ν` with the curvature
of $`A_Q`
({name}`CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm_of_curvature`),
and the diffeomorphism is {name}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph` for the
one-form $`\langle\nu, A_Q\rangle`. -/
theorem exists_isClosed_and_exists_mpullback_twistedSymplecticForm_eq [SigmaCompactSpace Q]
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.levelSubMulActionChartedSpace ν hreg hn
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
          (h.levelSubMulAction ν)),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
        ∃ β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
            (MulAction.orbitRel.Quotient G Q), β.IsClosed ∧
          ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
                (h.levelSubMulAction ν) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
                𝓘(ℝ, ProperSMul.QuotientModelSpace EG E).prod
                  𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
              CotangentBundle 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
                (MulAction.orbitRel.Quotient G Q),
            SmoothForm.mpullback Φ Φ.contMDiff (twistedSymplecticForm β) = η := by
  let _ := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  -- The one-form `⟨ν, A_Q⟩` of a connection form `A`, which is `G`-invariant as `ν` is fixed.
  obtain ⟨α, hαc, hα⟩ :=
    ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg (I' := I) (M := Q) ν
  have hαinv g := hαc g (Representation.mem_stabilizer.2 (hν g))
  -- The magnetic term `β` of `A`, with `ρ^* β = d⟨ν, A_Q⟩`.
  obtain ⟨β, hβ, -⟩ := ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ hαinv
    (c := -ν) hα
  intro η hη
  exact ⟨β, ProperSMul.isClosed_of_mpullback_quotientMk_eq_mextDerivₗ hβ,
    magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d,
    mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm hreg hn d hβ η hη⟩

end TauCeti.CotangentBundle
