/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Twisted
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The magnetic cotangent reduced space at a coadjoint-fixed value

Let a Lie group $`G` act smoothly, freely and properly on a manifold $`Q`, with orbit projection
$`\rho : Q \to Q / G` and cotangent moment map $`\langle\mu(q, p), \xi\rangle = p(\xi_Q(q))`
({name}`TauCeti.CotangentBundle.momentMap`). Let $`\alpha` be a $`G`-invariant one-form on $`Q`
pairing every fundamental vector field with the constant $`-\nu`, $`\alpha(\xi_Q) = -\nu(\xi)`, as
$`\alpha = \langle\nu, A\rangle` does for a principal connection $`A` with $`A(\xi_Q) = -\xi` and a
coadjoint-fixed value $`\nu`. On a nonempty $`Q` such an $`\alpha` forces $`\nu` to be
coadjoint-fixed, so the coadjoint stabilizer $`G_{\nu}` is all of $`G`.

This file proves that the Marsden–Weinstein–Meyer reduced space of $`T\cdot Q` at $`\nu`, with the
atlas of the Marsden–Weinstein–Meyer theorem, is the cotangent bundle of the orbit space with a
magnetic term,

$`T^*Q /\!\!/_{\nu} G = \mu^{-1}(\nu) / G_{\nu} \cong (T^*(Q / G), \omega + \pi^* \beta)`,

where $`\beta` is the closed two-form on $`Q / G` with $`\rho^* \beta = d\alpha` (for
$`\alpha = \langle\nu, A\rangle`, the $`\nu`-component of the curvature of $`A`), and
$`\omega + \pi^* \beta` is the twisted symplectic form
{name}`TauCeti.CotangentBundle.twistedSymplecticForm` of β.

* *The map.* The magnetic reduction map $`\Phi`
  ({name}`TauCeti.CotangentBundle.magneticReductionMap`) sends a covector $`p` at $`q` in
  $`\mu^{-1}(\nu)` to the unique covector $`p'` at $`[q]` with $`p + \alpha_q = p' \circ d\rho_q`.
  Its fibres on $`\mu^{-1}(\nu)` are the $`G`-orbits, which are the $`G_{\nu}`-orbits, and it is
  onto, so it descends to a bijection from the reduced space onto $`T\cdot(Q / G)`.
* *The forms.* Along $`\mu^{-1}(\nu)` the magnetic reduction map pulls $`\omega + \pi^* \beta` back
  to the canonical symplectic form of $`T\cdot Q`. So the descended map pulls
  $`\omega + \pi^* \beta` back to the reduced symplectic form
  ({forward}`TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm`).
* *A diffeomorphism.* Since the reduced form is nondegenerate and both sides have dimension
  $`2(\dim Q - \dim G)` ({name}`TauCeti.CotangentBundle.finrank_quotientModelSpace_level`), the
  recognition of reduced spaces
  ({name}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`) makes the descended
  map a diffeomorphism ({forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`).
* *Change of connection.* If $`\alpha'` is a second such one-form, with
  $`\alpha' - \alpha = \rho^* \gamma`, the diffeomorphism of $`\alpha'` is that of $`\alpha`
  followed by the fibre translation of $`T\cdot(Q / G)` by $`\gamma`
  ({forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph_eq_vectorBundleTranslateDiffeomorph`).
  The magnetic term changes from $`\beta` to $`\beta + d\gamma`, and the translation by $`\gamma`
  pulls $`\omega + \pi^* (\beta + d\gamma)` back to $`\omega + \pi^* \beta`
  ({name}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm`).
* *The zero value.* For $`\alpha = 0` and $`\nu = 0` this is cotangent reduction at zero, where
  $`\beta = 0` and the twisted form is the canonical one; the diffeomorphism
  {name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace")}`TauCeti.CotangentBundle.zeroReducedSpaceDiffeomorph`
  of {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.ReducedSpace` is
  defined this way.
* *Along an orbit submersion.* If $`\rho : Q \to B` is any surjective smooth submersion whose fibres
  are the $`G`-orbits, it identifies $`Q / G` with $`B`
  ({name}`ProperSMul.diffeomorphOfOrbitSubmersion`), and composing with the cotangent lift of that
  identification gives the symplectomorphism
  $`T^*Q /\!\!/_{\nu} G \cong (T^*B, \omega + \pi^* \beta)` for the two-form $`\beta` on $`B` with
  $`\rho^* \beta = d\alpha`
  ({forward}`TauCeti.CotangentBundle.magneticOrbitSubmersionReducedSpaceDiffeomorph`). It sends the
  orbit of a covector $`p` at $`q` to the magnetic reduced covector of $`p` along $`\rho`, the
  covector $`p'` at $`\rho q` with $`p + \alpha_q = p' \circ d\rho_q`. For the Hopf map
  $`S^3 \to S^2` this is the magnetic reduced space of $`T\cdot S^3` by the circle
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.Hopf")}`TauCeti.CotangentBundle.hopfReducedSpaceDiffeomorph`).

As for the reduced space at zero, the statements take as arguments the data $`h`, $`\mathit{hreg}`,
$`n` and $`d` from which the Marsden–Weinstein–Meyer theorem builds the atlas of the reduced space;
$`h` and $`\mathit{hreg}` hold by {name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`
and {name}`TauCeti.CotangentBundle.differential_momentMap_surjective`.

## Main definitions

* {forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`: the diffeomorphism
  $`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot(Q / G)` induced by the magnetic reduction map.
* {forward}`TauCeti.CotangentBundle.magneticOrbitSubmersionReducedSpaceDiffeomorph`: the
  diffeomorphism $`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot B` for an orbit submersion
  $`\rho : Q \to B`.

## Main results

* {forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph_mk`: the diffeomorphism sends
  the orbit of a covector $`p` at $`q` in $`\mu^{-1}(\nu)` to its magnetic reduced covector.
* {forward}`TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm`:
  *magnetic cotangent reduction*, the diffeomorphism pulls $`\omega + \pi^* \beta` back to the
  reduced symplectic form.
* {forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph_eq_vectorBundleTranslateDiffeomorph`:
  changing the one-form changes the diffeomorphism by a fibre translation.
* {forward}`TauCeti.CotangentBundle.magneticOrbitSubmersionReducedSpaceDiffeomorph_mk`,
  {forward (full := TauCeti.CotangentBundle.mpullback_magneticOrbitSubmersionReducedSpaceDiffeomorph_twistedSymplecticForm)}`mpullback_magneticOrbitSubmersionReducedSpaceDiffeomorph_twistedSymplecticForm`,
  in {name}`TauCeti.CotangentBundle`: for an orbit submersion $`\rho`, the orbit of a covector goes
  to its magnetic reduced covector along $`\rho`, and
  $`T^*Q /\!\!/_{\nu} G \cong (T^*B, \omega + \pi^* \beta)` is a symplectomorphism.

## References

* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.2
  (cotangent bundle reduction at a value fixed by the coadjoint action, the embedding version
  with its magnetic term).
* Juan-Pablo Ortega and Tudor S. Ratiu, _Cotangent bundle reduction_, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (reduction at zero and the embedding version with its
  magnetic term).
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
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [IsCancelSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {α : SmoothForm I Q ℝ 1} {ν : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-! ### The reduced space at a coadjoint-fixed value -/

section ReducedSpace

variable [ProperSMul G Q] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}
  {hαinv : ∀ g : G, SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α}
  {hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -ν ξ}

variable (hreg : ∀ z, momentMap IG G z = ν → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν) F)

include hαinv hα in
/-- The magnetic reduction map on the level $`\mu^{-1}(\nu)` descends to a diffeomorphism from the
reduced space onto $`T\cdot(Q / G)`, by the recognition of reduced spaces
{name}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`: its fibres are the
{lean}`G`-orbits, which are the $`G_{\nu}`-orbits; it is onto; it pulls the twisted form
$`\omega + \pi^* \beta`, for $`\rho^* \beta = d\alpha`, back to the restriction of the canonical
form of $`T\cdot Q`; and both sides have dimension $`2(\dim Q - \dim G)`, as {lean}`ν` is
coadjoint-fixed. On an empty {lean}`Q` both sides are empty. -/
private theorem exists_diffeomorph_quotientMk_eq_magneticReductionMap :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    ∃ Φ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
          (h.levelSubMulAction ν) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E).prod
            𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
        CotangentBundle 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) (MulAction.orbitRel.Quotient G Q),
      ∀ z : h.levelSubMulAction ν, Φ (Quotient.mk _ z) =
        magneticReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
          (Quotient.mk (MulAction.orbitRel G Q)) α (z : CotangentBundle I Q) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.levelSubMulActionChartedSpace ν hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · have : IsEmpty (MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν) (h.levelSubMulAction ν)) :=
      ⟨fun x ↦ Quotient.inductionOn x fun z ↦ isEmptyElim (z : CotangentBundle I Q).proj⟩
    have : IsEmpty (CotangentBundle 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (MulAction.orbitRel.Quotient G Q)) :=
      ⟨fun w ↦ Quotient.inductionOn w.proj isEmptyElim⟩
    exact ⟨{ Equiv.equivOfIsEmpty _ _ with
      contMDiff_toFun := isEmptyElim
      contMDiff_invFun := isEmptyElim }, fun z ↦ isEmptyElim (z : CotangentBundle I Q).proj⟩
  -- The magnetic term `β` with `ρ^* β = dα`, and the reduced symplectic form `η`.
  obtain ⟨β, hβ, -⟩ := ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ hαinv
    (c := -ν) hα
  obtain ⟨η, ⟨hηs, hη⟩, -⟩ := h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg
    hn d isSymplectic_symplecticForm mpullback_smul_symplecticForm
  -- The invariant one-form `α` makes `ν` coadjoint-fixed: every one-parameter subgroup fixes `ν`,
  -- so every element of `𝔤` annihilates it, which fixes the dimension.
  have hν : lieAnnihilator ℝ (GroupLieAlgebra IG G) ν = ⊤ :=
    Module.Dual.lieAnnihilator_eq_top_of_mem_invariants <| (Representation.mem_invariants _ ν).2
      fun _ ↦ neg_injective <| by
        rw [← map_neg]; exact coadjointRepresentation_apply_eq_self_of_forall_eval_eq hαinv hα _
  have hi := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
  refine (SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq
    (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d) Quotient.mk_surjective
    hηs.isNondegenerate _ (fun w ↦ ?_) (fun z z' ↦ ?_)
    ((finrank_quotientModelSpace_level hν hn d).trans
      ProperSMul.finrank_quotientModelSpace_prod_dual.symm)
    ((ProperSMul.mpullback_magneticReductionMap_comp_symplecticForm_add_mpullback_quotientMk hα hβ
      hi fun z ↦ h.mem_levelSubMulAction.1 z.property).trans hη.symm)).imp
    fun Φ hΦ z ↦ congrFun hΦ.1 z
  · obtain ⟨z, hz, rfl⟩ := ProperSMul.exists_momentMap_eq_and_magneticReductionMap_eq_quotientMk
      hα w
    exact ⟨⟨z, h.mem_levelSubMulAction.2 hz⟩, rfl⟩
  · rw [comp_apply, comp_apply,
      ProperSMul.magneticReductionMap_eq_magneticReductionMap_iff_quotientMk hαinv hα
        (h.mem_levelSubMulAction.1 z.property) (h.mem_levelSubMulAction.1 z'.property),
      Quotient.eq, h.orbitRel_levelSubMulAction_iff, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

variable (h hαinv hα) in
/-- *Magnetic cotangent bundle reduction.* For a free and proper smooth action of a Lie group
{lean}`G` on {lean}`Q` and a {lean}`G`-invariant one-form {lean}`α` on {lean}`Q` pairing every
fundamental vector field with $`-\nu`, the reduced space
$`T^*Q /\!\!/_{\nu} G = \mu^{-1}(\nu) / G_{\nu}` of the cotangent bundle, with the atlas of the
Marsden–Weinstein–Meyer theorem, is diffeomorphic to the cotangent bundle $`T\cdot(Q / G)` of the
orbit space. The diffeomorphism sends the orbit of a covector $`p` at $`q` in $`\mu^{-1}(\nu)` to
the unique covector $`p'` at $`[q]` with $`p + \alpha_q = p' \circ d\rho_q`
({forward}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph_mk`), and it carries the reduced
symplectic form to the twisted form $`\omega + \pi^* \beta` of $`T\cdot(Q / G)`, where
$`\rho^* \beta = d\alpha`
({forward}`TauCeti.CotangentBundle.mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm`).

The hypotheses {lean}`h` and {lean}`hreg` are those of the atlas: they hold by
{name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
{name}`TauCeti.CotangentBundle.differential_momentMap_surjective`. -/
def magneticReducedSpaceDiffeomorph :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
        (h.levelSubMulAction ν) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
        𝓘(ℝ, ProperSMul.QuotientModelSpace EG E).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
      CotangentBundle 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) (MulAction.orbitRel.Quotient G Q) :=
  (exists_diffeomorph_quotientMk_eq_magneticReductionMap (hαinv := hαinv) (hα := hα) hreg hn
    d).choose

/-- *The diffeomorphism of magnetic cotangent reduction sends the orbit of a covector in
$`\mu^{-1}(\nu)` to its magnetic reduced covector*: the unique covector $`p'` at $`[q]` with
$`p + \alpha_q = p' \circ d\rho_q`. -/
@[simp]
theorem magneticReducedSpaceDiffeomorph_mk (z : h.levelSubMulAction ν) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d (Quotient.mk _ z) =
      magneticReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q)) α (z : CotangentBundle I Q) :=
  (exists_diffeomorph_quotientMk_eq_magneticReductionMap (hαinv := hαinv) (hα := hα) hreg hn
    d).choose_spec z

/-- *Magnetic cotangent bundle reduction: the symplectic forms.* Let {lean}`β` be the two-form on
$`Q / G` with $`\rho^* \beta = d\alpha`, which exists and is closed
({name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`,
{name}`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mextDerivₗ`). The diffeomorphism
$`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot(Q / G)` pulls the twisted form $`\omega + \pi^* \beta` of
$`T\cdot(Q / G)` back to the reduced symplectic form {lean}`η` of the Marsden–Weinstein–Meyer
theorem, the form on the reduced space with $`\pi^* \eta = i^* \omega` for the orbit projection
$`\pi` and the inclusion $`i` of the level into $`T\cdot Q`
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback)}`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`
in {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So the diffeomorphism is a
symplectomorphism
$`(T^*Q /\!\!/_{\nu} G, \omega_{\mathrm{red}}) \cong (T^*(Q / G), \omega + \pi^* \beta)`. -/
theorem mpullback_magneticReducedSpaceDiffeomorph_twistedSymplecticForm :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.levelSubMulActionChartedSpace ν hreg hn
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ {β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (MulAction.orbitRel.Quotient G Q)},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Q))
          (ProperSMul.contMDiff_quotientMk (I := IG) (G := G) (I' := I) (M := Q)) β =
        mextDerivₗ I 1 α →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
            (h.levelSubMulAction ν)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback (magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d)
              (magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff
              (twistedSymplecticForm β) = η := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.levelSubMulActionChartedSpace ν hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  intro β hβ η hη
  -- Pulling back along the orbit projection `π` is injective, and the diffeomorphism composed with
  -- `π` is the magnetic reduction map on the level.
  refine SmoothForm.mpullback_injective_of_surjective hp.contMDiff Quotient.mk_surjective
    (hp.surjective_mfderiv (by simp)) (((SmoothForm.mpullback_mpullback _ _ _
      (magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff _).trans ?_).trans hη.symm)
  rw [twistedSymplecticForm_def]
  convert ProperSMul.mpullback_magneticReductionMap_comp_symplecticForm_add_mpullback_quotientMk
    hα hβ (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
    fun z ↦ h.mem_levelSubMulAction.1 z.property using 3
  exact funext (magneticReducedSpaceDiffeomorph_mk hreg hn d)

/-- *Magnetic cotangent bundle reduction: change of connection.* Let {lean}`α'` be a second
{lean}`G`-invariant one-form pairing every fundamental vector field with $`-\nu`, and {lean}`γ` the
one-form on $`Q / G` with $`\rho^* \gamma = \alpha' - \alpha`, which exists and is unique
({name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_sub`). The diffeomorphism
$`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot(Q / G)` of {lean}`α'` is that of {lean}`α` followed by the
fibre translation of $`T\cdot(Q / G)` by {lean}`γ`. -/
theorem magneticReducedSpaceDiffeomorph_eq_vectorBundleTranslateDiffeomorph
    {α' : SmoothForm I Q ℝ 1}
    {hα'inv : ∀ g : G, SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α' = α'}
    {hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I ξ x] = -ν ξ} :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    ∀ {γ : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (MulAction.orbitRel.Quotient G Q) ℝ 1},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel G Q))
          (ProperSMul.contMDiff_quotientMk (I := IG) (G := G) (I' := I) (M := Q)) γ = α' - α →
        ∀ x, magneticReducedSpaceDiffeomorph h hα'inv hα' hreg hn d x =
          vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv γ)
            (SmoothForm.degreeOneEquiv γ).contMDiff
            (magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d x) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  intro γ hγ x
  induction x using Quotient.inductionOn with | h z => ?_
  rw [magneticReducedSpaceDiffeomorph_mk, magneticReducedSpaceDiffeomorph_mk]
  exact ProperSMul.magneticReductionMap_eq_vectorBundleTranslateDiffeomorph_quotientMk hα
    (h.mem_levelSubMulAction.1 z.property) hγ

/-! ### Magnetic cotangent reduction along an orbit submersion -/

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {ρ : Q → B} (hρ : IsSubmersion I IB ∞ ρ) (hρsurj : Surjective ρ)
  (hfib : ∀ q q', ρ q = ρ q' ↔ ∃ g : G, g • q' = q)

variable (hα) in
omit [IsManifold IB ∞ B] in
include hα hρ hfib in
/-- *Covectors in $`\mu^{-1}(\nu)` vanish on the vertical vectors of an orbit submersion, after the
magnetic translation.* For a submersion $`\rho : Q \to B` whose fibres are the {lean}`G`-orbits and
a covector $`p` at $`q` in $`\mu^{-1}(\nu)`, the translated covector $`p + \alpha_q` vanishes on
$`\ker d\rho_q`, which consists of the orbit directions. -/
theorem levelSubMulAction_snd_add_apply_eq_zero_of_mfderiv_eq_zero (z : h.levelSubMulAction ν)
    (v : TangentSpace I (z : CotangentBundle I Q).proj)
    (hv : mfderiv I IB ρ (z : CotangentBundle I Q).proj v = 0) :
    (z : CotangentBundle I Q).snd v + α.val (z : CotangentBundle I Q).proj ![v] = 0 :=
  (momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion IG hρ
    (fun q q' ↦ eq_comm.trans (hfib q' q)) _) hα).1 (h.mem_levelSubMulAction.1 z.property) v hv

variable (h hαinv hα) in
/-- *Magnetic cotangent reduction along an orbit submersion.* For a free and proper smooth action of
a Lie group {lean}`G` on {lean}`Q`, a {lean}`G`-invariant one-form {lean}`α` on {lean}`Q` pairing
every fundamental vector field with $`-\nu`, and a surjective smooth submersion $`\rho : Q \to B`
whose fibres are the {lean}`G`-orbits, the reduced space
$`T^*Q /\!\!/_{\nu} G = \mu^{-1}(\nu) / G_{\nu}` of the cotangent bundle, with the atlas of the
Marsden–Weinstein–Meyer theorem, is diffeomorphic to $`T\cdot B`. The orbit of a covector $`p` at
$`q` in $`\mu^{-1}(\nu)` goes to the unique covector $`p'` at $`\rho q` with
$`p + \alpha_q = p' \circ d\rho_q`
({forward}`TauCeti.CotangentBundle.magneticOrbitSubmersionReducedSpaceDiffeomorph_mk`), and the
reduced symplectic form corresponds to the twisted form $`\omega + \pi^* \beta` of $`T\cdot B`,
where $`\rho^* \beta = d\alpha`
({forward}`mpullback_magneticOrbitSubmersionReducedSpaceDiffeomorph_twistedSymplecticForm`, in the
namespace {name}`TauCeti.CotangentBundle`). It is magnetic cotangent reduction
({name}`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`) followed by the cotangent lift of
the identification $`Q / G \cong B` induced by {lean}`ρ`
({name}`ProperSMul.diffeomorphOfOrbitSubmersion`).

The hypotheses {lean}`h` and {lean}`hreg` are those of the atlas: they hold by
{name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
{name}`TauCeti.CotangentBundle.differential_momentMap_surjective`. -/
def magneticOrbitSubmersionReducedSpaceDiffeomorph :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
        (h.levelSubMulAction ν) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
        IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)⟯ CotangentBundle IB B :=
  haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  letI := h.orbitRelQuotientChartedSpace ν hreg hn d
  letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  (magneticReducedSpaceDiffeomorph h hαinv hα hreg hn d).trans
    (ProperSMul.diffeomorphOfOrbitSubmersion IG le_rfl ρ hρ hρsurj hfib).cotangent

/-- *Magnetic cotangent reduction along an orbit submersion sends the orbit of a covector in
$`\mu^{-1}(\nu)` to its magnetic reduced covector along {lean}`ρ`*: the unique covector $`p'` at
$`\rho q` with $`p + \alpha_q = p' \circ d\rho_q`. -/
@[simp]
theorem magneticOrbitSubmersionReducedSpaceDiffeomorph_mk (z : h.levelSubMulAction ν) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    magneticOrbitSubmersionReducedSpaceDiffeomorph h hαinv hα hreg hn d hρ hρsurj hfib
        (Quotient.mk _ z) =
      magneticReductionMap I IB ρ α (z : CotangentBundle I Q) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  have hπ := ProperSMul.isSubmersion_quotientMk (I := IG) (G := G) (I' := I) (M := Q)
  set q := (z : CotangentBundle I Q).proj
  rw [magneticOrbitSubmersionReducedSpaceDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    magneticReducedSpaceDiffeomorph_mk, magneticReductionMap_def, magneticReductionMap_def]
  -- The translated covector `p + α_q` vanishes on the orbit directions, the kernel of `dπ_q`.
  refine Diffeomorph.cotangent_reductionMap _
    (ProperSMul.diffeomorphOfOrbitSubmersion_comp_mk IG le_rfl ρ hρ hρsurj hfib)
    ((hπ.contMDiff q).mdifferentiableAt (by simp)) (hπ.hasRightInverse_mfderiv (by simp) q)
    (hρ.hasRightInverse_mfderiv (by simp) q) fun v hv ↦ ?_
  rw [add_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  exact (momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk q) hα).1
    (h.mem_levelSubMulAction.1 z.property) v hv

/-- *The magnetic reduced covector along an orbit submersion.* The diffeomorphism
$`T^*Q /\!\!/_{\nu} G \cong T^*B` sends the orbit of a covector $`p` at $`q` in $`\mu^{-1}(\nu)` to
a covector $`p'` at $`\rho q` with $`p'(d\rho_q v) = p(v) + \alpha_q(v)`; since $`d\rho_q` is onto,
this determines $`p'`. -/
theorem magneticOrbitSubmersionReducedSpaceDiffeomorph_mk_snd_apply_mfderiv
    (z : h.levelSubMulAction ν) (v : TangentSpace I (z : CotangentBundle I Q).proj) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    (magneticOrbitSubmersionReducedSpaceDiffeomorph h hαinv hα hreg hn d hρ hρsurj hfib
        (Quotient.mk _ z)).snd (mfderiv I IB ρ (z : CotangentBundle I Q).proj v) =
      (z : CotangentBundle I Q).snd v + α.val (z : CotangentBundle I Q).proj ![v] := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  rw [magneticOrbitSubmersionReducedSpaceDiffeomorph_mk]
  exact magneticReductionMap_snd_apply_mfderiv (hρ.hasRightInverse_mfderiv (by simp) _)
    (levelSubMulAction_snd_add_apply_eq_zero_of_mfderiv_eq_zero hα hρ hfib z) v

/-- *Magnetic cotangent reduction along an orbit submersion: the symplectic forms.* Let {lean}`β` be
a two-form on {lean}`B` with $`\rho^* \beta = d\alpha`. The diffeomorphism
$`\mu^{-1}(\nu) / G_{\nu} \cong T\cdot B` pulls the twisted form $`\omega + \pi^* \beta` of
$`T\cdot B` back to the reduced symplectic form {lean}`η` of the Marsden–Weinstein–Meyer theorem,
the form on the reduced space with $`\pi^* \eta = i^* \omega` for the orbit projection $`\pi` and
the inclusion $`i` of the level into $`T\cdot Q`. So it is a symplectomorphism
$`(T^*Q /\!\!/_{\nu} G, \omega_{\mathrm{red}}) \cong (T^*B, \omega + \pi^* \beta)`. -/
theorem mpullback_magneticOrbitSubmersionReducedSpaceDiffeomorph_twistedSymplecticForm :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI := h.levelSubMulActionChartedSpace ν hreg hn
    letI := h.orbitRelQuotientChartedSpace ν hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ {β : SmoothTwoForm IB B}, SmoothForm.mpullback ρ hρ.contMDiff β = mextDerivₗ I 1 α →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer ν)
            (h.levelSubMulAction ν)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback
              (magneticOrbitSubmersionReducedSpaceDiffeomorph h hαinv hα hreg hn d hρ hρsurj hfib)
              (magneticOrbitSubmersionReducedSpaceDiffeomorph h hαinv hα hreg hn d hρ hρsurj
                hfib).contMDiff
              (twistedSymplecticForm β) = η := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let := h.levelSubMulActionChartedSpace ν hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace ν hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  intro β hβ η hη
  -- Pulling back along the orbit projection `π` is injective, and the diffeomorphism composed with
  -- `π` is the magnetic reduction map along `ρ` on the level.
  refine SmoothForm.mpullback_injective_of_surjective hp.contMDiff Quotient.mk_surjective
    (hp.surjective_mfderiv (by simp)) (((SmoothForm.mpullback_mpullback _ _ _
      (magneticOrbitSubmersionReducedSpaceDiffeomorph h hαinv hα hreg hn d hρ hρsurj
        hfib).contMDiff _).trans ?_).trans hη.symm)
  rw [twistedSymplecticForm_def]
  convert mpullback_magneticReductionMap_comp_symplecticForm_add_mpullback hρ hβ
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
    (levelSubMulAction_snd_add_apply_eq_zero_of_mfderiv_eq_zero hα hρ hfib) using 3
  exact funext (magneticOrbitSubmersionReducedSpaceDiffeomorph_mk hreg hn d hρ hρsurj hfib)

end ReducedSpace

end TauCeti.CotangentBundle
