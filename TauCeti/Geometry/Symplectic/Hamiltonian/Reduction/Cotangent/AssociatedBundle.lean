/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient.AssociatedBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Map
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.OrbitBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent reduction at an arbitrary value over the associated coadjoint-orbit bundle

Let a Lie group $`G` act smoothly, freely and properly on a manifold $`Q`, with orbit projection
$`\rho : Q \to Q / G` and cotangent moment map $`\langle\mu(q, p), \xi\rangle = p(\xi_Q(q))`
({name}`TauCeti.CotangentBundle.momentMap`), and let $`c \in \mathfrak{g}^*` be any value, with
coadjoint stabilizer $`G_c` and coadjoint orbit $`O_c = G / G_c`. The _associated coadjoint-orbit
bundle_ is the balanced product

$`Q \times_G O_c = (Q \times G / G_c) / G`, with projection $`[q, g G_c] \mapsto [q]` onto $`Q / G`

({name}`TauCeti.BalancedProduct.projContinuousMap`, a smooth submersion by
{name}`Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient`). This file identifies the
reduced space $`T^*Q /\!/_c G = \mu^{-1}(c) / G_c` with the pullback of $`T\cdot(Q / G)` to
$`Q \times_G O_c` along this projection, carrying the Sternberg form.

The orbit space $`Q / G_c` gives the same picture, with the pullback along $`Q / G_c \to Q / G`
({name}`TauCeti.CotangentBundle.fibrationReducedSpaceDiffeomorph`). The two bases are identified by
the diffeomorphism $`\Psi : Q \times_G O_c \simeq Q / G_c`, $`[q, g G_c] \mapsto [g^{-1} \cdot q]`,
which lies over $`Q / G` ({name}`Subgroup.balancedProductQuotientDiffeomorph`), and the two pullback
bundles by the induced diffeomorphism of total spaces ({name}`Bundle.Pullback.mapDiffeomorph`). The
diffeomorphism of this file is the one of the orbit-space picture followed by this identification.

* *The map.* Fix a $`G_c`-invariant one-form $`\alpha` on $`Q` with $`\alpha(\xi_Q) = -c(\xi)`, such
  as $`\langle c, A\rangle` for a principal connection $`A`. The reduced space is diffeomorphic to
  the pullback of $`T\cdot(Q / G)` to $`Q \times_G O_c`
  ({forward}`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph`), by the map sending
  the orbit of a covector $`p` at $`q` in $`\mu^{-1}(c)` to the point over $`[q, G_c]` given by the
  unique covector $`p'` at $`[q] \in Q / G` with $`p + \alpha_q = p' \circ d\rho_q`
  ({forward}`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph_mk`).
* *The form.* Let $`\beta` be the two-form on $`Q \times_G O_c` whose pullback along
  $`q \mapsto [q, G_c]` is $`d\alpha`; it exists and is unique
  ({name}`Subgroup.existsUnique_mpullback_balancedProductMk_eq_mextDerivₗ`), and it is the pullback
  along $`\Psi` of the two-form $`\beta_c` on $`Q / G_c` with $`\rho_c^* \beta_c = d\alpha`
  ({name}`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`). The diffeomorphism
  carries the reduced symplectic form to the _Sternberg form_, the restriction of
  $`\operatorname{pr}_1^* \omega + \operatorname{pr}_2^* \beta` from
  $`T^*(Q / G) \times Q \times_G O_c` to the pullback bundle
  ({forward}`TauCeti.CotangentBundle.mpullback_associatedBundleReducedSpaceDiffeomorph_prod_symplecticForm`).

As for the orbit-space picture, the statements take as arguments the data $`h`, $`\mathit{hreg}`,
$`n` and $`d` from which the Marsden–Weinstein–Meyer theorem builds the atlas of the reduced space;
$`h` and $`\mathit{hreg}` hold by {name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`
and {name}`TauCeti.CotangentBundle.differential_momentMap_surjective`.

## Main definitions

* {forward}`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph`: the diffeomorphism
  from $`\mu^{-1}(c) / G_c` onto the pullback of $`T\cdot(Q / G)` to $`Q \times_G O_c`.

## Main results

* {forward}`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph_mk`: the diffeomorphism
  sends the orbit of a covector in $`\mu^{-1}(c)` to its image under the fibration reduction map.
* {forward}`TauCeti.CotangentBundle.mpullback_associatedBundleReducedSpaceDiffeomorph_prod_symplecticForm`:
  *cotangent bundle reduction at an arbitrary value over the associated coadjoint-orbit bundle*, the
  diffeomorphism pulls the Sternberg form back to the reduced symplectic form.

## References

* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3
  (cotangent bundle reduction, bundle version: the associated coadjoint-orbit bundle and the
  Sternberg form).
* Shlomo Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

/-! ### The reduced space over the associated coadjoint-orbit bundle -/

section ReducedSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] {G : Type*}
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ContMDiffConstSMul I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {h : (symplecticForm I Q).IsEquivariantMomentMap (momentMap IG G)}
  {α : SmoothForm I Q ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
  {hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
    SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α}
  {hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ}

variable (hreg : ∀ z, momentMap IG G z = c → Surjective (h.differential z))
  (hn : finrank ℝ (E × (E →L[ℝ] ℝ)) - finrank ℝ (GroupLieAlgebra IG G) = n)
  (d : Lie.EmbeddedLieSubgroupData IG ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) F)

variable (h hαinv hα) in
/-- *Cotangent bundle reduction at an arbitrary value: the associated-bundle picture.* For a free
and proper smooth action of a Lie group {lean}`G` on {lean}`Q`, a value $`c \in \mathfrak{g}^*` with
coadjoint stabilizer $`G_c`, and a $`G_c`-invariant one-form {lean}`α` on {lean}`Q` pairing every
fundamental vector field with $`-c`, the reduced space $`T^*Q /\!/_c G = \mu^{-1}(c) / G_c` of the
cotangent bundle, with the atlas of the Marsden–Weinstein–Meyer theorem, is diffeomorphic to the
pullback of $`T\cdot(Q / G)` along the projection $`[q, g G_c] \mapsto [q]` of the associated
coadjoint-orbit bundle $`Q \times_G O_c`. The diffeomorphism sends the orbit of a covector $`p` at
$`q` in $`\mu^{-1}(c)` to the point over $`[q, G_c]` given by the unique covector $`p'` at
$`[q] \in Q / G` with $`p + \alpha_q = p' \circ d\rho_q`
({forward}`TauCeti.CotangentBundle.associatedBundleReducedSpaceDiffeomorph_mk`). It carries the
reduced symplectic form to the Sternberg form
({forward}`TauCeti.CotangentBundle.mpullback_associatedBundleReducedSpaceDiffeomorph_prod_symplecticForm`).

The hypotheses {lean}`h` and {lean}`hreg` are those of the atlas: they hold by
{name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap` and
{name}`TauCeti.CotangentBundle.differential_momentMap_surjective`. -/
def associatedBundleReducedSpaceDiffeomorph :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
        (h.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)),
        𝓘(ℝ, ProperSMul.QuotientModelSpace EG (E × Subgroup.QuotientModelSpace IG
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c))).prod
          𝓘(ℝ, ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)⟯
      TotalSpace (ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
        (BalancedProduct.projContinuousMap (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
            (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
            continuous_quotient_mk' *ᵖ
          fun x : MulAction.orbitRel.Quotient G Q ↦
            TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) :=
  haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  letI : T2Space G := IG.t2Space_of_lieGroup ∞
  haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  (fibrationReducedSpaceDiffeomorph h hαinv hα hreg hn d).trans
    (Bundle.Pullback.mapDiffeomorph _
      (Subgroup.balancedProductQuotientDiffeomorph IG I Q
        ((Lie.coadjointRepresentation ℝ IG G).stabilizer c))
      (Subgroup.isSubmersion_orbitRelQuotientContinuousMap (I := IG) (I' := I) (M := Q)
        (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
      (Subgroup.orbitRelQuotientContinuousMap_balancedProductQuotientDiffeomorph (I := IG) (I' := I)
        (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c))).symm

/-- *The associated-bundle diffeomorphism of cotangent reduction sends the orbit of a covector in
$`\mu^{-1}(c)` to its image under the fibration reduction map*: the point of the pullback of
$`T\cdot(Q / G)` to $`Q \times_G O_c` over $`[q, G_c]` given by the unique covector $`p'` at
$`[q] \in Q / G` with $`p + \alpha_q = p' \circ d\rho_q`. -/
@[simp]
theorem associatedBundleReducedSpaceDiffeomorph_mk (z : h.levelSubMulAction c) :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d (Quotient.mk _ z) =
      pullbackFibrationReductionMap I 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (fun q ↦ BalancedProduct.mk G q
          ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))
        (BalancedProduct.projContinuousMap (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
          (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
          continuous_quotient_mk') α
        (z : CotangentBundle I Q) := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  -- Both points have the same base point `[q, G_c]` and the same lift to `T*(Q ⧸ G)`.
  refine Pullback.totalSpace_ext ?_ ?_
  · simp [associatedBundleReducedSpaceDiffeomorph]
  · simp [associatedBundleReducedSpaceDiffeomorph,
      lift_pullbackFibrationReductionMap (Subgroup.orbitRelQuotientContinuousMap_mk _),
      lift_pullbackFibrationReductionMap (BalancedProduct.projContinuousMap_mk _ _ · _)]

/-- *Cotangent bundle reduction at an arbitrary value over the associated coadjoint-orbit bundle:
the symplectic forms.* Let {lean}`β` be the two-form on $`Q \times_G O_c` whose pullback along
$`q \mapsto [q, G_c]` is $`d\alpha`, which exists and is unique
({name}`Subgroup.existsUnique_mpullback_balancedProductMk_eq_mextDerivₗ`). The associated-bundle
diffeomorphism from $`\mu^{-1}(c) / G_c` pulls the Sternberg form, the restriction of
$`\operatorname{pr}_1^* \omega + \operatorname{pr}_2^* \beta` along
$`w \mapsto (\operatorname{lift}(p, w), \operatorname{proj}(w))` (with {name}`Bundle.Pullback.lift`)
from $`T^*(Q / G) \times Q \times_G O_c`, where $`p : Q \times_G O_c \to Q / G` is the bundle
projection, back to the reduced symplectic form {lean}`η` of the Marsden–Weinstein–Meyer theorem,
the form on the reduced space with $`\pi^* \eta = i^* \omega` for the orbit projection $`\pi` and
the inclusion $`i` of the level into $`T\cdot Q`. -/
theorem mpullback_associatedBundleReducedSpaceDiffeomorph_prod_symplecticForm :
    haveI := properSMul (IG := IG) (G := G) (I := I) (M := Q)
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    letI := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.balancedProductQuotientChartedSpace IG I Q
      ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    haveI := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
      (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
    haveI := Bundle.Pullback.contMDiffVectorBundle
      (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
      (E := fun x : MulAction.orbitRel.Quotient G Q ↦
        TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
      (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
        (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
    ∀ {β : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG (E × Subgroup.QuotientModelSpace IG
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)))
        (BalancedProduct G Q (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))},
      SmoothForm.mpullback
          (fun q ↦ BalancedProduct.mk G q
            ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c))
          (Subgroup.contMDiff_balancedProductMk_one (I := IG) (I' := I) (M := Q)
            (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)) β =
        mextDerivₗ I 1 α →
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
            (h.levelSubMulAction c)),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
            SmoothForm.mpullback Subtype.val
              (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (symplecticForm I Q) →
          SmoothForm.mpullback (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d)
              (associatedBundleReducedSpaceDiffeomorph h hαinv hα hreg hn d).contMDiff
              (SmoothForm.mpullback (fun w ↦
                (Pullback.lift (BalancedProduct.projContinuousMap
                  (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
                  (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
                  continuous_quotient_mk') w, w.proj))
                ((Bundle.Pullback.contMDiff_lift _
                  (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG)
                    (I' := I) (M := Q)
                    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff).prodMk
                  (contMDiff_proj _))
                (SmoothTwoForm.prod (symplecticForm 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E)
                  (MulAction.orbitRel.Quotient G Q)) β)) = η := by
  have := properSMul (IG := IG) (G := G) (I := I) (M := Q)
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  let := ProperSMul.orbitRelQuotientChartedSpace IG G I Q
  let := Subgroup.balancedProductQuotientChartedSpace IG I Q
    ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Subgroup.isManifold_balancedProductQuotient (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have := Bundle.Pullback.contMDiffVectorBundle
    (F := ProperSMul.QuotientModelSpace EG E →L[ℝ] ℝ)
    (E := fun x : MulAction.orbitRel.Quotient G Q ↦
      TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace EG E) x →L[ℝ] ℝ) (n := ∞)
    (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
      (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  have hρc' := Subgroup.contMDiff_balancedProductMk_one (I := IG) (I' := I) (M := Q)
    (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
  have hσ' := (Subgroup.isSubmersion_projContinuousMap_balancedProductQuotient (I := IG) (I' := I)
    (M := Q) (K := (Lie.coadjointRepresentation ℝ IG G).stabilizer c)).contMDiff
  have hσρ (q : Q) : BalancedProduct.projContinuousMap
      (G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)
      (q := Quotient.mk (MulAction.orbitRel G Q)) (fun g _ ↦ Quotient.sound ⟨g, rfl⟩)
      continuous_quotient_mk' (BalancedProduct.mk G q
        ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ IG G).stabilizer c)) =
      Quotient.mk (MulAction.orbitRel G Q) q :=
    BalancedProduct.projContinuousMap_mk _ _ _ _
  have hi := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
  have hz (z : h.levelSubMulAction c) :=
    (momentMap_eq_iff_of_ker_eq (ProperSMul.ker_mfderiv_quotientMk _) hα).1
      (h.mem_levelSubMulAction.1 z.property)
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  intro β hβ η hη
  -- The diffeomorphism composed with the orbit projection is the fibration reduction map into
  -- the pullback bundle over `Q ×_G O_c` on the level.
  exact mpullback_prod_symplecticForm_eq_of_comp_eq ProperSMul.isSubmersion_quotientMk hρc' hσ'
    hσρ hβ hi hz hp Quotient.mk_surjective hη _
    (associatedBundleReducedSpaceDiffeomorph_mk (h := h) hreg hn d (hαinv := hαinv) (hα := hα))

end ReducedSpace

end TauCeti.CotangentBundle
