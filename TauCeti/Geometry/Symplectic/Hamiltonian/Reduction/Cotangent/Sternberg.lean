/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.Quotient.OrbitProjection
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Fibration
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sternberg form on the orbit bundle of cotangent reduction

Let a Lie group $`G` act smoothly, freely and properly on a manifold $`Q`, with orbit projection
$`\rho : Q \to Q / G`, and fix a value $`c \in \mathfrak{g}^*` with coadjoint stabilizer $`G_c`. The
fibration version of cotangent reduction
({module}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Fibration`) describes the
reduced space $`\mu^{-1}(c) / G_c` of $`T\cdot Q` through the orbit space $`Q / G_c`, which fibres
over $`Q / G` with fibre the coadjoint orbit $`G / G_c` of $`c`: it is the _orbit bundle_
$`Q \times_G O_c = Q / G_c`. The coadjoint stabilizer is closed
({name}`TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation`), so $`Q / G_c` is a smooth
manifold ({name}`Subgroup.orbitRelQuotientChartedSpaceOfIsClosed`), fibred over $`Q / G` by a
submersion ({name}`Subgroup.isSubmersion_orbitRelQuotientMap`). This file studies the two-form
$`\beta_c` on it that enters the reduced symplectic form.

* *The form $`\beta_c`.* Let $`\alpha` be a one-form on $`Q` that pairs every fundamental vector
  field with $`-c`, $`\alpha(\xi_Q) = -c(\xi)`, and is invariant under $`G_c`, such as the pairing
  $`\langle c, A\rangle` with a principal connection $`A`. Then $`d\alpha` is the pullback
  $`\rho_c^* \beta_c` of a unique closed two-form $`\beta_c` on $`Q / G_c`
  ({name}`Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ`). Unlike the magnetic
  term at a coadjoint-fixed value, $`d\alpha` does not descend to $`Q / G` in general: it is not
  horizontal for the $`G`-orbits.
* *The fibres.* Along the fibres of $`Q / G_c \to Q / G`, the form $`\beta_c` is minus the
  Kirillov–Kostant–Souriau form of the orbit of $`c`. The tangent spaces of the fibres at
  $`\rho_c q` are spanned by the images $`d\rho_c(\xi_Q)` of the fundamental vector fields
  ({name}`Subgroup.ker_mfderiv_orbitRelQuotientMap`), and

  $`\beta_c(d\rho_c(\xi_Q), d\rho_c(\eta_Q)) = -c([\xi, \eta])`

  ({name}`Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField`), since
  $`d\alpha(\xi_Q, \eta_Q) = -c([\xi, \eta])` for any one-form with $`\alpha(\zeta_Q) = -c(\zeta)`.
  The coadjoint orbit is identified with a fibre by $`\operatorname{Ad}^*_g c \mapsto [g^{-1} q]`,
  whose differential sends the orbit generator $`\xi \cdot c` to $`-d\rho_c(\xi_Q)`, so the
  restriction of $`\beta_c` to a fibre is the pullback of $`-\omega_{\mathrm{KKS}}`, where
  $`\omega_{\mathrm{KKS}}(\xi \cdot c, \eta \cdot c) = c([\xi, \eta])` is
  {name (scope := "TauCeti.Algebra.Lie.Coadjoint")}`Module.Dual.kksForm`. In particular $`\beta_c`
  vanishes along the fibres exactly when $`c` vanishes on $`[\mathfrak{g}, \mathfrak{g}]`.
* *The reduced form.* On the level $`\mu^{-1}(c)`, the fibration reduction map
  $`z \mapsto (\Phi z, \rho_c(\pi z))` into $`T\cdot(Q / G) \times Q / G_c` pulls the form
  $`\mathrm{pr}_1^* \omega + \mathrm{pr}_2^* \beta_c` back to the canonical symplectic form of
  $`T\cdot Q`
  ({forward}`ProperSMul.mpullback_fibrationReductionMap_quotientMk_comp_prod_symplecticForm`).
  Restricted to the fibre product $`T^*(Q / G) \times_{Q / G} Q / G_c`, the image of the level, this
  is the Sternberg form of the orbit bundle pulled back to $`T\cdot(Q / G)`. For a σ-compact $`Q`
  such an $`\alpha`, hence such a $`\beta_c`, exists for every value $`c`, and then $`\beta_c` is
  minus the Kirillov–Kostant–Souriau form along the fibres
  ({forward}`ProperSMul.exists_isClosed_and_mpullback_fibrationReductionMap_comp_prod_symplecticForm`).

## Main results

* {forward}`ProperSMul.contMDiff_fibrationReductionMap_quotientMk_comp`: the fibration reduction map
  is smooth along smooth families in the level.
* {forward}`ProperSMul.mpullback_fibrationReductionMap_quotientMk_comp_prod_symplecticForm`,
  {forward}`ProperSMul.exists_isClosed_and_mpullback_fibrationReductionMap_comp_prod_symplecticForm`:
  the fibration reduction map pulls $`\mathrm{pr}_1^* \omega + \mathrm{pr}_2^* \beta_c` back to the
  canonical form along the level.

## References

* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3
  (cotangent bundle reduction, bundle version, and the Sternberg form).
* Shlomo Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold

namespace ProperSMul

open TauCeti TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] {G : Type*}
  [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {c : Module.Dual ℝ (GroupLieAlgebra IG G)}
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- *The fibration reduction map is smooth along smooth families in the level.* For a one-form
{lean}`α` pairing every fundamental vector field with $`-c`, the fibration reduction map of the
orbit projections of {lean}`G` and of $`G_c` is smooth along every smooth family {lean}`f` of
covectors in the level $`\mu^{-1}(c)`. -/
theorem contMDiff_fibrationReductionMap_quotientMk_comp {α : SmoothForm I Q ℝ 1}
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) {f : X → CotangentBundle I Q}
    (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f) (hfc : ∀ x, momentMap IG G (f x) = c) :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ContMDiff IX ((𝓘(ℝ, QuotientModelSpace EG E).prod
        𝓘(ℝ, QuotientModelSpace EG E →L[ℝ] ℝ)).prod
        𝓘(ℝ, QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)) ∞
      (fibrationReductionMap I 𝓘(ℝ, QuotientModelSpace EG E)
        (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        α ∘ f) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let _ := orbitRelQuotientChartedSpace IG G I Q
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  -- On the level, `p + α_q` vanishes on the orbit directions, the vertical vectors of `ρ`.
  exact contMDiff_fibrationReductionMap_comp isSubmersion_quotientMk
    (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff hf
    (fun x ↦ (momentMap_eq_iff_of_ker_eq (ker_mfderiv_quotientMk _) hα).1 (hfc x)) le_rfl

variable [IsManifold IX ∞ X]

/-- *The reduced form of the fibration version of cotangent reduction.* Let {lean}`α` be a one-form
on {lean}`Q` pairing every fundamental vector field with $`-c`, and $`\beta_c` a two-form on the
orbit bundle $`Q / G_c` with $`\rho_c^* \beta_c = d\alpha`. Along every smooth family {lean}`f` in
the level $`\mu^{-1}(c)`, the fibration reduction map $`z \mapsto (\Phi z, \rho_c(\pi z))` pulls the
form $`\mathrm{pr}_1^* \omega + \mathrm{pr}_2^* \beta_c` of $`T\cdot(Q / G) \times Q / G_c` back to
the canonical symplectic form of $`T\cdot Q`. -/
theorem mpullback_fibrationReductionMap_quotientMk_comp_prod_symplecticForm
    {α : SmoothForm I Q ℝ 1} (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ∀ {β : SmoothTwoForm 𝓘(ℝ, QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q)},
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
            (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff β =
        mextDerivₗ I 1 α →
      ∀ {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
        (hfc : ∀ x, momentMap IG G (f x) = c),
        SmoothForm.mpullback _ (contMDiff_fibrationReductionMap_quotientMk_comp hα hf hfc)
            (SmoothTwoForm.prod (symplecticForm 𝓘(ℝ, QuotientModelSpace EG E)
              (MulAction.orbitRel.Quotient G Q)) β) =
          SmoothForm.mpullback f hf (symplecticForm I Q) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let _ := orbitRelQuotientChartedSpace IG G I Q
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  intro β hβ f hf hfc
  exact CotangentBundle.mpullback_fibrationReductionMap_comp_prod_symplecticForm
    isSubmersion_quotientMk (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I)
      (M := Q) (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff hβ
    hf fun x ↦ (momentMap_eq_iff_of_ker_eq (ker_mfderiv_quotientMk _) hα).1 (hfc x)

/-- *The form of the orbit bundle exists at every value.* For a free proper action on a σ-compact
manifold {lean}`Q` and any $`c \in \mathfrak{g}^*`, there are a $`G_c`-invariant one-form $`\alpha`
pairing every fundamental vector field with $`-c` and a closed two-form $`\beta_c` on the orbit
bundle $`Q / G_c` with $`\rho_c^* \beta_c = d\alpha`. Along the fibres of $`Q / G_c \to Q / G`,
$`\beta_c` is minus the Kirillov–Kostant–Souriau form, and along every smooth family in the level
$`\mu^{-1}(c)` the fibration reduction map pulls $`\mathrm{pr}_1^* \omega + \mathrm{pr}_2^* \beta_c`
back to the canonical symplectic form of $`T\cdot Q`. The one-form $`\alpha` is the pairing
$`\langle c, A\rangle` with a principal connection $`A` of the bundle of orbits. -/
theorem exists_isClosed_and_mpullback_fibrationReductionMap_comp_prod_symplecticForm
    [SigmaCompactSpace Q] :
    letI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI := Lie.isClosed_stabilizer_coadjointRepresentation IG c
    letI := orbitRelQuotientChartedSpace IG G I Q
    letI := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    haveI := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
    ∃ (α : SmoothForm I Q ℝ 1) (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ)
      (β : SmoothTwoForm 𝓘(ℝ, QuotientModelSpace (Lie.lieSubalgebraOfSubgroup (I := IG)
          ((Lie.coadjointRepresentation ℝ IG G).stabilizer c)).toSubmodule E)
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q)),
      (∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
        SmoothForm.mpullback (fun x : Q ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := IG) g)
          α = α) ∧
      SmoothForm.mpullback
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
            (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).contMDiff β =
        mextDerivₗ I 1 α ∧
      β.IsClosed ∧
      (∀ (q : Q) (ξ η : GroupLieAlgebra IG G),
        β.eval₂ (Quotient.mk _ q)
            (mfderiv I _ (Quotient.mk _) q (fundamentalVectorField I ξ q))
            (mfderiv I _ (Quotient.mk _) q (fundamentalVectorField I η q)) =
          -c ⁅ξ, η⁆) ∧
      ∀ {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
        (hfc : ∀ x, momentMap IG G (f x) = c),
        SmoothForm.mpullback _ (contMDiff_fibrationReductionMap_quotientMk_comp hα hf hfc)
            (SmoothTwoForm.prod (symplecticForm 𝓘(ℝ, QuotientModelSpace EG E)
              (MulAction.orbitRel.Quotient G Q)) β) =
          SmoothForm.mpullback f hf (symplecticForm I Q) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have := Lie.isClosed_stabilizer_coadjointRepresentation IG c
  let _ := orbitRelQuotientChartedSpace IG G I Q
  let _ := Subgroup.orbitRelQuotientChartedSpaceOfIsClosed IG I Q
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  have := Subgroup.isManifold_orbitRelQuotientOfIsClosed (I := IG) (I' := I) (M := Q)
    (Lie.isClosed_stabilizer_coadjointRepresentation IG c)
  -- The one-form `⟨c, A⟩` of a connection form `A`, and the form it induces on `Q ⧸ G_c`.
  obtain ⟨α, hαinv, hα⟩ :=
    exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg (I' := I) (M := Q) c
  obtain ⟨β, hβ, -⟩ :=
    Subgroup.existsUnique_mpullback_orbitRelQuotientMk_eq_mextDerivₗ (a := -c) hαinv hα
  -- `β_c` is closed, since its pullback `dα` along the surjective submersion `ρ_c` is.
  have hβc : β.IsClosed := by
    rw [← (Subgroup.isSubmersion_orbitRelQuotientMkOfIsClosed (I := IG) (I' := I) (M := Q)
      (Lie.isClosed_stabilizer_coadjointRepresentation IG c)).isClosed_mpullback_iff
      Quotient.mk_surjective, hβ]
    exact SmoothForm.isClosed_mextDerivₗ α
  exact ⟨α, hα, β, hαinv, hβ, hβc,
    Subgroup.eval₂_mfderiv_orbitRelQuotientMk_fundamentalVectorField (a := -c) hα hβ,
    fun hf hfc ↦ mpullback_fibrationReductionMap_quotientMk_comp_prod_symplecticForm hα hβ hf hfc⟩

end ProperSMul
