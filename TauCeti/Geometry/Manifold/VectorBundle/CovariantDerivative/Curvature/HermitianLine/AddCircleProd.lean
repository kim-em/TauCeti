/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Loop
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.CircleProduct
public import TauCeti.Geometry.Manifold.Instances.AddCircle.RectangularLattice.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.SurfaceIntegral
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian lines on $`(\mathbb{R} / p\mathbb{Z}) \times Y` whose curvature has no circle component

Let $`Y` be a boundaryless manifold and $`X = (\mathbb{R} / p\mathbb{Z}) \times Y`, with the unit
vector field $`\partial_s = (1, 0)` of the circle factor. Let $`(V, J, \nabla)` be a Hermitian line
over $`X` with real curvature form $`f`, so that $`i F_\nabla = -f`, oriented as a complex line. If
$`\iota_{\partial_s} f = 0` and $`Y` is path-connected, then the first Chern class of $`V`, the
Euler class $`e(V)` of the oriented plane bundle $`V` read in $`H^2(X; \mathbb{Z})`, is pulled back
from $`Y` along the projection $`pr_2 : X \to Y`, every torsion class included
({name}`CovariantDerivative.IsHermitianLine`:
{forward (full := CovariantDerivative.IsHermitianLine.singularCohomologyValueMap_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero)}`singularCohomologyValueMap_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`).

This is rank-one Chern–Weil theory evaluated on tori, with no comparison of de Rham and singular
cohomology:

* $`f` pulls back to zero along the map $`(s, t) \mapsto (s, \gamma t)` of a torus, for every
  differentiable loop $`\gamma` of $`Y`
  ({name}`TauCeti.mpullback_prodMap_id_eq_zero_of_interior_eq_zero`);
* the curvature integral of a Hermitian line over a closed oriented surface $`g : N \to X` is
  $`\int_N g^* f = -2\pi \langle e(V), g_*[N] \rangle` ({name}`CovariantDerivative.IsHermitianLine`:
  {name (full := CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass)}`integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`).
  Applied to the Riemann surface $`N = \mathbb{C} / (p\mathbb{Z} + i\mathbb{Z})`, whose fundamental
  class is carried to $`-[\mathbb{R} / p\mathbb{Z}] \times [\mathbb{R} / \mathbb{Z}]` by
  $`[z] \mapsto ([\operatorname{Re} z], [\operatorname{Im} z])`
  ({name}`TauCeti.singularHomologyMap_rectangularLatticeQuotientDiffeomorph_intFundamentalClass`),
  this gives
  $`\langle e(V), [\mathbb{R} / p\mathbb{Z}] \times \gamma_*[\mathbb{R} / \mathbb{Z}] \rangle = 0`
  for every smooth loop $`\gamma`, and by Whitney approximation for every continuous loop
  ({name}`CovariantDerivative.IsHermitianLine`:
  {forward (full := CovariantDerivative.IsHermitianLine.singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero)}`singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero`);
* a class of $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` vanishing on all these tori is
  pulled back from $`Y`
  ({name}`TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker`).

For the unperturbed Seiberg–Witten equations on $`S^1 \times Y` with the product metric, the energy
identity gives $`\iota_{\partial_s} F_A = 0` for a solution whose curvature has
$`\int F_A \wedge F_A \ge 0` (see
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.DiracEnergy")}`TauCeti.SeibergWitten.interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`).
Read on the determinant line of the solution, the results here then say that its first Chern class
$`l` is pulled back from $`Y` integrally, not only in real cohomology; when the canonical class is
pulled back from $`Y`, so is the label $`e` with $`l = 2e - \kappa`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Product.Label")}`TauCeti.SeibergWitten.two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff`).

## Main results

* {name}`CovariantDerivative.IsHermitianLine`:
  {forward (full := CovariantDerivative.IsHermitianLine.singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero)}`singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero`:
  the first Chern class vanishes on
  $`[\mathbb{R} / p\mathbb{Z}] \times \gamma_*[\mathbb{R} / \mathbb{Z}]` for every loop $`\gamma` of
  $`Y`.
* {name}`CovariantDerivative.IsHermitianLine`:
  {forward (full := CovariantDerivative.IsHermitianLine.uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero)}`uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`
  and {name}`CovariantDerivative.IsHermitianLine`:
  {forward (full := CovariantDerivative.IsHermitianLine.singularCohomologyValueMap_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero)}`singularCohomologyValueMap_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero`:
  the first Chern class is pulled back from $`Y`, read with unit coefficients and in
  $`H^2(X; \mathbb{Z})`.

## References

* S. Baldridge, _Seiberg–Witten invariants, orbifolds, and circle actions_, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module TauCeti
open scoped ContDiff Manifold Real

namespace CovariantDerivative.IsHermitianLine


variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [IsManifold I ∞ Y]
  {p : ℝ} [Fact (0 < p)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓘(ℝ).prod I)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ F V]
  {cov : CovariantDerivative (𝓘(ℝ).prod I) F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : AddCircle p × Y, V x →L[ℝ] V x}

/- Cohomology with unit coefficients, the target of `TopCat.uliftIntegralCohomologyEquiv`, is taken
with the `ℤ`-linear structure `ModuleCat.instLinear` of a category of modules. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- *The first Chern class vanishes on the tori over loops.* Let $`(V, J, \nabla)` be a Hermitian
line over $`(\mathbb{R} / p\mathbb{Z}) \times Y`, oriented by {lean}`o` as a complex line, whose
real curvature form $`f` has no circle component, $`\iota_{\partial_s} f = 0`. Then its first Chern
class $`e(V) \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` vanishes on the class
$`[\mathbb{R} / p\mathbb{Z}] \times \gamma_*[S^1]` of the torus $`(s, t) \mapsto (s, \gamma t)`, for
every continuous loop $`\gamma : \mathbb{R} / \mathbb{Z} \to Y`. -/
theorem
    singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0)
    (γ : C(UnitAddCircle, Y)) :
    (TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2
        ((TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
          (o.eulerClass hL.finrank_eq_two))
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2 rfl
          (AddCircle.fundamentalClass p)
          (ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass 1))) = 0 := by
  -- Replace `γ` by a homotopic smooth loop.
  obtain ⟨γ', hγ', hγγ'⟩ := γ.exists_contMDiff_homotopic_of_isCompact_closure_range
    (I := 𝓘(ℝ)) (J := I) ⊤ (isCompact_range γ.continuous).closure
  rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 hγγ']
  -- The torus `ℂ ⧸ (pℤ + iℤ) ≃ (ℝ / pℤ) × (ℝ / ℤ)` with its complex orientation, mapped into
  -- `(ℝ / pℤ) × Y` by `(s, t) ↦ (s, γ' t)`.
  let Φ := rectangularLatticeQuotientDiffeomorph p 1 ∞
  let oN : Manifold.Orientation 𝓘(ℝ, ℂ) (ℂ ⧸ rectangularLattice p 1) (Fin 2) :=
    (complexManifoldOrientation ℂ (ℂ ⧸ rectangularLattice p 1)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
  have hγs : ContMDiff 𝓘(ℝ) I ∞ γ' := hγ'
  let g : C^∞⟮𝓘(ℝ, ℂ), ℂ ⧸ rectangularLattice p 1; 𝓘(ℝ).prod I, AddCircle p × Y⟯ :=
    ⟨Prod.map id γ' ∘ Φ, (contMDiff_id.prodMap hγs).comp Φ.contMDiff⟩
  -- By construction, `g` is `(s, t) ↦ (s, γ' t)` after `Φ`, as a function and as a continuous map.
  have hgΦ : (g : ℂ ⧸ rectangularLattice p 1 → AddCircle p × Y) = Prod.map id γ' ∘ Φ := rfl
  have hgc : ((ContinuousMap.id (AddCircle p)).prodMap γ').comp Φ.toHomeomorph.toContinuousMap =
      ContinuousMap.ofClass g := rfl
  -- The curvature form pulls back to zero on the torus.
  have hpull : mpullback 𝓘(ℝ, ℂ) (𝓘(ℝ).prod I) g (cov.lineCurvatureForm J) = 0 := by
    funext z
    rw [hgΦ, mpullback_comp_at (Φ.contMDiff.mdifferentiable (by simp) z)
        ((contMDiff_id.prodMap hγs).mdifferentiable (by simp) _),
      mpullback_prodMap_id_eq_zero_of_interior_eq_zero hι (hγs.mdifferentiable (by simp)),
      map_zero]
  -- So the Euler class vanishes on the image of the fundamental class of the torus.
  have h :=
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      Complex.finrank_real_complex oN hL o hJo g
  rw [hpull, integralTopForm_zero, zero_eq_neg] at h
  have h₀ := (mul_eq_zero.1 h).resolve_left (by positivity)
  have hcx : oN.toHomologicalOrientation Complex.finrank_real_complex =
      complexHomologicalOrientation (ℂ ⧸ rectangularLattice p 1) :=
    complexHomologicalOrientation_def.symm
  rw [hcx] at h₀
  -- The class of the torus is `g_*[N]` for the reversed complex orientation of `N`.
  have htorus :=
    singularHomologyMap_prodMap_comp_rectangularLatticeQuotientDiffeomorph_neg_intFundamentalClass
      p 1 γ' ∞
  rw [← htorus, hgc,
    ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map,
    TopCat.uliftIntegralCohomologyEquiv_apply]
  -- Evaluating with unit coefficients on `g_*[N]` is evaluating the class itself.
  refine (HomologicalOrientation.evalFundamentalClass_eq_singularKronecker_integralCohomologyEquiv
    _ _ _ _).symm.trans ?_
  rw [HomologicalOrientation.evalFundamentalClass_neg, LinearMap.neg_apply, neg_eq_zero,
    HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap,
    integralCoeffIso_hom_apply]
  exact_mod_cast h₀

attribute [local instance 1100] ModuleCat.instLinear in
/-- *A Hermitian line whose curvature has no circle component has a first Chern class pulled back
from {lean}`Y`, read with unit coefficients.* Let {lean}`Y` be path-connected and $`(V, J, \nabla)`
a Hermitian line over $`(\mathbb{R} / p\mathbb{Z}) \times Y`, oriented by {lean}`o` as a complex
line, whose real curvature form $`f` satisfies $`\iota_{\partial_s} f = 0`. Then its first Chern
class, read in $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` with unit coefficients, is
pulled back from {lean}`Y` along the projection, two-torsion included. -/
theorem
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    [PathConnectedSpace Y] (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0) :
    (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 (o.eulerClass hL.finrank_eq_two) ∈
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ))
        (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p)) (TopCat.of Y)) 2).hom :=
  (TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker _).2
    (singularKronecker_uliftIntegralCohomologyEquiv_eulerClass_singularHomologyCrossBilinear_eq_zero
      hL o hJo hι)

/-- *A Hermitian line whose curvature has no circle component has a first Chern class pulled back
from {lean}`Y`.* Let {lean}`Y` be path-connected and $`(V, J, \nabla)` a Hermitian line over
$`(\mathbb{R} / p\mathbb{Z}) \times Y`, oriented by {lean}`o` as a complex line, whose real
curvature form $`f` (with $`i F_\nabla = -f`) satisfies $`\iota_{\partial_s} f = 0`. Then its first
Chern class $`e(V) \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` is the pullback along
the projection $`pr_2` of a class of $`H^2(Y; \mathbb{Z})`, two-torsion included. -/
theorem
    singularCohomologyValueMap_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
    [PathConnectedSpace Y]
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    (hι : RoughForm.interior (I := 𝓘(ℝ).prod I) (M := AddCircle p × Y) (F := ℝ)
      (fun _ ↦ ((1 : ℝ), (0 : E))) (cov.lineCurvatureForm J) = 0) :
    (TopCat.of (AddCircle p × Y)).singularCohomologyValueMap ℤ uliftIntIso.hom 2
        (o.eulerClass hL.finrank_eq_two) ∈
      LinearMap.range (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.snd : C(AddCircle p × Y, Y))) 2).hom := by
  obtain ⟨b, hb⟩ :=
    uliftIntegralCohomologyEquiv_eulerClass_mem_range_singularCohomologyMap_snd_of_interior_eq_zero
      hL o hJo hι
  refine ⟨((TopCat.of Y).integralCohomologyEquiv 2).symm b,
    ((TopCat.of (AddCircle p × Y)).integralCohomologyEquiv 2).injective ?_⟩
  rw [TopCat.integralCohomologyEquiv_naturality, LinearEquiv.apply_symm_apply]
  refine hb.trans ?_
  -- The two identifications `ULift ℤ ≅ ℤ` of the values agree.
  rw [TopCat.uliftIntegralCohomologyEquiv_apply, ← uliftIntIso_hom_eq_integralCoeffIso_hom]

end CovariantDerivative.IsHermitianLine
