/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.SecondCohomology
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.EmbeddedTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.FirstChernClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical class of a symplectic suspension

Let $`\varphi` be an orientation-preserving diffeomorphism of a closed connected oriented surface
$`M`, let $`Y_{\varphi}` be its smooth mapping torus, with vertical bundle $`V`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` carry the block almost complex
structure $`J` ({name}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`) descended from
a periodic, seam-compatible family $`K` of almost complex structures on $`TM` inducing the
orientation of $`M`. The canonical line of $`(X_{\varphi}, J)` is the dual of the complex
determinant line of $`(T X_{\varphi}, J)`, so its first Chern class is the *canonical class*
$`\kappa = -c_1(T X_{\varphi}, J)`. This file defines it as an integral class,
$`\kappa \in H^2(X_{\varphi}; \mathbb{Z})`
({forward}`TauCeti.SmoothMappingTorus.suspensionCanonicalClass`): the first Chern class lives in
cohomology with values in {lean}`ULift ℤ`, and its values are changed along {lean}`ULift ℤ ≅ ℤ`
({name}`TopCat.singularCohomologyValueMap`) to land in {name}`TopCat.integralCohomology`, where the
integral cup product and the intersection pairing live.

Since $`c_1(T X_{\varphi}, J) = pr_2^* e(V)`
({name}`TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`), the canonical
class is pulled back from $`Y_{\varphi}`
({forward}`TauCeti.SmoothMappingTorus.suspensionCanonicalClass_eq`), and it evaluates on the image
of each fibre inclusion $`x \mapsto ([s], [t, x])` to $`-\chi(M)`, which is $`2g - 2` for a surface
of genus $`g` ({forward}`TauCeti.SmoothMappingTorus.evalFundamentalClass_suspensionCanonicalClass`).

*The canonical class modulo torsion.* When $`\det(1 - \varphi_*) \neq 0` on $`H_1(M; \mathbb{Z})`,
so that $`b_1(Y_{\varphi}) = 1`, a class of $`H^2(Y_{\varphi}; \mathbb{Z})` is determined modulo
torsion by its pairing with the fibre class $`\iota_*[M]` ({name}`TauCeti.SmoothMappingTorus`.
{name (full := TauCeti.SmoothMappingTorus.isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero)}`isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero`).
So for every $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre class, the
canonical class is $`\kappa = (2g - 2)\, pr_2^* v` modulo torsion
({forward}`TauCeti.SmoothMappingTorus.isOfFinAddOrder_suspensionCanonicalClass_sub_smul`). This is
the form in which the line labels and chambers of the suspension
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber")}`TauCeti.SmoothMappingTorus.apply_self_sub_apply_canonical_eq`
and the other results of {module -checked}`TauCeti.Geometry.Symplectic.Manifold.Suspension.Chamber`)
and its Seiberg–Witten wall class
({module -checked}`TauCeti.Geometry.Symplectic.Manifold.Suspension.WallClass`) take the canonical
class.

*The cross summand and orbit tori.* The projection $`pr_2` kills every cross product
$`\alpha \times c` of a class $`\alpha \in H_1(\mathbb{R} / \mathbb{Z}; \mathbb{Z})` with a class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`, and $`\kappa` is pulled back along $`pr_2`, so $`\kappa`
evaluates to zero on every class of $`H_2(X_{\varphi}; \mathbb{Z})` which, read with chain
coefficients $`\mathbb{Z}`, is such a cross product ({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear)}`singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear`).
For a periodic point $`x` of least period $`d > 0`, the orbit torus
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` over its closed orbit $`\gamma` is an embedded
pseudoholomorphic curve whose class, read with chain coefficients $`\mathbb{Z}`, is minus the cross
product $`[\mathbb{R} / \mathbb{Z}] \times [\gamma]` ({name}`TauCeti.SmoothMappingTorus`.
{name (full := TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus_suspensionAlmostComplexStructure)}`uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus_suspensionAlmostComplexStructure`).
So $`\kappa` evaluates to zero on the class of every orbit torus
({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.singularKronecker_suspensionCanonicalClass_embeddedCurveClass_range_orbitTorus_eq_zero)}`singularKronecker_suspensionCanonicalClass_embeddedCurveClass_range_orbitTorus_eq_zero`).
This is the condition $`\kappa \cdot [C] = 0` under which Taubes's count admits the torus $`C` with
multiplicities above one.

*Naturality.* A family $`g t : M \to N` with $`\psi \circ g (t + 1) = g t \circ \varphi`, jointly
$`C^1` and orientation-preserving, induces $`G : Y_{\varphi} \to Y_{\psi}`,
$`[t, x] \mapsto [t, g t x]`, which matches the vertical Euler classes
({name}`TauCeti.SmoothMappingTorus.eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily`).
Since $`\kappa = -pr_2^* e(V)` on both sides, $`id \times G` pulls the canonical class of
$`X_{\psi}` back to that of $`X_{\varphi}`, torsion included, whatever families $`K` and $`K'`
induce the orientations
({forward}`TauCeti.SmoothMappingTorus.singularCohomologyMap_prodMap_mapFamily_suspensionCanonicalClass`).
In particular the diffeomorphism induced by a diffeotopy $`\Phi` with
$`\psi \circ \Phi_1 = \varphi`, which realizes a perturbation of the monodromy within its isotopy
class, keeps the canonical class ({name}`TauCeti.SmoothMappingTorus`.
{forward (full := TauCeti.SmoothMappingTorus.singularCohomologyMap_prodMap_congrDiffeotopy_suspensionCanonicalClass)}`singularCohomologyMap_prodMap_congrDiffeotopy_suspensionCanonicalClass`).

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.suspensionCanonicalClass`: the canonical class
  $`\kappa = -c_1(T X_{\varphi}, J)` of a symplectic suspension, in integral cohomology.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.suspensionCanonicalClass_eq`: $`\kappa` is the pullback along
  $`pr_2 : X_{\varphi} \to Y_{\varphi}` of minus the Euler class of the vertical bundle, with values
  in $`\mathbb{Z}`.
* {forward}`TauCeti.SmoothMappingTorus.evalFundamentalClass_suspensionCanonicalClass`: $`\kappa`
  evaluates on the image of each fibre inclusion to $`-\chi(M)`.
* {forward}`TauCeti.SmoothMappingTorus.isOfFinAddOrder_suspensionCanonicalClass_sub_smul`: if
  $`b_1(Y_{\varphi}) = 1`, then $`\kappa - (2g - 2)\, pr_2^* v` has finite order for every
  $`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre class.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear)}`singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear`:
  $`\kappa` evaluates to zero on the cross summand
  $`H_1(\mathbb{R} / \mathbb{Z}; \mathbb{Z}) \times H_1(Y_{\varphi}; \mathbb{Z})`.
* {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.singularKronecker_suspensionCanonicalClass_embeddedCurveClass_range_orbitTorus_eq_zero)}`singularKronecker_suspensionCanonicalClass_embeddedCurveClass_range_orbitTorus_eq_zero`:
  $`\kappa` evaluates to zero on the class of every orbit torus.
* {forward}`TauCeti.SmoothMappingTorus.singularCohomologyMap_prodMap_mapFamily_suspensionCanonicalClass`,
  {name}`TauCeti.SmoothMappingTorus`.
  {forward (full := TauCeti.SmoothMappingTorus.singularCohomologyMap_prodMap_congrDiffeotopy_suspensionCanonicalClass)}`singularCohomologyMap_prodMap_congrDiffeotopy_suspensionCanonicalClass`:
  maps of mapping tori induced by orientation-preserving families, for instance by diffeotopies,
  pull the canonical class back to the canonical class.

## References

* C. H. Taubes, _The Seiberg–Witten and Gromov invariants_, Math. Res. Lett. 2 (1995), 221–238.
* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic &
  Geometric Topology 5 (2005), 301–354, Section 2 (the symplectic form
  $`ds \land dt + \omega_{\varphi}` and its almost complex structures).
-/

public noncomputable section

open Bundle CategoryTheory HomologicalComplex Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Manifold.Orientation

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) p.2)}
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace 𝓘(ℝ, E) p.2),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 (K p v) =
      K (p.1 + (0, 1), φ.symm p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 v))
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)]

/-- *The canonical class of a symplectic suspension*:
$`\kappa = -c_1(T X_{\varphi}, J) \in H^2(X_{\varphi}; \mathbb{Z})`, the first Chern class of the
canonical line of $`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` with the block
almost complex structure $`J` descended from {lean}`K`, as an integral class. The first Chern class
of $`(T X_{\varphi}, J)` has values in {lean}`ULift ℤ`; they are changed along {lean}`ULift ℤ ≅ ℤ`.
-/
def suspensionCanonicalClass :
    (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).integralCohomology 2 :=
  -(TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).singularCohomologyValueMap ℤ uliftIntIso.hom 2
    (firstChernClass G ((suspensionAlmostComplexStructure φ hK hs ht).toContMDiff
      ⊤).toContinuousComplexStructure.Fiber)

theorem suspensionCanonicalClass_def :
    suspensionCanonicalClass hK hs ht G =
      -(TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).singularCohomologyValueMap ℤ
        uliftIntIso.hom 2 (firstChernClass G
          ((suspensionAlmostComplexStructure φ hK hs ht).toContMDiff
            ⊤).toContinuousComplexStructure.Fiber) :=
  (rfl)

/-- *The canonical class is pulled back from the mapping torus.* If every $`K_p` induces the
orientation {lean}`o` of {lean}`M`, preserved by {lean}`φ`, the canonical class of the suspension is
the pullback along $`pr_2 : X_{\varphi} \to Y_{\varphi}` of minus the Euler class of the vertical
bundle of $`Y_{\varphi}`, with its values changed from {lean}`ULift ℤ` to $`\mathbb{Z}`:
$`\kappa = -pr_2^* e(V)`. -/
theorem suspensionCanonicalClass_eq {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)}
    (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hE : finrank ℝ E = 2)
    (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    suspensionCanonicalClass hK hs ht G =
      TopCat.singularCohomologyMap (TopCat.ofHom
          (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) 2
        (-(TopCat.of (SmoothMappingTorus φ)).singularCohomologyValueMap ℤ uliftIntIso.hom 2
          ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hE]))) := by
  rw [suspensionCanonicalClass_def, firstChernClass_suspensionAlmostComplexStructure G hφ hE hKo,
    TopCat.singularCohomologyValueMap_singularCohomologyMap_apply, map_neg]

/-- *The canonical number of a symplectic suspension on a fibre.* If every $`K_p` induces the
orientation {lean}`o` of the compact surface {lean}`M`, preserved by {lean}`φ`, the canonical class
of the suspension evaluates on the image of the fundamental class of {lean}`M` under each fibre
inclusion $`x \mapsto ([s], [t, x])` to $`-\chi(M)`, which is $`2g - 2` for a surface of genus $`g`.
-/
theorem evalFundamentalClass_suspensionCanonicalClass [CompactSpace M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2) (s t : ℝ) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
        ⟨fun x ↦ ((s : UnitAddCircle), mk φ t x),
          continuous_const.prodMk (contMDiff_mk φ t).continuous⟩
        (suspensionCanonicalClass hK hs ht G) =
      -eulerChar M := by
  rw [suspensionCanonicalClass_def, map_neg,
    HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap, uliftIntIso_hom_apply,
    evalFundamentalClass_firstChernClass_suspensionAlmostComplexStructure G hφ hE hKo]

/-- *The canonical class of a symplectic suspension modulo torsion.* Let {lean}`φ` be an
orientation-preserving diffeomorphism of a closed connected oriented surface {lean}`M` of genus
{lean}`g`, $`\chi(M) = 2 - 2g`, with $`\det(1 - \varphi_*) \neq 0` on $`H_1(M; \mathbb{Z})`, so that
$`b_1(Y_{\varphi}) = 1`, and let every $`K_p` induce the orientation of {lean}`M`. For every class
$`v \in H^2(Y_{\varphi}; \mathbb{Z})` pairing to one with the fibre class $`\iota_*[M]`, the
canonical class of the suspension is $`\kappa = (2g - 2)\, pr_2^* v` modulo torsion. -/
theorem isOfFinAddOrder_suspensionCanonicalClass_sub_smul [CompactSpace M] [ConnectedSpace M]
    [Module.Free ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
    [Module.Finite ℤ ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)).homology 1)]
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
    (hdet : (LinearMap.id - (homologyMap (MappingTorus.monodromyChainMap φ.toHomeomorph
      (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0)
    {v : (TopCat.of (SmoothMappingTorus φ)).integralCohomology 2}
    (hv : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
      (fiberInclusion φ) v = 1)
    {g : ℤ} (hg : (haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M; eulerChar M) = 2 - 2 * g) :
    IsOfFinAddOrder (suspensionCanonicalClass hK hs ht G - (2 * g - 2) •
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.snd :
        C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) 2 v) := by
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  set eV := (verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hE])
  set κY := -(TopCat.of (SmoothMappingTorus φ)).singularCohomologyValueMap ℤ uliftIntIso.hom 2 eV
  -- On `Y_φ`, the class `κ_Y - (2g - 2) v` pairs to `-χ(M) - (2g - 2) = 0` with the fibre class,
  -- so it has finite order.
  have hfib : (o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ ℤ)
      (fiberInclusion φ) κY = -eulerChar M := by
    have hincl : fiberInclusion φ = ⟨mk φ 0, (contMDiff_mk φ 0).continuous⟩ :=
      ContinuousMap.ext fiberInclusion_apply
    rw [map_neg, HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap,
      uliftIntIso_hom_apply, hincl, evalFundamentalClass_mk_eulerClass_verticalOrientation hφ hE 0]
  have hY : IsOfFinAddOrder (κY - (2 * g - 2) • v) := by
    refine isOfFinAddOrder_of_evalFundamentalClass_fiberInclusion_eq_zero hφ hE hdet ?_
    rw [map_sub, map_zsmul, hfib, hv, hg]
    simp only [smul_eq_mul, mul_one]
    ring
  -- Its pullback along `pr₂` is `κ - (2g - 2) pr₂^* v`.
  have h := (TopCat.singularCohomologyMap (TopCat.ofHom
    (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) 2).hom
      |>.toAddMonoidHom.isOfFinAddOrder hY
  rwa [LinearMap.toAddMonoidHom_coe, map_sub, map_zsmul,
    ← suspensionCanonicalClass_eq hK hs ht G hφ hE hKo] at h

/-- *The canonical class vanishes on the cross summand.* If every $`K_p` induces the orientation
{lean}`o` of {lean}`M`, preserved by {lean}`φ`, then the canonical class $`\kappa` of the suspension
evaluates to zero on every class $`A \in H_2(X_{\varphi}; \mathbb{Z})` which, read with chain
coefficients $`\mathbb{Z}`, is a cross product $`\alpha \times c` of a class
$`\alpha \in H_1(\mathbb{R} / \mathbb{Z}; \mathbb{Z})` with a class
$`c \in H_1(Y_{\varphi}; \mathbb{Z})`: $`\kappa` is pulled back along $`pr_2`, which kills such a
cross product. -/
theorem singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
    {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    {α : ((singularChains ℤ).obj (TopCat.of UnitAddCircle)).homology 1}
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hA : (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl α c) :
    ((TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).singularKronecker ℤ 2
        (suspensionCanonicalClass hK hs ht G)).hom A = 0 := by
  rw [suspensionCanonicalClass_eq hK hs ht G hφ hE hKo, TopCat.singularKronecker_naturality,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Read with chain coefficients `ℤ`, the class is a cross product, which `pr₂` kills.
  have hcross : ContinuousMap.singularHomologyMap ℤ 2
      (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) =
        0 := by
    rw [hA, TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero ℤ (n := 2) rfl
      one_ne_zero]
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hcross
  -- So the image of the class under `pr₂`, with coefficients `ULift ℤ`, vanishes.
  exact (congrArg _ ((homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom _ 2 _).2 hcross)).trans
    (map_zero _)

/-- *The canonical class vanishes on orbit tori.* If every $`K_p` induces the orientation {lean}`o`
of {lean}`M`, preserved by {lean}`φ`, then for a periodic point {lean}`x` of least period $`d > 0`,
the canonical class $`\kappa` of the suspension evaluates to zero on the class of the orbit torus
$`(\mathbb{R} / \mathbb{Z}) \times \gamma` over the closed orbit $`\gamma` of {lean}`x`, an embedded
pseudoholomorphic curve for the block almost complex structure:
$`\kappa \cdot [(\mathbb{R} / \mathbb{Z}) \times \gamma] = 0`. -/
theorem singularKronecker_suspensionCanonicalClass_embeddedCurveClass_range_orbitTorus_eq_zero
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2) {d : ℕ}
    {x : M} (hx : Function.IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]
    (hmin : Function.minimalPeriod φ x = d) :
    ((TopCat.of (UnitAddCircle × SmoothMappingTorus φ)).singularKronecker ℤ 2
        (suspensionCanonicalClass hK hs ht G)).hom
      (embeddedCurveClass (suspensionAlmostComplexStructure φ hK hs ht)
        (Set.range (orbitTorus φ hx))) = 0 :=
  -- Read with chain coefficients `ℤ`, the class of the orbit torus is the cross product
  -- `[ℝ / ℤ] × (-[γ])`.
  singularKronecker_suspensionCanonicalClass_eq_zero_of_eq_singularHomologyCrossBilinear hK hs ht G
    hφ hE hKo (c := -closedOrbitHomologyClass hx)
    ((uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus_suspensionAlmostComplexStructure
      hx hmin).trans (by rw [orbitTorusHomologyClass_def, map_neg]))

/-- *Naturality of the canonical class.* Let {lean}`ψ` be an orientation-preserving diffeomorphism
of a second oriented surface {lean}`N`, with a periodic, seam-compatible family {lean}`K'` of almost
complex structures inducing its orientation, and let $`g t : M \to N` be a family with
$`\psi \circ g (t + 1) = g t \circ \varphi`, jointly $`C^1` in $`(t, x)`, each member preserving
orientation. Then the map $`id \times G` of the suspensions, where $`G : Y_{\varphi} \to Y_{\psi}`
is $`[t, x] \mapsto [t, g t x]`, pulls the canonical class of $`X_{\psi}` back to the canonical
class of $`X_{\varphi}`, torsion included. Both are pulled back from the vertical Euler classes,
which {lean}`G` matches
({name}`TauCeti.SmoothMappingTorus.eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily`).
For the diffeomorphism induced by a diffeotopy ({name}`TauCeti.SmoothMappingTorus.congrDiffeotopy`)
this says that a perturbation of the monodromy within its isotopy class keeps the canonical label.
-/
theorem singularCohomologyMap_prodMap_mapFamily_suspensionCanonicalClass
    {E' N : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace N] [ChartedSpace E' N] [T2Space N] [LocallyCompactSpace N]
    [IsManifold 𝓘(ℝ, E') ∞ N] {ψ : N ≃ₘ⟮𝓘(ℝ, E'), 𝓘(ℝ, E')⟯ N}
    {K' : ∀ p : (ℝ × ℝ) × N, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E') p.2)}
    (hK' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E')) (𝓘(ℝ, E').prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      (fun p ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace 𝓘(ℝ, E') y →L[ℝ] TangentSpace 𝓘(ℝ, E') y)
        p.2 (K' p).toLinearMap.toContinuousLinearMap))
    (hs' : ∀ p : (ℝ × ℝ) × N, K' (p.1 + (1, 0), p.2) = K' p)
    (ht' : ∀ (p : (ℝ × ℝ) × N) (v : TangentSpace 𝓘(ℝ, E') p.2),
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm p.2 (K' p v) =
        K' (p.1 + (0, 1), ψ.symm p.2) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.symm p.2 v))
    [Fact (finrank ℝ (ℝ × (ℝ × E')) = 2 * finrank ℂ G)]
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} {o' : Manifold.Orientation 𝓘(ℝ, E') N (Fin 2)}
    (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hψ : ∀ y, IsOrientationPreservingAt o' o' ψ y)
    (hE : finrank ℝ E = 2) (hE' : finrank ℝ E' = 2)
    (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
    (hKo' : ∀ p, (K' p).orientation hE' = o'.orientationAt p.2) {g : ℝ → M → N}
    (h : ∀ t x, ψ (g (t + 1) x) = g t (φ x))
    (hg : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 fun p : ℝ × M ↦ g p.1 p.2)
    (hgo : ∀ t x, IsOrientationPreservingAt o o' (g t) x) :
    TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id UnitAddCircle).prodMap
        ⟨mapFamily φ ψ g h, continuous_mapFamily φ ψ g h hg.continuous⟩)) 2
        (suspensionCanonicalClass hK' hs' ht' G) =
      suspensionCanonicalClass hK hs ht G := by
  let Gc : C(SmoothMappingTorus φ, SmoothMappingTorus ψ) :=
    ⟨mapFamily φ ψ g h, continuous_mapFamily φ ψ g h hg.continuous⟩
  -- `id × G` followed by `pr₂` is `pr₂` followed by `G`.
  have hsnd : TopCat.ofHom ((ContinuousMap.id UnitAddCircle).prodMap Gc) ≫
      TopCat.ofHom (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus ψ,
        SmoothMappingTorus ψ)) =
      TopCat.ofHom (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ,
        SmoothMappingTorus φ)) ≫ TopCat.ofHom Gc :=
    -- Both composites are `(s, z) ↦ G z`, by the definition of `ContinuousMap.prodMap`.
    rfl
  rw [suspensionCanonicalClass_eq hK' hs' ht' G hψ hE' hKo',
    suspensionCanonicalClass_eq hK hs ht G hφ hE hKo, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, hsnd, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply, map_neg, map_neg,
    ← TopCat.singularCohomologyValueMap_singularCohomologyMap_apply,
    ← eulerClass_verticalOrientation_eq_singularCohomologyMap_mapFamily hg hφ hψ hgo, map_neg]

/-- *Isotopic monodromies have the same canonical class.* For a diffeotopy {lean}`Φ` of {lean}`M`
with $`\psi \circ \Phi_1 = \varphi`, where {lean}`φ` and {lean}`ψ` preserve the orientation
{lean}`o` of {lean}`M` and the periodic, seam-compatible families {lean}`K` and {lean}`K'` induce
it, the diffeomorphism $`id \times G` of the suspensions, with $`G : Y_{\varphi} \simeq Y_{\psi}`
induced by {lean}`Φ` ({name}`TauCeti.SmoothMappingTorus.congrDiffeotopy`), pulls the canonical class
of $`X_{\psi}` back to the canonical class of $`X_{\varphi}`, torsion included. -/
theorem singularCohomologyMap_prodMap_congrDiffeotopy_suspensionCanonicalClass
    {ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    {K' : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) p.2)}
    (hK' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        p.2 (K' p).toLinearMap.toContinuousLinearMap))
    (hs' : ∀ p : (ℝ × ℝ) × M, K' (p.1 + (1, 0), p.2) = K' p)
    (ht' : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace 𝓘(ℝ, E) p.2),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm p.2 (K' p v) =
        K' (p.1 + (0, 1), ψ.symm p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm p.2 v))
    {Φ : Diffeotopy 𝓘(ℝ, E) ∞ M} (hΦ : ψ * Φ.final = φ)
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hψ : ∀ x, IsOrientationPreservingAt o o ψ x) (hE : finrank ℝ E = 2)
    (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2)
    (hKo' : ∀ p, (K' p).orientation hE = o.orientationAt p.2) :
    TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id UnitAddCircle).prodMap
        ⟨congrDiffeotopy Φ hΦ le_rfl, (congrDiffeotopy Φ hΦ le_rfl).continuous⟩)) 2
        (suspensionCanonicalClass hK' hs' ht' G) =
      suspensionCanonicalClass hK hs ht G := by
  -- The diffeomorphism is the map induced by the family built from `Φ`.
  rw [toContinuousMap_congrDiffeotopy hΦ le_rfl]
  exact singularCohomologyMap_prodMap_mapFamily_suspensionCanonicalClass hK hs ht G hK' hs' ht'
    hφ hψ hE hE hKo hKo' apply_diffeotopyFamily_add_one
    ((contMDiff_diffeotopyFamily hΦ le_rfl).of_le (by simp))
    (isOrientationPreservingAt_diffeotopyFamily (Φ := Φ) (o := o) (by simp) hφ hψ)

end TauCeti.SmoothMappingTorus
