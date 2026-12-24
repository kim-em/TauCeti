/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Square
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
import TauCeti.MeasureTheory.Integral.FullSimplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals over spheres factor through the Hurewicz map

Let $`\varphi` be a closed $`C^1` two-form on a compact boundaryless manifold $`M`, with values in a
real normed space $`F`. Its integral over a class $`a \in \pi_2(M, x)`
({name}`TauCeti.sphereIntegral` applied to $`\varphi`, $`x` and $`a`) is the integral of
$`\varphi` over the unit square along a smooth sphere representing $`a`. This file
shows that these integrals factor through the integral Hurewicz map
$`\pi_2(M, x) \to H_2(M; \mathbb{Z})`, uniformly in the base point: there is an additive map
$`P : H_2(M; \mathbb{Z}) \to F` with $`P(h(a)) = \int_a \varphi` for every $`x` and every
$`a \in \pi_2(M, x)` ({forward}`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom`).
For the symplectic form of a closed symplectic manifold, $`P` is an area homomorphism on
$`H_2(M; \mathbb{Z})` that agrees with the symplectic area of spheres on their Hurewicz classes, the
compatibility through which the capped action descends to cap classes
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Action")}`TauCeti.Floer.SphericalCapClass.action`).

The map is a period of $`\varphi`. For a smooth sphere $`v` at $`x`, the two affine triangles of the
unit square composed with $`v` are smooth singular simplices: on the full-dimensional simplex
$`\Delta^2` they are $`v \circ A` for the shears $`A y = (y_0 + y_1, y_1)` and
$`A y = (y_0, y_0 + y_1)`, both of determinant one. So the triangulated cycle
{name}`GenLoop.squareChain` of the generalized loop of $`v` is the image of a smooth singular cycle,
and the period of $`\varphi` on its class ({name}`TauCeti.smoothHomologyPeriodHom`) is the sum of
the integrals of $`\varphi` over the two triangles. The two shears carry $`\Delta^2` onto the lower
and upper halves of the unit square, which meet in a null set, so this sum is the integral of
$`\varphi` over the square along $`v`
({forward}`TauCeti.IsSmoothSphere.smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass`).
Since the square class is a universal integer multiple $`k` of the Hurewicz class
({name}`GenLoop.exists_forall_squareClass_eq_zsmul_hurewicz`), $`P` is $`k` times the period of
$`\varphi` read in smooth singular homology through the smoothing isomorphism
({name}`TauCeti.smoothSingularHomologyIso`).

## Main results

* {forward}`TauCeti.IsSmoothSphere.smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass`:
  the period of a closed two-form on the square class of a smooth sphere is its integral over the
  sphere.
* {forward}`TauCeti.exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom`: the integral of a
  closed two-form over spheres factors through the Hurewicz map into $`H_2(M; \mathbb{Z})`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Chapter 18 (integration over smooth
  singular chains and the de Rham homomorphism).
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 11.1, on the
  symplectic area of spherical classes.
-/

public section

noncomputable section

open Set MeasureTheory CategoryTheory Simplicial HomologicalComplex AlgebraicTopology
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace TauCeti

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parametrization $`y \mapsto (y_0 + y_1, y_1)` of the lower triangle of the unit square by
$`\Delta^2`. -/
private def lowerTriangleMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj 1).prod (EuclideanSpace.proj 1)

/-- The parametrization $`y \mapsto (y_0, y_0 + y_1)` of the upper triangle of the unit square by
$`\Delta^2`. -/
private def upperTriangleMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)

private theorem lowerTriangleMap_apply (y : EuclideanSpace ℝ (Fin 2)) :
    lowerTriangleMap y = (y 0 + y 1, y 1) :=
  (rfl)

private theorem upperTriangleMap_apply (y : EuclideanSpace ℝ (Fin 2)) :
    upperTriangleMap y = (y 0, y 0 + y 1) :=
  (rfl)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The two-form {lean}`φ` evaluated along a map {lean}`v` of the plane on the coordinate vectors,
$`z \mapsto \varphi_{v(z)}(\partial_s v, \partial_t v)`: the integrand of
{lean}`TauCeti.rectangleIntegral φ v`. -/
private abbrev planeIntegrand (φ : RoughForm I M F 2) (v : ℝ × ℝ → M) (z : ℝ × ℝ) : F :=
  φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)]

/-- The pullback of a two-form by $`v \circ A` along a linear parametrization {lean}`A` of a
triangle of the unit square. Let $`b_0 = (1, 0)` and $`b_1 = (0, 1)`. If {lean}`A` sends the
coordinate vector $`e_j` of $`\Delta^2` to $`b_j`, except that it sends $`e_i` to $`b_i + b_k` for
some $`k \ne i`, then on the coordinate vectors of $`\Delta^2` the pullback is the plane integrand
of {lean}`v` at {lean}`A y`: the form does not see the added $`b_k`. -/
private theorem mpullback_comp_apply_of_update {v : ℝ × ℝ → M}
    (hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I v) (φ : RoughForm I M F 2)
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ} {i k : Fin 2} (hik : i ≠ k)
    (hA : ∀ j, A (EuclideanSpace.single j 1) =
      Function.update ![(1, 0), (0, 1)] i (![(1, 0), (0, 1)] i + ![(1, 0), (0, 1)] k) j)
    (y : EuclideanSpace ℝ (Fin 2)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (v ∘ A) φ y
        (fun j ↦ EuclideanSpace.single j 1) = planeIntegrand φ v (A y) := by
  set D := mfderiv 𝓘(ℝ, ℝ × ℝ) I v (A y)
  set m : Fin 2 → TangentSpace I (v (A y)) := fun j ↦ D (![(1, 0), (0, 1)] j)
  have hD : (fun j ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (v ∘ A) y
      (EuclideanSpace.single j 1)) = Function.update m i (m i + m k) := by
    rw [mfderiv_comp y (hv _) A.mdifferentiableAt, ContinuousLinearMap.mfderiv_eq]
    ext j
    refine (congrArg D (hA j)).trans ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact map_add D _ _
    · simp only [Function.update_of_ne hj, m]
  have hzero : φ (v (A y)) (Function.update m i (m k)) = 0 := (φ _).map_update_self _ hik
  refine (mpullback_apply (v ∘ A) φ y _).trans ?_
  rw [hD, Function.comp_apply, (φ _).map_update_add, Function.update_eq_self, hzero, add_zero]
  congr 1
  ext j
  fin_cases j <;> rfl

/-- Along the lower triangle parametrization $`A y = (y_0 + y_1, y_1)`, the pullback of a two-form
by $`v \circ A` on the coordinate vectors of $`\Delta^2` is the plane integrand of {lean}`v` at
$`A y`. -/
private theorem mpullback_comp_lowerTriangleMap_apply {v : ℝ × ℝ → M}
    (hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I v) (φ : RoughForm I M F 2)
    (y : EuclideanSpace ℝ (Fin 2)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (v ∘ lowerTriangleMap) φ y
        (fun i ↦ EuclideanSpace.single i 1) = planeIntegrand φ v (lowerTriangleMap y) :=
  mpullback_comp_apply_of_update hv φ (i := 1) (k := 0) (by decide)
    (fun j ↦ by fin_cases j <;> simp [lowerTriangleMap_apply]) y

/-- Along the upper triangle parametrization $`A y = (y_0, y_0 + y_1)`, the pullback of a two-form
by $`v \circ A` on the coordinate vectors of $`\Delta^2` is the plane integrand of {lean}`v` at
$`A y`. -/
private theorem mpullback_comp_upperTriangleMap_apply {v : ℝ × ℝ → M}
    (hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I v) (φ : RoughForm I M F 2)
    (y : EuclideanSpace ℝ (Fin 2)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (v ∘ upperTriangleMap) φ y
        (fun i ↦ EuclideanSpace.single i 1) = planeIntegrand φ v (upperTriangleMap y) :=
  mpullback_comp_apply_of_update hv φ (i := 0) (k := 1) (by decide)
    (fun j ↦ by fin_cases j <;> simp [upperTriangleMap_apply]) y

/-- Read on $`\Delta^2`, the barycentric coordinates $`w_1` and $`w_2` are the coordinates $`y_0`
and $`y_1`. -/
private theorem fullSimplexEquivStdSimplex_weights_one_two (y : fullSimplex 2) :
    (fullSimplexEquivStdSimplex 2 y).weights 1 = y.val 0 ∧
      (fullSimplexEquivStdSimplex 2 y).weights 2 = y.val 1 :=
  ⟨fullSimplexEquivStdSimplex_weights_succ y 0, fullSimplexEquivStdSimplex_weights_succ y 1⟩

/-- Read on $`\Delta^2`, the lower triangle of the square is the parametrization
$`y \mapsto (y_0 + y_1, y_1)`. -/
private theorem squareLowerTriangle_fullSimplexEquivStdSimplex (y : fullSimplex 2) :
    (((squareLowerTriangle (fullSimplexEquivStdSimplex 2 y) 0 : ℝ),
      (squareLowerTriangle (fullSimplexEquivStdSimplex 2 y) 1 : ℝ))) = lowerTriangleMap y := by
  simp [lowerTriangleMap_apply, fullSimplexEquivStdSimplex_weights_one_two]

/-- Read on $`\Delta^2`, the upper triangle of the square is the parametrization
$`y \mapsto (y_0, y_0 + y_1)`. -/
private theorem squareUpperTriangle_fullSimplexEquivStdSimplex (y : fullSimplex 2) :
    (((squareUpperTriangle (fullSimplexEquivStdSimplex 2 y) 0 : ℝ),
      (squareUpperTriangle (fullSimplexEquivStdSimplex 2 y) 1 : ℝ))) = upperTriangleMap y := by
  simp [upperTriangleMap_apply, fullSimplexEquivStdSimplex_weights_one_two]

namespace IsSmoothSphere

variable {x : M} {v : ℝ × ℝ → M}

/-- For a triangle {lean}`T` of the unit square which, read on $`\Delta^2`, is a linear map
$`A : \mathbb{R}^2 \to \mathbb{R}^2`, the singular simplex $`p \circ T` of the generalized loop $`p`
of a smooth sphere {lean}`v` is smooth: on $`\Delta^2` it is $`v \circ A`. -/
private def triangleSimplex (hv : IsSmoothSphere I x v)
    (T : C(Convexity.StdSimplex ℝ (Fin 3), Fin 2 → unitInterval))
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
    (hTA : ∀ y : fullSimplex 2,
      ((T (fullSimplexEquivStdSimplex 2 y) 0 : ℝ), (T (fullSimplexEquivStdSimplex 2 y) 1 : ℝ)) =
        A y) :
    SmoothSimplex I M 2 :=
  ⟨((TopCat.of M).toSSetObjEquiv (.op ⦋2⦌)).symm ((hv.genLoop : C(Fin 2 → unitInterval, M)).comp T),
    mem_smoothSingularSubcomplex_of_contMDiffOn _ (hv.contMDiff.comp A.contMDiff).contMDiffOn
      Filter.univ_mem fun y ↦ by
        rw [Equiv.apply_symm_apply]
        exact (hv.genLoop_apply _).trans (congrArg v (hTA y))⟩

variable {T : C(Convexity.StdSimplex ℝ (Fin 3), Fin 2 → unitInterval)}
  {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ}
  {hTA : ∀ y : fullSimplex 2,
    ((T (fullSimplexEquivStdSimplex 2 y) 0 : ℝ), (T (fullSimplexEquivStdSimplex 2 y) 1 : ℝ)) = A y}

/-- The underlying singular simplex of the triangle simplex of {lean}`v` is the singular simplex of
$`p \circ T`, for the generalized loop $`p` of {lean}`v`. -/
private theorem triangleSimplex_val (hv : IsSmoothSphere I x v) :
    (hv.triangleSimplex T A hTA).val = ((TopCat.of M).toSSetObjEquiv (.op ⦋2⦌)).symm
      ((hv.genLoop : C(Fin 2 → unitInterval, M)).comp T) :=
  (rfl)

/-- Read on $`\Delta^2`, the triangle simplex of a smooth sphere {lean}`v` is $`v \circ A`. -/
private theorem triangleSimplex_toContinuousMap_apply (hv : IsSmoothSphere I x v)
    (y : fullSimplex 2) : (hv.triangleSimplex T A hTA).toContinuousMap y = v (A y) := by
  rw [SmoothSimplex.toContinuousMap_apply]
  dsimp only [triangleSimplex]
  rw [Equiv.apply_symm_apply]
  exact (hv.genLoop_apply _).trans (congrArg v (hTA y))

/-- The integral of a two-form over a triangle simplex of a smooth sphere {lean}`v` is the integral
over $`\Delta^2` of the pullback of the form by $`v \circ A` on the coordinate vectors. -/
private theorem integral_triangleSimplex (hv : IsSmoothSphere I x v) (φ : RoughForm I M F 2) :
    (hv.triangleSimplex T A hTA).integral φ = ∫ y in fullSimplex 2,
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (v ∘ A) φ y
        (fun i ↦ EuclideanSpace.single i 1) :=
  (hv.triangleSimplex T A hTA).integral_eq_setIntegral_mpullback φ
    (fun y ↦ (hv.triangleSimplex_toContinuousMap_apply y).symm)
    fun _ _ ↦ (hv.contMDiff.comp (A.contMDiff (n := ∞))).mdifferentiableAt (by simp)

/-- The smooth simplex of the lower triangle of a smooth sphere. -/
private abbrev lowerSimplex (hv : IsSmoothSphere I x v) : SmoothSimplex I M 2 :=
  hv.triangleSimplex squareLowerTriangle lowerTriangleMap
    squareLowerTriangle_fullSimplexEquivStdSimplex

/-- The smooth simplex of the upper triangle of a smooth sphere. -/
private abbrev upperSimplex (hv : IsSmoothSphere I x v) : SmoothSimplex I M 2 :=
  hv.triangleSimplex squareUpperTriangle upperTriangleMap
    squareUpperTriangle_fullSimplexEquivStdSimplex

/-- The triangulated cycle of a smooth sphere {lean}`v`, as a smooth singular chain: the lower and
upper triangle simplices minus twice the constant simplex at {lean}`x`. -/
private def smoothSquareChain (hv : IsSmoothSphere I x v) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X 2 :=
  ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      hv.lowerSimplex).hom 1
    + ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      hv.upperSimplex).hom 1
    - 2 • ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (SmoothSimplex.const x)).hom 1

/-- As a singular chain, the smooth triangulated chain of a smooth sphere is the triangulated chain
of its generalized loop. -/
private theorem chainComplexMap_ι_f_smoothSquareChain (hv : IsSmoothSphere I x v) :
    ((SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ)).f 2).hom
      hv.smoothSquareChain = GenLoop.squareChain hv.genLoop := by
  rw [smoothSquareChain, map_sub, map_add, map_nsmul, chainComplexMap_ι_f_ιChainComplex,
    chainComplexMap_ι_f_ιChainComplex, chainComplexMap_ι_f_ιChainComplex, triangleSimplex_val,
    triangleSimplex_val, SmoothSimplex.coe_const]
  -- The left side is the chain of `GenLoop.squareChain_def`, with its sum and difference taken in
  -- the degree-`2` chains of `SSet.chainComplex (TopCat.toSSet.obj _)`, the unfolding of the
  -- abbreviation `(singularChains ℤ).obj _`.
  exact (GenLoop.squareChain_def hv.genLoop).symm

/-- The smooth triangulated chain of a smooth sphere is a cycle, since its image among all singular
chains is one and the inclusion of smooth chains is injective. -/
private theorem d_smoothSquareChain (hv : IsSmoothSphere I x v) :
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 2 1).hom
      hv.smoothSquareChain = 0 :=
  HomologicalComplex.d_apply_eq_zero_of_d_f_apply_eq_zero
    (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ))
    (by rw [chainComplexMap_ι_f_smoothSquareChain]; exact GenLoop.d_squareChain hv.genLoop)

/-- The class of the smooth triangulated cycle of a smooth sphere in smooth singular homology. -/
private def smoothSquareClass (hv : IsSmoothSphere I x v) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homology 2 :=
  (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 2).hom
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk
      hv.smoothSquareChain 1 (ChainComplex.next_nat_succ 1) hv.d_smoothSquareChain)

/-- The inclusion of smooth chains sends the smooth square class of a smooth sphere to the square
class of its generalized loop. -/
private theorem homologyMap_ι_smoothSquareClass (hv : IsSmoothSphere I x v) :
    (SSet.homologyMap (smoothSingularSubcomplex I M).ι (ModuleCat.of ℤ ℤ) 2).hom
      hv.smoothSquareClass = GenLoop.squareClass hv.genLoop := by
  rw [smoothSquareClass, SSet.homologyMap, homologyMap_homologyπ_moduleCatCyclesMk]
  simp only [chainComplexMap_ι_f_smoothSquareChain]
  -- The left side is the class of `GenLoop.squareClass_def`, taken in the homology of
  -- `SSet.chainComplex (TopCat.toSSet.obj _)`, the unfolding of the abbreviation
  -- `(singularChains ℤ).obj _`.
  exact (GenLoop.squareClass_def hv.genLoop).symm

variable {φ : RoughForm I M F 2}

section Period

variable [IsManifold I 2 M]

/-- The period of a closed $`C^1` two-form on the smooth square class of a smooth sphere {lean}`v`
is its integral over {lean}`v` on the unit square. -/
private theorem smoothHomologyPeriodHom_smoothSquareClass (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hv : IsSmoothSphere I x v) :
    smoothHomologyPeriodHom φ hv.smoothSquareClass = rectangleIntegral φ v (0, 0) (1, 1) := by
  rw [smoothSquareClass, smoothHomologyPeriodHom_homologyπ hφ hdφ,
    HomologicalComplex.iCycles_moduleCatCyclesMk, smoothSquareChain, map_sub, map_add, map_nsmul,
    integrationCochain_ιChainComplex, integrationCochain_ιChainComplex,
    integrationCochain_ιChainComplex, SmoothSimplex.integral_const, integral_triangleSimplex,
    integral_triangleSimplex, one_smul, one_smul, one_smul, smul_zero, sub_zero]
  have hv' := hv.contMDiff.mdifferentiable (by simp)
  simp only [mpullback_comp_lowerTriangleMap_apply hv', mpullback_comp_upperTriangleMap_apply hv',
    lowerTriangleMap_apply, upperTriangleMap_apply]
  rw [setIntegral_fullSimplex_add_setIntegral_fullSimplex (f := planeIntegrand φ v)
      ((hφ.of_le (by simp)).continuous_apply_mfderiv (hv.contMDiff.of_le (by simp)) (1, 0)
        (0, 1)).integrableOn_Icc]
  exact (hφ.of_le (by simp)).setIntegral_eq_rectangleIntegral (hv.contMDiff.of_le (by simp))
    (by simp [Prod.le_def])

end Period

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]

/-- *The period on the square class of a smooth sphere.* For a smooth sphere {lean}`v` at {lean}`x`
and a closed $`C^1` two-form {lean}`φ`, the period of {lean}`φ` on the square class of the
generalized loop of {lean}`v`, read in smooth singular homology through the smoothing isomorphism,
is the integral of {lean}`φ` over {lean}`v` on the unit square. -/
theorem smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hv : IsSmoothSphere I x v) :
    smoothHomologyPeriodHom φ ((smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) 2).inv.hom
      (GenLoop.squareClass hv.genLoop)) = rectangleIntegral φ v (0, 0) (1, 1) := by
  rw [← hv.homologyMap_ι_smoothSquareClass, ← smoothSingularHomologyIso_hom,
    ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply,
    hv.smoothHomologyPeriodHom_smoothSquareClass hφ hdφ]

end IsSmoothSphere

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- *Integrals over spheres factor through the Hurewicz map.* For a closed $`C^1` two-form {lean}`φ`
on a compact boundaryless manifold {lean}`M`, there is an additive map
$`P : H_2(M; \mathbb{Z}) \to F` whose value on the Hurewicz class of every $`a \in \pi_2(M, x)`, at
every base point $`x`, is the integral of {lean}`φ` over $`a`. For the symplectic form of a closed
symplectic manifold, $`P` is an area homomorphism on $`H_2(M; \mathbb{Z})` agreeing with the
symplectic area of spheres on their Hurewicz classes.
-/
theorem exists_addMonoidHom_hurewiczIntHom_eq_sphereIntegralHom {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) :
    ∃ P : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of M) →+ F,
      ∀ (x : M) (a : Additive (π_ 2 M x)),
        P (HomotopyGroup.hurewiczIntHom M x 1 a) = sphereIntegralHom x hφ hdφ a := by
  obtain ⟨k, hk⟩ := GenLoop.exists_forall_squareClass_eq_zsmul_hurewicz
  -- The period of `φ` on singular homology, read in smooth singular homology.
  let P₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ F :=
    (smoothHomologyPeriodHom (R := ℤ) φ).toAddMonoidHom.comp
      (smoothSingularHomologyIso I M (ModuleCat.of ℤ ℤ) 2).inv.hom.toAddMonoidHom
  refine ⟨k • P₀, fun x a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨v, hv, rfl⟩ := exists_isSmoothSphere (I := I) a
  rw [HomotopyGroup.hurewiczIntHom_mk, AddMonoidHom.smul_apply, ← map_zsmul, ← hk,
    sphereIntegralHom_apply]
  exact (hv.smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass hφ hdφ).trans
    (sphereIntegral_mk hφ hdφ hv).symm

end TauCeti
