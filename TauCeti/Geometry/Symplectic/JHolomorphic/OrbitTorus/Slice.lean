/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Slice
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Nondegenerate
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal operator of an orbit torus in the suspension cover

Let $`M` be a boundaryless manifold with model space $`E`, and let $`K` be a smooth family of almost
complex structures $`K_{(s, t), y}` on the tangent spaces of $`M`. The block structure
$`j_0 \oplus K` on $`(\mathbb{R} \times \mathbb{R}) \times M`, with $`j_0 (a, b) = (-b, a)` on the
plane ({name}`TauCeti.AlmostComplexStructure.product`), is the almost complex structure of a
symplectic suspension $`(\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` read in its covering
$`(\mathbb{R} \times \mathbb{R}) \times M`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex")}`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`).
A periodic point $`x` of the surface map $`\varphi` gives the orbit torus $`S^1 \times \gamma_x`,
which lifts to the horizontal slice $`z \mapsto (z, x)`
({name}`TauCeti.SmoothEmbedding.prodMkLeft`), a pseudoholomorphic embedding of the plane
({name}`TauCeti.SmoothEmbedding.isPseudoholomorphicAt_prodMkLeft`).

The kernels of the twisted normal operators of orbit tori are computed for the vertical operator
$`D v = \partial s v + K(t) \partial t v` of {name}`TauCeti.orbitTorusVerticalOperator`, acting on
maps $`v : \mathbb{R} \times \mathbb{R} \to T_x M`
({name}`TauCeti.exists_ne_zero_orbitTorusVerticalOperator_eq_zero_iff`,
{name}`TauCeti.forall_eq_zero_of_orbitTorusVerticalOperator_eq_zero_of_isNondegenerateUpToPeriod`).
This file identifies it with the normal Cauchy–Riemann operator $`D_N` of the slice
({name}`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`), the operator of the embedded curve
itself, and transfers to $`D_N` the vanishing statements of those kernel computations.

*The identification.* The normal bundle of the slice is the trivial bundle with fibre $`T_x M`: a
normal section is $`\nu z = [(0, v z)]` for a vertical function $`v`. At $`z = (s, t)`, $`D_N` sends
$`\partial s` to half the vertical operator of the loop $`t' \mapsto K_{(s, t'), x}`
({name}`TauCeti.verticalFamilyAt`):

$`D_N \nu(z, \partial s) = \tfrac{1}{2} [(0, D v(z))]`

({forward (full := TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal)}`fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal`),
and $`D_N \nu` vanishes at $`z` exactly when $`D v` does
({forward (full := TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero)}`normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero`).
This is the slice formula
{name}`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply` read on the
plane, where $`j_0 \partial s = \partial t`: a $`(0, 1)`-form on the plane is determined by its
value on $`\partial s`, so the vanishing of $`D v` at $`z` is the vanishing of $`D_N \nu` at $`z` on
every tangent vector. Both statements hold for every family $`K`.

*Twisted kernels.* When $`K_{(s, t), x}` does not depend on $`s`, as for the seam families of
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.Suspension.Seam.Family")}`TauCeti.SmoothMappingTorus.seamFamily`,
these loops are all one loop $`K(t) = K_{(s_0, t), x}`. The normal sections of the twisted normal
bundles of the finite covers of the orbit torus are those whose vertical part satisfies
$`v (s + k, t) = \varepsilon_1 v (s, t)` and $`R^n v(s + a, t + n d) = \varepsilon_2 v(s, t)`, for
signs $`\varepsilon_1`, $`\varepsilon_2`, where $`R = d\varphi^d_x` is the linearized return map of
the orbit of period $`d`. Then:

* a nonzero $`C^2` twisted kernel element of $`D_N` exists only if $`\varepsilon_1 = 1` and
  $`\det (\varepsilon_2 - R^n) = 0`
  ({forward (full := TauCeti.SmoothEmbedding.eq_one_and_det_eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero)}`eq_one_and_det_eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero`);
  in particular the two twists nontrivial along the circle never have kernel;
* if $`\varphi` preserves a two-form taming $`K` at $`x` and is nondegenerate up to period $`2 N`,
  then on every cover of period at most $`N` along the orbit, $`D_N` has no nonzero $`C^2` twisted
  kernel element, for all four sign characters
  ({forward (full := TauCeti.SmoothEmbedding.eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero_of_isNondegenerateUpToPeriod)}`eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero_of_isNondegenerateUpToPeriod`).

These are statements about the operator $`D_N` on differentiable sections, not about a Fredholm
realization of it.

## Main results

All in the namespace {name}`TauCeti.SmoothEmbedding`:

* {forward (full := TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal)}`fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal`:
  the normal operator of the slice on $`\partial s` is half the vertical operator.
* {forward (full := TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero)}`normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero`:
  the two operators vanish at the same points.
* {forward (full := TauCeti.SmoothEmbedding.eq_one_and_det_eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero)}`eq_one_and_det_eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero`:
  a twisted kernel element forces $`\varepsilon_1 = 1` and $`\det (\varepsilon_2 - R^n) = 0`.
* {forward (full := TauCeti.SmoothEmbedding.eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero_of_isNondegenerateUpToPeriod)}`eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero_of_isNondegenerateUpToPeriod`:
  the twisted normal operators of the orbit tori of a map nondegenerate up to period $`2 N` have no
  kernel on the covers of period at most $`N`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818–893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127–158, Section 3.
-/

public section

noncomputable section

open Bundle Set Module Filter Function
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (hn : (∞ : ℕ∞ω) ≠ 0)
  (K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  [RiemannianBundle (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod I) 1 ((ℝ × ℝ) × E)
    (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (hdim : finrank ℝ P = finrank ℝ ((ℝ × ℝ) × E) - finrank ℝ (ℝ × ℝ))

/-- The structure `(a, b) ↦ (-b, a)` on the plane, the horizontal block of the suspension. -/
local notation "j₀" => AlmostComplexStructure.constSmooth (AlmostComplexStructure.product ℝ)

/-- The complex structure of the normal bundle of the lifted orbit torus through `c`. -/
local notation "JN" c => SmoothEmbedding.normalComplexStructure
  (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c) hn (SmoothAlmostComplexStructure.prodFamily j₀ K hK)
  hdim (mapsTo_tangentRange_prodMkLeft hn j₀ K hK c)

/-- The normal Cauchy–Riemann operator of the lifted orbit torus through `c`. -/
local notation "DN" c => SmoothEmbedding.normalCauchyRiemannOperator
  (f := prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c) P hn j₀
  (SmoothAlmostComplexStructure.prodFamily j₀ K hK) hdim
  (mapsTo_tangentRange_prodMkLeft hn j₀ K hK c)

/-- *The normal operator of an orbit torus is half its vertical operator.* For the block structure
$`j_0 \oplus K` on $`(\mathbb{R} \times \mathbb{R}) \times M`, let {lean}`ν` be a normal section of
the slice $`z \mapsto (z, c)` that is differentiable at {lean}`z`, and
$`v : \mathbb{R} \times \mathbb{R} \to T_c M` a vertical function with $`\nu y = [(0, v y)]` near
{lean}`z`. Then the normal Cauchy–Riemann operator of the slice sends $`\partial s` to half the
class of $`(0, \partial s v + K_{z, c} \partial t v)`, the vertical operator of the loop
$`t \mapsto K_{(z_1, t), c}` applied to {lean}`v` at {lean}`z`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal {c : M}
    {ν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      Π z, (JN c).Fiber z} {z : ℝ × ℝ}
    (hν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN c).fiberEquiv y (ν y))) z)
    {v : ℝ × ℝ → E}
    (hv : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 z, (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I c).isImmersion.normalClass y hn
        ((0, v y) : (ℝ × ℝ) × E) = (JN c).fiberEquiv y (ν y)) :
    letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
    letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
    (JN c).fiberEquiv z ((DN c) ν z (stdComplexLineReal : TangentSpace 𝓘(ℝ, ℝ × ℝ) z)) =
      (2⁻¹ : ℝ) • (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I c).isImmersion.normalClass z hn
        ((0, orbitTorusVerticalOperator (verticalFamilyAt K z.1 c) v z) : (ℝ × ℝ) × E) := by
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
  refine (fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply hn _ K hK hdim hν hv
    stdComplexLineReal).trans ?_
  congr 2
  refine Prod.ext (add_zero (0 : ℝ × ℝ)) ?_
  -- The second components: `dv ∂s + K (dv (j₀ ∂s))`, with `j₀ ∂s = ∂t`.
  have hj : j₀ z stdComplexLineReal = stdComplexLineImag := by
    rw [AlmostComplexStructure.constSmooth_apply,
      AlmostComplexStructure.product_apply_stdComplexLineReal]
  rw [hj, orbitTorusVerticalOperator_apply, verticalFamilyAt_apply]
  -- The second component of a sum in `TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) (z, c)`, which is the
  -- product `(ℝ × ℝ) × E` only by definition, is the sum of the second components.
  exact congrArg₂ (· + ·) (mvfderiv_eq_fderiv_apply v z _)
    (congrArg (K (z, c)) (mvfderiv_eq_fderiv_apply v z _))

/-- *The kernel of the normal operator of an orbit torus.* In the setting of
{name}`fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal`, in
{name}`TauCeti.SmoothEmbedding`, the normal Cauchy–Riemann operator of the slice $`z \mapsto (z, c)`
vanishes at {lean}`z`, on every tangent vector, exactly when the vertical operator of the loop
$`t \mapsto K_{(z_1, t), c}` vanishes on {lean}`v` at {lean}`z`. -/
theorem normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero
    {c : M}
    {ν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      Π z, (JN c).Fiber z} {z : ℝ × ℝ}
    (hν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN c).fiberEquiv y (ν y))) z)
    {v : ℝ × ℝ → E}
    (hv : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 z, (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I c).isImmersion.normalClass y hn
        ((0, v y) : (ℝ × ℝ) × E) = (JN c).fiberEquiv y (ν y)) :
    letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
    letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
    (DN c) ν z = 0 ↔ orbitTorusVerticalOperator (verticalFamilyAt K z.1 c) v z = 0 := by
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
  rw [normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff hn _ K hK hdim hν hv,
    orbitTorusVerticalOperator_apply, verticalFamilyAt_apply]
  set D := fderiv ℝ v z
  set Kl : E →ₗ[ℝ] E := (K (z, c)).toLinearMap
  have hK₂ (x : E) : Kl (Kl x) = -x := (K (z, c)).apply_apply x
  have hD (w : ℝ × ℝ) : mvfderiv 𝓘(ℝ, ℝ × ℝ) v z w = D w := mvfderiv_eq_fderiv_apply v z w
  have hj (w : ℝ × ℝ) : j₀ z w = AlmostComplexStructure.product ℝ w :=
    AlmostComplexStructure.constSmooth_apply _ z w
  -- The tangent vectors of the plane and the vertical vectors at `c` are the model spaces
  -- `ℝ × ℝ` and `E` only by definition, and `K (z, c)` acts on `TangentSpace I c`; restate the
  -- statement through `D` and `Kl`, and read the left side as complex-linearity of `D` from
  -- `j₀` to `K (z, c)`, which on the plane is the equation on `∂s` and `∂t`.
  change (∀ w : ℝ × ℝ, mvfderiv 𝓘(ℝ, ℝ × ℝ) v z (j₀ z w) = Kl (mvfderiv 𝓘(ℝ, ℝ × ℝ) v z w)) ↔
    D stdComplexLineReal + Kl (D stdComplexLineImag) = 0
  simp only [hD, hj]
  rw [show (∀ w : ℝ × ℝ, D (AlmostComplexStructure.product ℝ w) = Kl (D w)) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (K (z, c))
        ((D : (ℝ × ℝ) →ₗ[ℝ] E) : (ℝ × ℝ) →ₗ[ℝ] TangentSpace I c) from
    (isComplexLinearMap_iff_apply _ _ _).symm]
  refine (isComplexLinearMap_stdComplexLine_iff _).trans ?_
  change D stdComplexLineImag = Kl (D stdComplexLineReal) ↔ _
  constructor
  · intro h
    rw [h, hK₂, add_neg_cancel]
  · intro h
    rw [eq_neg_of_add_eq_zero_left h, map_neg, hK₂, neg_neg]

omit [RiemannianBundle (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod I) 1 ((ℝ × ℝ) × E)
    (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)] in
/-- A normal section of the slice through {lean}`c` whose vertical part vanishes is zero. -/
private theorem eq_zero_of_normalClass_eq {c : M}
    {ν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      Π z, (JN c).Fiber z}
    (hv : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
      ∀ y, (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I c).isImmersion.normalClass y hn
        ((0, (0 : ℝ × ℝ → E) y) : (ℝ × ℝ) × E) = (JN c).fiberEquiv y (ν y)) :
    ν = 0 := by
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) c).normalSpaceVectorBundle hn hdim
  funext z
  refine ((JN c).fiberEquiv z).injective ?_
  rw [← hv z, Pi.zero_apply, Pi.zero_apply, map_zero, Prod.mk_zero_zero]
  exact map_zero _

/-- *The orbit tori of a surface map have nondegenerate normal operators through half the period
cutoff.* Let {lean}`φ` be a diffeomorphism of a surface preserving a two-form {lean}`σ`, let the
vertical family {lean}`K` satisfy the seam identity, and let {lean}`x` be a periodic point of period
$`d > 0` with return map $`R = d\varphi^d_x`, along whose orbit $`K_{(s, t), x}` does not depend on
$`s` and $`\sigma_x` tames $`K_{(s_0, 0), x}`. If {lean}`φ` is nondegenerate up to period $`2 N`,
then for $`n > 0` with $`d n \le N`, $`k > 0` and $`a \in \mathbb{Z}`, the normal Cauchy–Riemann
operator of the lifted orbit torus $`z \mapsto (z, x)` has no nonzero kernel element among the
differentiable normal sections $`\nu z = [(0, v z)]` with $`C^2` vertical part {lean}`v` twisted by
signs {lean}`ε₁` along $`(k, 0)` and {lean}`ε₂` along $`(a, n d)` through {lean}`R`: those are the
sections of the twisted normal bundles of the finite covers of the orbit torus. -/
theorem eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero_of_isNondegenerateUpToPeriod
    (hE : finrank ℝ E = 2) {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
    {x : M} (s₀ : ℝ) (hKs : ∀ s, verticalFamilyAt K s x = verticalFamilyAt K s₀ x)
    (htame : ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (K ((s₀, 0), x) v))
    {N d n k : ℕ} (hφ : IsNondegenerateUpToPeriod I φ (2 * N)) (hx : IsPeriodicPt φ d x)
    (hd : 0 < d) (hnpos : 0 < n) (hdn : d * n ≤ N) (hk : 0 < k) {R : E →L[ℝ] E}
    (hR : HasMFDerivAt I I (⇑φ)^[d] x R) (a : ℤ) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1)
    {ν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      Π z, (JN x).Fiber z}
    (hν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN x).fiberEquiv y (ν y))))
    {v : ℝ × ℝ → E} (hv2 : ContDiff ℝ 2 v)
    (hv : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      ∀ y, (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I x).isImmersion.normalClass y hn
        ((0, v y) : (ℝ × ℝ) × E) = (JN x).fiberEquiv y (ν y))
    (hv₁ : ∀ s t, v (s + k, t) = ε₁ • v (s, t))
    (hv₂ : ∀ s t, (R ^ n) (v (s + a, t + n * d)) = ε₂ • v (s, t))
    (hDν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      ∀ z, (DN x) ν z = 0) :
    ν = 0 := by
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
  refine eq_zero_of_normalClass_eq hn K hK hdim ?_
  suffices hv0 : v = 0 from hv0 ▸ hv
  · refine forall_eq_zero_of_orbitTorusVerticalOperator_eq_zero_of_isNondegenerateUpToPeriod hE hσ
      ht s₀ ((contDiff_verticalFamilyAt hK s₀ x).of_le (by norm_cast)) htame hφ hx hd hnpos hdn hk
      hR a ε₁ ε₂ hε₁ hε₂ v hv2 hv₁ hv₂ fun z ↦ ?_
    rw [← hKs z.1]
    exact (normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero
      hn K hK hdim (hν z) (Eventually.of_forall hv)).1 (hDν z)

/-- *Twisted kernels of the normal operator of an orbit torus.* Let the loop
$`K(t) = K_{(s_0, t), x}` along the orbit of {lean}`x` preserve an antisymmetric form {lean}`σ` on
$`T_x M` which tames $`K(0)`, and let {lean}`R` preserve {lean}`σ` and satisfy the seam identity
$`R K(t + d) = K(t) R`, with $`d > 0`; suppose that $`K_{(s, t), x}` does not depend on $`s`. If a
differentiable normal section $`\nu z = [(0, v z)]` of the lifted orbit torus $`z \mapsto (z, x)`,
with $`C^2` vertical part {lean}`v` twisted by {lean}`ε₁` along $`(k \mathcal{l}, 0)` and by
{lean}`ε₂` along $`(a \mathcal{l}, n d)` through {lean}`R`, is a nonzero kernel element of the
normal Cauchy–Riemann operator, then $`\varepsilon_1 = 1` and $`\det (\varepsilon_2 - R^n) = 0`. In
particular the twists nontrivial along the circle have no kernel. -/
theorem eq_one_and_det_eq_zero_of_normalCauchyRiemannOperator_prodMkLeft_eq_zero {x : M}
    (s₀ : ℝ) (hKs : ∀ s, verticalFamilyAt K s x = verticalFamilyAt K s₀ x)
    {σ : E →L[ℝ] E →L[ℝ] ℝ} (hσ : ∀ u w, σ u w = -σ w u)
    (hσK : ∀ t u w, σ (K ((s₀, t), x) u) (K ((s₀, t), x) w) = σ u w)
    (htame : ∀ u, u ≠ 0 → 0 < σ u (K ((s₀, 0), x) u)) {R : E →L[ℝ] E}
    (hRσ : ∀ u w, σ (R u) (R w) = σ u w) {d ℓ : ℝ}
    (hRK : ∀ t, R ∘L verticalFamilyAt K s₀ x (t + d) = verticalFamilyAt K s₀ x t ∘L R)
    (hℓ : 0 < ℓ) (hd : 0 < d) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) {k n : ℕ}
    (hk : 0 < k) (hnpos : 0 < n) (a : ℤ)
    {ν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      Π z, (JN x).Fiber z}
    (hν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN x).fiberEquiv y (ν y))))
    {v : ℝ × ℝ → E} (hv2 : ContDiff ℝ 2 v)
    (hv : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      ∀ y, (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I x).isImmersion.normalClass y hn
        ((0, v y) : (ℝ × ℝ) × E) = (JN x).fiberEquiv y (ν y))
    (hv₁ : ∀ s t, v (s + k * ℓ, t) = ε₁ • v (s, t))
    (hv₂ : ∀ s t, (R ^ n) (v (s + a * ℓ, t + n * d)) = ε₂ • v (s, t))
    (hDν : letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
      ∀ z, (DN x) ν z = 0) (hν₀ : ν ≠ 0) :
    ε₁ = 1 ∧ LinearMap.det ((ε₂ • 1 - R ^ n : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).normalSpaceVectorBundle hn hdim
  have hv₀ : v ≠ 0 := by
    rintro rfl
    exact hν₀ (eq_zero_of_normalClass_eq hn K hK hdim hv)
  refine (exists_ne_zero_orbitTorusVerticalOperator_eq_zero_iff
    ((contDiff_verticalFamilyAt hK s₀ x).of_le (by norm_cast))
    (fun t u ↦ by
      rw [verticalFamilyAt_apply, verticalFamilyAt_apply]
      exact (K ((s₀, t), x)).apply_apply u) hσ
    (fun t u w ↦ by
      rw [verticalFamilyAt_apply, verticalFamilyAt_apply]
      exact hσK t u w)
    (fun u hu ↦ by
      rw [verticalFamilyAt_apply]
      exact htame u hu) hRσ hRK hℓ hd hε₁ hε₂ hk hnpos a).1
    ⟨v, hv2, hv₀, hv₁, hv₂, fun z ↦ ?_⟩
  rw [← hKs z.1]
  exact (normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff_orbitTorusVerticalOperator_eq_zero
    hn K hK hdim (hν z) (Eventually.of_forall hv)).1 (hDν z)

end SmoothEmbedding

end TauCeti
