/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.OrthogonalSplitting
public import TauCeti.Analysis.PDE.Vortex.Divisor.RealCoordinates
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.SliceChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth orthogonal splittings of the vortex operator on the Sobolev scale

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has symmetric coordinates $`c`, collisions of zeros included, as a field of the affine Sobolev space
$`A_m^{k+1} = x_m + H^{k+1}(\mathbb{C})^4`
({name}`TauCeti.Vortex.SobolevFieldSpace.normalizedVortex`). For $`k \ge 2` the gauge-fixed operator
at $`y_c`,

$`L_c =` {name}`TauCeti.Vortex.realSobolevGaugeFixedOperator` applied to $`f`, $`m`, $`hk` and
$`y_c - x_m`, of type $`(H^{k+1}_{\mathbb{R}})^4 \to H^k_{\mathbb{R}} \times (H^k_{\mathbb{R}})^3`,

is Fredholm and onto, with kernel of dimension $`2m`
({name}`TauCeti.Vortex.isFredholm_realSobolevGaugeFixedOperator`,
{name}`TauCeti.Vortex.realSobolevGaugeFixedOperator_surjective`). Gluing vortices into approximate
solutions splits a variation $`v \in (H^{k+1}_{\mathbb{R}})^4` along the kernel of $`L_c` and its
$`L^2`-orthogonal complement,

$`v = \pi_c v + Q_c(L_c v)`,

where $`\pi_c` is the projection onto $`\ker L_c` along the $`L^2`-orthogonal complement and $`Q_c`
the right inverse of $`L_c` with values in that complement
({name}`ContinuousLinearMap.orthogonalKerProjection`,
{name}`ContinuousLinearMap.orthogonalRightInverse`). The $`L^2` pairing of real coordinates is read
through the $`L^2` class of their field of continuous representatives in
$`L^2(\mathbb{C}; \mathbb{R}^4)`, an injective bounded map
({name}`TauCeti.Vortex.continuousRepFieldLp`,
{name}`TauCeti.Vortex.continuousRepFieldLp_injective`).

This file proves that along any family of continuous vortices of $`A_m^{k+1}`, $`k \ge 2`, lying in
every $`A_m^j`, whose real coordinates are $`C^n` in a parameter, the kernel projections and right
inverses are $`C^n` in that parameter
({forward}`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator`,
{forward}`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator`). For the
normalized vortices, $`\pi_c` and $`Q_c` are therefore smooth functions of $`c` in operator norm,
for every Sobolev order $`k \ge 2`
({forward}`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex`,
{forward}`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex`).
In particular they and all their derivatives in $`c` are bounded over every compact window of
divisors, its collision locus included. On the first rung $`H^1 \to L^2` of the scale the same
statements are
{name (scope := "TauCeti.Analysis.PDE.Vortex.Divisor.Smooth")}`TauCeti.Vortex.contDiff_orthogonalKerProjection_sobolevGaugeFixedOperator_polynomialVortexLp`
and
{name (scope := "TauCeti.Analysis.PDE.Vortex.Divisor.Smooth")}`TauCeti.Vortex.contDiff_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp`.

The proof composes three facts. The gauge-fixed operator depends analytically on the coordinates of
the field ({name}`TauCeti.Vortex.contDiff_realSobolevGaugeFixedOperator`), so along a $`C^n` family
of fields it is $`C^n` in the parameter; the real coordinates $`y_c - x_m` depend smoothly on $`c`
({name}`TauCeti.Vortex.SobolevFieldSpace.contDiff_realSubRef_normalizedVortex`). Near a Fredholm
operator that is onto, the orthogonal kernel projection and right inverse are smooth functions of
the operator ({name}`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalKerProjection`,
{name}`ContinuousLinearMap.IsFredholm.contDiffAt_orthogonalRightInverse`).

## Main results

* {forward}`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator`,
  {forward}`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator`: along a
  $`C^n` family of vortices, the kernel projections and right inverses are $`C^n`.
* {forward}`TauCeti.Vortex.contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex`:
  $`c \mapsto \pi_c` is smooth.
* {forward}`TauCeti.Vortex.contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex`:
  $`c \mapsto Q_c` is smooth.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open ContinuousLinearMap
open scoped ContDiff

variable {m k : ℕ}

section Family

variable {f : ContDiffBump (0 : ℝ)} (hk : 2 ≤ k) {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {n : WithTop ℕ∞} {x : X → SobolevFieldSpace f m ((k : ℝ) + 1)}
  (hx : ContDiff ℝ n fun p ↦ (x p).realSubRef (k.cast_add_one_pos (α := ℝ)).le)
  (hmem : ∀ p (j : ℕ), ⇑(x p) ∈ framedFieldSpace f m j) (hsol : ∀ p z, equation (x p) z = 0)
include hx hmem hsol

/-- *Smoothness of the kernel projections along a family of vortices on the Sobolev scale.* For
$`k \ge 2`, along a family of continuous vortices $`x(p)` of $`A_m^{k+1}`, lying in $`A_m^j` for
every $`j`, whose real coordinates are $`C^n` in the parameter $`p`, the projection of
$`(H^{k+1}_{\mathbb{R}})^4` onto the kernel of the gauge-fixed operator
$`L_{x p} : (H^{k+1}_{\mathbb{R}})^4 \to H^k_{\mathbb{R}} \times (H^k_{\mathbb{R}})^3` along the
$`L^2`-orthogonal complement of the kernel is a $`C^n` function of $`p`, in operator norm. -/
theorem contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator :
    ContDiff ℝ n fun p ↦
      orthogonalKerProjection (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk ((x p).realSubRef _)) :=
  contDiff_iff_contDiffAt.2 fun p ↦
    ((isFredholm_realSobolevGaugeFixedOperator hk _ (hmem p)
        (hsol p)).contDiffAt_orthogonalKerProjection continuousRepFieldLp_injective
        (realSobolevGaugeFixedOperator_surjective hk _ (hmem p) (hsol p))).comp p
      (((contDiff_realSobolevGaugeFixedOperator hk).of_le le_top).comp hx).contDiffAt

/-- *Smoothness of the right inverses along a family of vortices on the Sobolev scale.* For
$`k \ge 2`, along a family of continuous vortices $`x(p)` of $`A_m^{k+1}`, lying in $`A_m^j` for
every $`j`, whose real coordinates are $`C^n` in the parameter $`p`, the right inverse of the
gauge-fixed operator
$`L_{x p} : (H^{k+1}_{\mathbb{R}})^4 \to H^k_{\mathbb{R}} \times (H^k_{\mathbb{R}})^3` with values
$`L^2`-orthogonal to its kernel is a $`C^n` function of $`p`, in operator norm. -/
theorem contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator :
    ContDiff ℝ n fun p ↦
      orthogonalRightInverse (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk ((x p).realSubRef _)) :=
  contDiff_iff_contDiffAt.2 fun p ↦
    ((isFredholm_realSobolevGaugeFixedOperator hk _ (hmem p)
        (hsol p)).contDiffAt_orthogonalRightInverse continuousRepFieldLp_injective
        (realSobolevGaugeFixedOperator_surjective hk _ (hmem p) (hsol p))).comp p
      (((contDiff_realSobolevGaugeFixedOperator hk).of_le le_top).comp hx).contDiffAt

end Family

variable (hm : 0 < m) (f : ContDiffBump (0 : ℝ)) (hk : 2 ≤ k)

/-- *Smoothness of the kernel projections on the Sobolev scale.* For $`m \ge 1` and $`k \ge 2`, the
projection of $`(H^{k+1}_{\mathbb{R}})^4` onto the kernel of the gauge-fixed operator
$`L_c : (H^{k+1}_{\mathbb{R}})^4 \to H^k_{\mathbb{R}} \times (H^k_{\mathbb{R}})^3` at the normalized
vortex $`y_c`, along the $`L^2`-orthogonal complement of the kernel, is a smooth function of the
divisor coefficients $`c \in \mathbb{C}^m` in operator norm, collisions of zeros included. -/
theorem contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      orthogonalKerProjection (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk
          ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) :=
  contDiff_orthogonalKerProjection_realSobolevGaugeFixedOperator hk
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)
    (fun c j ↦ SobolevFieldSpace.coe_normalizedVortex hm f _ c ▸
      normalizedVortex_mem_framedFieldSpace hm f c j)
    (SobolevFieldSpace.equation_normalizedVortex hm f _)

/-- *Smoothness of the right inverses on the Sobolev scale.* For $`m \ge 1` and $`k \ge 2`, the
right inverse of the gauge-fixed operator
$`L_c : (H^{k+1}_{\mathbb{R}})^4 \to H^k_{\mathbb{R}} \times (H^k_{\mathbb{R}})^3` at the normalized
vortex $`y_c` with values $`L^2`-orthogonal to its kernel is a smooth function of the divisor
coefficients $`c \in \mathbb{C}^m` in operator norm, collisions of zeros included. -/
theorem contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator_normalizedVortex :
    ContDiff ℝ ∞ fun c : Fin m → ℂ ↦
      orthogonalRightInverse (continuousRepFieldLp (k.cast_add_one_pos (α := ℝ)).le)
        (realSobolevGaugeFixedOperator f m hk
          ((SobolevFieldSpace.normalizedVortex hm f ((k : ℝ) + 1) c).realSubRef _)) :=
  contDiff_orthogonalRightInverse_realSobolevGaugeFixedOperator hk
    (SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm f _)
    (fun c j ↦ SobolevFieldSpace.coe_normalizedVortex hm f _ c ▸
      normalizedVortex_mem_framedFieldSpace hm f c j)
    (SobolevFieldSpace.equation_normalizedVortex hm f _)

end TauCeti.Vortex
