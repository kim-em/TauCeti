/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.Data.Fintype.BigOperators
import TauCeti.LinearAlgebra.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of a Bianchi family of two-forms in dimension four

Let $`E` be an oriented real inner product space of dimension four and $`W` a real vector space. A
family of $`W`-valued two-forms indexed by a vector, $`T`, a map from $`E` to the
$`\mathbb{R}`-linear maps from $`\bigwedge^2 E` to $`W`, satisfies the *Bianchi identity* when

$`T u (v \land w) + T v (w \land u) + T w (u \land v) = 0`

for all $`u, v, w`. This is the pointwise form of the closedness $`dF = 0` of a two-form $`F`, read
on the covariant derivative $`T(v) = \nabla_v F`, and of the second Bianchi identity
$`(\nabla_u R)(v, w) + (\nabla_v R)(w, u) + (\nabla_w R)(u, v) = 0` for the curvature $`R` of a
connection. Its *divergence* along an orthonormal basis $`(e_i)` is
$`a \mapsto \sum_i T(e_i)(a \wedge e_i)`; for $`T(v) = \nabla_v F` this is $`(d^* F)(a)`, with the
convention $`d^* F = -\sum_i \iota_{e_i} \nabla_{e_i} F`.

The Hodge star of $`W`-valued forms ({name}`Orientation.vectorFormHodgeStar`) acts on the form side.
This file shows that the divergence of the Hodge dual of a Bianchi family vanishes
({forward}`Orientation.sum_vectorFormHodgeStar_apply_ιMulti_eq_zero`):

$`\sum_i (\star T(e_i))(a \wedge e_i) = 0`,

the pointwise form of $`d^* \star F = \pm \star d F = 0`. In coordinates,
$`(\star T(e_i))(a \wedge e_i) = \frac{1}{2} \sum_k \sum_l \operatorname{vol}(a, e_i, e_k, e_l) \, T(e_i)(e_k \wedge e_l)`,
and the coefficient $`\operatorname{vol}(a, e_i, e_k, e_l)` is invariant under cyclic permutations
of $`(i, k, l)` ({name}`AlternatingMap.map_fin_four_cycle`), so summing over all $`(i, k, l)` only
sees the cyclic sums of $`T`, which vanish ({name}`Fintype.sum_sum_sum_smul_eq_zero_of_cyclic`, in
{module}`TauCeti.Data.Fintype.BigOperators`).

Consequently the divergence of a Bianchi family is carried equally by its self-dual and
anti-self-dual parts $`T^+ = (T + \star T) / 2` and $`T^- = (T - \star T) / 2`
({name}`Orientation.vectorFormSelfDualPart`, {name}`Orientation.vectorFormAntiSelfDualPart`):

$`\sum_i T(e_i)(a \wedge e_i) = 2 \sum_i T^+(e_i)(a \wedge e_i) = 2 \sum_i T^-(e_i)(a \wedge e_i)`

({forward}`Orientation.sum_apply_ιMulti_eq_two_smul_sum_vectorFormSelfDualPart`,
{forward}`Orientation.sum_apply_ιMulti_eq_two_smul_sum_vectorFormAntiSelfDualPart`). For
$`T(v) = \nabla_v F` this reads
$`\sum_i (\nabla_{e_i} F)(a, e_i) = 2 \sum_i (\nabla_{e_i} F)^+(a \wedge e_i) = 2 \sum_i (\nabla_{e_i} F)^-(a \wedge e_i)`,
where $`(\nabla_v F)^+` is the self-dual part of $`\nabla_v F`. When $`\nabla_v` commutes with
$`\star`, as it does for the Levi-Civita connection, $`(\nabla_v F)^+ = \nabla_v (F^+)` and this
becomes the identity $`d_\nabla^* F = 2 d_\nabla^* F^+ = 2 d_\nabla^* F^-` of four-dimensional gauge
theory, by which an equation prescribing the self-dual part of the curvature bounds the divergence
of the whole curvature; that commutation is not proved here. The manifold form, for the covariant
derivative of the curvature of a connection, is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.SelfDual")}`CovariantDerivative.sum_derivCurvatureTensor_eq_two_smul_sum_vectorFormSelfDualPart`.

## Main results

* {forward}`Orientation.sum_vectorFormHodgeStar_apply_ιMulti_eq_zero`: the divergence of the Hodge
  dual of a Bianchi family vanishes.
* {forward}`Orientation.sum_apply_ιMulti_eq_two_smul_sum_vectorFormSelfDualPart`,
  {forward}`Orientation.sum_apply_ιMulti_eq_two_smul_sum_vectorFormAntiSelfDualPart`: the divergence
  of a Bianchi family is twice that of its self-dual part, and twice that of its anti-self-dual
  part.

## References

* S. K. Donaldson and P. B. Kronheimer, _The Geometry of Four-Manifolds_, Oxford University Press,
  1990, Section 2.1 (the Bianchi identity and $`d_A^* F_A^+ = d_A^* F_A^-`).
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace Orientation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = 4)]
  [AddCommGroup W] [Module ℝ W] (o : Orientation ℝ E (Fin 4)) (hkl : 2 + 2 = finrank ℝ E)
  {ι : Type*} [Fintype ι]

/-- The Hodge dual of a {lean}`W`-valued two-form on $`u \land w`, expanded over the ordered pairs
of an orthonormal basis:
$`(\star F)(u \wedge w) = \frac{1}{2} \sum_k \sum_l \operatorname{vol}(u, w, e_k, e_l) \, F(e_k \wedge e_l)`.
-/
theorem vectorFormHodgeStar_apply_ιMulti_two (b : OrthonormalBasis ι ℝ E)
    (F : ⋀[ℝ]^2 E →ₗ[ℝ] W) (u w : E) :
    o.vectorFormHodgeStar hkl F (ιMulti ℝ 2 ![u, w]) =
      (2⁻¹ : ℝ) • ∑ k, ∑ l, o.volumeForm ![u, w, b k, b l] • F (ιMulti ℝ 2 ![b k, b l]) := by
  rw [o.vectorFormHodgeStar_apply_of_even even_two hkl]
  have h := b.sum_sum_inner_smul_ιMulti_two (o.hodgeStar hkl (ιMulti ℝ 2 ![u, w]))
  simp_rw [o.inner_hodgeStar_ιMulti_two hkl] at h
  rw [eq_inv_smul_iff₀ two_ne_zero, ← map_smul, ← h]
  simp only [map_sum, map_smul]

/-- *The divergence of the Hodge dual of a Bianchi family vanishes.* If a family of {lean}`W`-valued
two-forms on an oriented four-dimensional inner product space satisfies the Bianchi identity
$`T u (v \land w) + T v (w \land u) + T w (u \land v) = 0`, then for every orthonormal basis
$`(e_i)` and every vector {lean}`a`, $`\sum_i (\star T(e_i))(a \wedge e_i) = 0`. -/
theorem sum_vectorFormHodgeStar_apply_ιMulti_eq_zero (b : OrthonormalBasis ι ℝ E)
    (T : E → ⋀[ℝ]^2 E →ₗ[ℝ] W)
    (hT : ∀ u v w, T u (ιMulti ℝ 2 ![v, w]) + T v (ιMulti ℝ 2 ![w, u]) +
      T w (ιMulti ℝ 2 ![u, v]) = 0) (a : E) :
    ∑ i, o.vectorFormHodgeStar hkl (T (b i)) (ιMulti ℝ 2 ![a, b i]) = 0 := by
  simp_rw [o.vectorFormHodgeStar_apply_ιMulti_two hkl b, ← Finset.smul_sum]
  rw [Fintype.sum_sum_sum_smul_eq_zero_of_cyclic (fun i k l ↦ o.volumeForm ![a, b i, b k, b l])
    (fun i k l ↦ T (b i) (ιMulti ℝ 2 ![b k, b l]))
    (fun i k l ↦ o.volumeForm.map_fin_four_cycle _ _ _ _)
    (fun i k l ↦ hT _ _ _), smul_zero]

/-- *The divergence of a Bianchi family is twice that of its self-dual part.* Under the Bianchi
identity, $`\sum_i T(e_i)(a \wedge e_i) = 2 \sum_i T^+(e_i)(a \wedge e_i)` with
$`T^+ = (T + \star T) / 2`. For $`T(v) = \nabla_v F` the right side involves $`(\nabla_v F)^+`; it
is $`2 d_\nabla^* F^+` once $`\nabla_v` commutes with $`\star`. -/
theorem sum_apply_ιMulti_eq_two_smul_sum_vectorFormSelfDualPart (b : OrthonormalBasis ι ℝ E)
    (T : E → ⋀[ℝ]^2 E →ₗ[ℝ] W)
    (hT : ∀ u v w, T u (ιMulti ℝ 2 ![v, w]) + T v (ιMulti ℝ 2 ![w, u]) +
      T w (ιMulti ℝ 2 ![u, v]) = 0) (a : E) :
    ∑ i, T (b i) (ιMulti ℝ 2 ![a, b i]) =
      (2 : ℝ) • ∑ i, o.vectorFormSelfDualPart hkl (T (b i)) (ιMulti ℝ 2 ![a, b i]) := by
  simp_rw [vectorFormSelfDualPart_apply, LinearMap.smul_apply, LinearMap.add_apply,
    ← Finset.smul_sum, Finset.sum_add_distrib,
    o.sum_vectorFormHodgeStar_apply_ιMulti_eq_zero hkl b T hT a, add_zero, smul_smul]
  norm_num

/-- *The divergence of a Bianchi family is twice that of its anti-self-dual part.* Under the Bianchi
identity, $`\sum_i T(e_i)(a \wedge e_i) = 2 \sum_i T^-(e_i)(a \wedge e_i)` with
$`T^- = (T - \star T) / 2`. For $`T(v) = \nabla_v F` the right side involves $`(\nabla_v F)^-`; it
is $`2 d_\nabla^* F^-` once $`\nabla_v` commutes with $`\star`. -/
theorem sum_apply_ιMulti_eq_two_smul_sum_vectorFormAntiSelfDualPart (b : OrthonormalBasis ι ℝ E)
    (T : E → ⋀[ℝ]^2 E →ₗ[ℝ] W)
    (hT : ∀ u v w, T u (ιMulti ℝ 2 ![v, w]) + T v (ιMulti ℝ 2 ![w, u]) +
      T w (ιMulti ℝ 2 ![u, v]) = 0) (a : E) :
    ∑ i, T (b i) (ιMulti ℝ 2 ![a, b i]) =
      (2 : ℝ) • ∑ i, o.vectorFormAntiSelfDualPart hkl (T (b i)) (ιMulti ℝ 2 ![a, b i]) := by
  simp_rw [vectorFormAntiSelfDualPart_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    ← Finset.smul_sum, Finset.sum_sub_distrib,
    o.sum_vectorFormHodgeStar_apply_ιMulti_eq_zero hkl b T hT a, sub_zero, smul_smul]
  norm_num

end Orientation
