/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import scripts.DocRoles

set_option doc.verso true

/-!
# Christoffel symbols in a coordinate frame

Torsion-freedom of a covariant derivative on the tangent bundle says that $`\nabla_X Y - \nabla_Y X`
is the Lie bracket $`[X, Y]`. Since the vector fields of a coordinate frame commute, a torsion-free
connection satisfies $`\nabla_{\partial_i} \partial_j = \nabla_{\partial_j} \partial_i`. This is the
classical symmetry $`\Gamma^k_{ij} = \Gamma^k_{ji}` of the Christoffel symbols in a chart, and gives
the corresponding symmetry of the model-space Christoffel map.

The Christoffel map read in the canonical trivialization at a point $`x` is also the covariant
derivative at $`x` of the vector fields with constant coordinates in the chart at $`x`.

## Main results

* {forward}`TauCeti.Manifold.covariantDerivative_localFrame_comm`: a torsion-free covariant
  derivative differentiates a coordinate frame symmetrically.
* {forward}`TauCeti.Manifold.christoffelSymbol_comm`,
  {forward}`TauCeti.Manifold.christoffelMap_comm` and
  {forward}`TauCeti.Manifold.christoffelForm_comm`: the Christoffel symbols, Christoffel map and
  Christoffel form of a torsion-free covariant derivative are symmetric in their two lower
  arguments.
* {forward}`TauCeti.Manifold.covariantDerivative_extend_eq_christoffelMap`: at $`x`, the covariant
  derivative of the vector field with constant coordinates $`w` in the chart at $`x` is the
  Christoffel map.

## References

* M. P. do Carmo, _Riemannian Geometry_, Birkhäuser, 1992, Ch. 2, §3, the symmetry of the
  Riemannian connection in a coordinate system.
* J. M. Lee, _Introduction to Riemannian Manifolds_, GTM 176, 2nd ed., 2018, Problem 4-6(b).
-/

public section

open Bundle Manifold Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {x : M}
  [IsManifold I (minSmoothness 𝕜 2) M]

section Christoffel

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- *A torsion-free connection differentiates the coordinate frame symmetrically*: in the chart
at {lean}`x₀`, $`\nabla_{\partial_i} \partial_j = \nabla_{\partial_j} \partial_i`. -/
theorem covariantDerivative_localFrame_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j : ι) :
    cov ((trivializationAt E (TangentSpace I) x₀).localFrame b j) x
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) =
      cov ((trivializationAt E (TangentSpace I) x₀).localFrame b i) x
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j x) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hframe (l : ι) :
      MDiffAt (T% ((trivializationAt E (TangentSpace I) x₀).localFrame b l)) x :=
    (contMDiffAt_localFrame_of_mem 1 _ b l hbase).mdifferentiableAt one_ne_zero
  have h := (CovariantDerivative.isTorsionFree_iff cov).mp ht (hframe i) (hframe j)
  rwa [mlieBracket_localFrame_trivializationAt b x₀ hx i j, sub_eq_zero] at h

/-- *The Christoffel symbols of a torsion-free connection are symmetric in their lower indices*:
$`\Gamma^k_{ij} = \Gamma^k_{ji}` in the frame of the canonical tangent-bundle trivialization at
{lean}`x₀`. -/
theorem christoffelSymbol_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j k : ι) :
    christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x =
      christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov j i k x := by
  rw [christoffelSymbol_apply, christoffelSymbol_apply,
    covariantDerivative_localFrame_comm ht b x₀ hx i j]

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [Fintype ι]

omit [CompleteSpace E] in
/-- *The Christoffel map of a torsion-free connection is symmetric.* Read in the canonical
tangent-bundle trivialization at {lean}`x₀`, the model-space Christoffel map of a torsion-free
covariant derivative is a symmetric bilinear map. -/
theorem christoffelMap_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (v w : E) :
    christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x v w =
      christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x w v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  -- A continuous bilinear map is determined by its values on a pair of basis vectors.
  have hsymm : christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x =
      (christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x).flip := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe]
    refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.flip_apply]
    rw [christoffelMap_apply_basis b _ hbase i j, christoffelMap_apply_basis b _ hbase j i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [christoffelSymbol_comm ht b x₀ hx i j k]
  conv_lhs => rw [hsymm]
  rw [ContinuousLinearMap.flip_apply]

omit [CompleteSpace E] in
/-- *The Christoffel form of a torsion-free connection is symmetric.* In the frame of the canonical
tangent-bundle trivialization at {lean}`x₀`, the Christoffel form of a torsion-free covariant
derivative is a symmetric bilinear map on each tangent space of the chart. -/
theorem christoffelForm_comm (ht : cov.IsTorsionFree) (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (u w : TangentSpace I x) :
    christoffelForm b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x u w =
      christoffelForm b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x₀).baseSet)) x w u := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have h := christoffelMap_comm ht b x₀ hx
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 x u)
    ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 x w)
  rw [christoffelMap_apply, christoffelMap_apply,
    Trivialization.symmL_continuousLinearMapAt _ hbase,
    Trivialization.symmL_continuousLinearMapAt _ hbase] at h
  simpa only [Trivialization.symmL_continuousLinearMapAt _ hbase] using
    congrArg ((trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x) h

omit [CompleteSpace E] in
/-- *The Christoffel map in the chart at a point.* At {lean}`x`, a covariant derivative
differentiates the extension $`W` = {lean}`FiberBundle.extend E w` of a tangent vector {lean}`w` at
{lean}`x`, the vector field with constant coordinates {lean}`w` in the canonical tangent-bundle
trivialization at {lean}`x`, along {lean}`v` by the Christoffel map read in that trivialization:
$`\nabla_v W = \Gamma(w, v)`. -/
theorem covariantDerivative_extend_eq_christoffelMap (b : Basis ι 𝕜 E) (v w : TangentSpace I x) :
    cov (FiberBundle.extend E w) x v =
      christoffelMap b (cov.isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x w v := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have h := covariantDerivative_symm_apply_symm b (cov.isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I) x).baseSet)) hx w v
  rw [← extend_eq_trivializationAt_symm] at h
  -- `v : TangentSpace I x` only matches the lemma's `u : E` when given explicitly.
  simpa only [TangentBundle.trivializationAt_symm_apply_self,
    TangentBundle.trivializationAt_symm_apply_self (I := I) x v] using h

end Christoffel

end TauCeti.Manifold
