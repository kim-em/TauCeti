/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex-linear part of a connection preserves complex-multilinear forms

Let $`V` be a real vector bundle over a manifold $`M` with a complex structure $`J`, a section of
$`\operatorname{End}(V)` with $`J^2 = -1`, and let $`\nabla` be a connection on $`V`. A
$`\mathbb{C}`-valued real alternating form $`A` on a fibre of $`V` is _complex multilinear_ on
$`(V, J)` when

$`A(u_1, \ldots, J u_i, \ldots, u_k) = i A(u_1, \ldots, u_k)` for every slot $`i`.

These are the forms of type $`(k, 0)` on $`(V, J)`, and in the top complex degree $`k = n`, for $`V`
of real rank $`2 n`, they form the canonical line $`K = \Lambda^{n,0}` of $`(V, J)`.

Together with the flat connection $`d` on the trivial bundle $`M \times \mathbb{C}`
({name}`CovariantDerivative.trivial`), a connection on $`V` induces a connection on the bundle of
$`\mathbb{C}`-valued alternating forms on $`V`
({name}`CovariantDerivative.continuousAlternatingMap`). This file shows that for the complex-linear
part $`\nabla^c = \nabla - \frac{1}{2} J (\nabla J)` of $`\nabla`
({name}`CovariantDerivative.complexLinearPart`), the induced connection preserves the
complex-multilinear forms: if a differentiable form $`A` is complex multilinear near $`x`, then so
is its covariant derivative $`\nabla^c_v A` at $`x`
({forward}`CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`). So
$`\nabla^c` induces a connection on the bundle of $`(k, 0)`-forms, in particular on $`K`. This is
the case $`J_V = J`, $`J_W = i` of the general statement that the induced connection preserves
sections intertwining parallel endomorphisms
({name}`CovariantDerivative.continuousAlternatingMap_apply_update_apply`): $`J` is parallel for
$`\nabla^c` ({name}`CovariantDerivative.complexLinearPart_apply_comm`), and multiplication by $`i`
is parallel for $`d` ({name}`CovariantDerivative.trivial_comp_apply`). No integrability of $`J`, no
metric and no torsion condition on $`\nabla` are needed.

For the tangent bundle of an almost Hermitian manifold, with $`\nabla` the Levi-Civita connection,
$`\nabla^c` is the first canonical Hermitian connection, which also induces Taubes's canonical
connection $`A_0` on the anticanonical line $`K^{-1}` of a symplectic four-manifold. Its
identification with the determinant connection of the canonical $`\operatorname{Spin}^c` structure,
for which $`D_{A_0} u_0 = 0`, is not made here.

## Main results

* {forward}`CovariantDerivative.complexLinearPart_continuousAlternatingMap_apply_update_apply`: the
  connection induced by $`\nabla^c` on $`\mathbb{C}`-valued alternating forms preserves the forms
  that are complex multilinear on $`(V, J)`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Chapter IX,
  Section 3 (almost complex connections).
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1
  (1994), 809–822.
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c).
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold Topology

namespace CovariantDerivative

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {ι : Type*} [Fintype ι]
  (cov : CovariantDerivative I F V) {J : Π x : M, V x →L[ℝ] V x}

/-- *The complex-linear part of a connection preserves complex-multilinear forms.* Let {lean}`J` be
a complex structure on {lean}`V`, differentiable at {lean}`x`, and $`\nabla^c` the complex-linear
part of a connection $`\nabla` on {lean}`V`. If a $`\mathbb{C}`-valued alternating form {lean}`A` on
{lean}`V`, differentiable at {lean}`x`, is complex multilinear on $`(V, J)` near {lean}`x`, that is
$`A(u_1, \ldots, J u_i, \ldots, u_k) = i A(u_1, \ldots, u_k)` in every slot, then so is its
covariant derivative at {lean}`x` for the connection induced by $`\nabla^c` and the flat connection
on $`M \times \mathbb{C}`. In the top complex degree these forms are the canonical line
$`\Lambda^{n,0}` of $`(V, J)`, so $`\nabla^c` induces a connection on it. -/
theorem complexLinearPart_continuousAlternatingMap_apply_update_apply [DecidableEq ι]
    {A : Π x : M, V x [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ x} {x : M}
    (hA : MDifferentiableAt I (I.prod 𝓘(ℝ, F [⋀^ι]→L[ℝ] ℂ))
      (fun y ↦ TotalSpace.mk' (F [⋀^ι]→L[ℝ] ℂ)
        (E := fun z ↦ V z [⋀^ι]→L[ℝ] Bundle.Trivial M ℂ z) y (A y)) x)
    (hJ : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ V z →L[ℝ] V z) y (J y)) x)
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (V y))
    (hAJ : ∀ᶠ y in 𝓝 x, ∀ (u : ι → V y) (i : ι),
      A y (update u i (J y (u i))) = Complex.I * A y u)
    (v : TangentSpace I x) (u : ι → V x) (i : ι) :
    (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v
        (update u i (J x (u i))) =
      Complex.I * (cov.complexLinearPart J).continuousAlternatingMap ι (trivial ℂ) A x v u := by
  have h := continuousAlternatingMap_apply_update_apply (cov.complexLinearPart J) (trivial ℂ)
    (JW := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) hA hJ
    (fun hs v ↦ complexLinearPart_apply_comm hJ hJ2 hs v)
    (fun ht v ↦ trivial_comp_apply ht _ v)
    (by simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      using hAJ) v u i
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using h

end Complex

end CovariantDerivative
