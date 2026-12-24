/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.EquivariantDarboux
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic model of a Hamiltonian action at a fixed point

Let a compact Lie group $`G`, not necessarily commutative or connected, act smoothly on a
finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving $`\sigma`, with
moment map $`\mu : M \to \mathfrak{g}^*` ($`d\langle\mu, \xi\rangle = \iota_{\xi_M} \sigma`), and
let $`p` be a fixed point of the action. At $`p` the isotropy algebra is all of $`\mathfrak{g}`
({name}`TauCeti.isotropy_fundamental_eq_top_of_forall_smul_eq`), and $`\xi \in \mathfrak{g}` acts on
$`(T_p M, \sigma_p)` by the generator $`A_{\xi} \in sp(T_p M, \sigma_p)` of the one-parameter group
$`t \mapsto d(\exp(t \xi))_p` ({name}`TauCeti.isotropyLinearization`,
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.isotropySkewAdjoint`). Its quadratic moment map is

$`\mu_V(v)(\xi) = \tfrac{1}{2} \sigma_p(A_{\xi} v, v)`,

the linear symplectic moment map {name}`TauCeti.SymplecticForm.linearMomentMap` composed with
$`\xi \mapsto A_{\xi}`.

This file proves that near $`p` the action, the form and the moment map are those of this linear
model ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_quadraticModelChart`): there is a smooth
chart of $`M` at $`p` with values in $`T_p M` and $`p \mapsto 0`, whose source is connected and
$`G`-invariant, such that

* $`g` acts in it by its differential $`d(g \cdot \cdot)_p`;
* it pulls the constant form $`\sigma_p` back to $`\sigma`;
* it sends the fundamental vector field $`\xi_M` to the linear vector field $`v \mapsto A_{\xi} v`;
* the moment map is the quadratic model up to its value at $`p`:
  $`\mu = \mu(p) + \mu_V \circ \operatorname{chart}`.

This is the local normal form of a Hamiltonian action at a fixed point, the case $`H = K = G`,
$`\mathfrak{m} = \mathfrak{q} = 0` of the Marle–Guillemin–Sternberg model
$`G \times_H (\mathfrak{m}^* \times V)`, in which the symplectic slice $`V` is all of $`T_p M`. For
a commutative $`G` the further splitting of $`(T_p M, \sigma_p)` into complex lines by characters
gives the weight normal form
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm")}`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`.

The chart is the equivariant Darboux chart, whose source is connected
({name}`TauCeti.SmoothTwoForm.IsSymplectic.exists_equivariant_darbouxChart`). Differentiating
$`\operatorname{chart}(\exp(t \xi) \cdot x) = d(\exp(t \xi))_p(\operatorname{chart}(x))` at $`t = 0`
shows that the chart sends $`\xi_M` to $`A_{\xi}`
({name}`TauCeti.mfderiv_fundamentalVectorField_eq_isotropyLinearization`). Both $`\mu^{\xi}` and
$`\mu_V^{\xi} \circ \operatorname{chart}` then have differential
$`\sigma_p(A_{\xi}(\operatorname{chart}(x)), d\operatorname{chart}_x \cdot)`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.mfderiv_sub_comp_eq_zero`), so their difference is
constant on the connected source, and it vanishes at $`p`. Equivariance of $`\mu` is not used.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_quadraticModelChart`: the quadratic model of a
  Hamiltonian action of a compact Lie group at a fixed point.

## References

* V. Guillemin and S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics* (Jerusalem, 1982), Math. Phys. Stud. 6, Reidel, 1984,
  161–175.
* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* E. Lerman and R. Sjamaar, _Stratified symplectic spaces and reduction_, Ann. of Math. 134
  (1991), 375–422, Section 2 (the quadratic moment map at a fixed point).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {p : M}

namespace SmoothTwoForm.IsMomentMap

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [IsManifold I ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [T2Space G] [BoundarylessManifold I G] [I'.Boundaryless] [T2Space M] [I.Boundaryless]
  [IsManifold I ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Let a chart with preconnected source pull a constant symplectic form $`\omega` back to {lean}`σ`
and send $`\xi_M` to the linear vector field of some $`A \in sp(E', \omega)`. Then on its source the
component $`\mu^{\xi}` of a moment map is its value at the point {lean}`y` sent to $`0` plus the
quadratic Hamiltonian
$`\tfrac{1}{2} \omega(A \operatorname{chart}(\cdot), \operatorname{chart}(\cdot))`. -/
private theorem apply_eq_add_linearMomentMap
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {chart : PartialDiffeomorph I' 𝓘(ℝ, E') M E' ∞} (hsrc : IsPreconnected chart.source)
    {ωₚ : SymplecticForm E'}
    (hform : ∀ x ∈ chart.source, ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = ωₚ (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (ξ : GroupLieAlgebra I G) (A : skewAdjointLieSubalgebra ωₚ.toBilinForm)
    (hgen : ∀ x ∈ chart.source, mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' ξ x) =
      (A : Module.End ℝ E') (chart x))
    {x y : M} (hx : x ∈ chart.source) (hy : y ∈ chart.source) (hy0 : chart y = 0) :
    μ x ξ = μ y ξ + ωₚ.linearMomentMap (chart x) A := by
  -- `μ^ξ` and the quadratic Hamiltonian `Q` read in the chart have the same differential.
  set Q : E' → ℝ := fun v ↦ ωₚ.linearMomentMap v A
  have hQ : Differentiable ℝ Q :=
    (contMDiff_iff_contDiff.1 (ωₚ.isMomentMap_linearMomentMap.contMDiff A)).differentiable
      (by simp)
  set F : M → ℝ := (fun z ↦ μ z ξ) - Q ∘ chart
  have hF {z : M} (hz : z ∈ chart.source) :
      MDifferentiableAt I' 𝓘(ℝ) F z ∧ mfderiv I' 𝓘(ℝ) F z = 0 :=
    hμ.mfderiv_sub_comp_eq_zero (chart.mdifferentiableAt (by simp) hz) (hform z hz)
      (by rw [InfinitesimalAction.fundamental_apply]; exact hgen z hz) (hQ _)
      (ωₚ.fderiv_linearMomentMap_apply A _)
  have h : F x = F y := MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
    (fun w hw ↦ (hF hw).1.mdifferentiableWithinAt) chart.open_source hsrc (fun w hw ↦ (hF hw).2)
    hx hy
  have h0 : ωₚ.linearMomentMap (chart y) A = 0 := by
    rw [hy0]
    simp
  simp only [F, Q, Pi.sub_apply, Function.comp_apply, h0, sub_zero] at h
  linarith

/-- *The quadratic model at a fixed point.* Let a compact Lie group {lean}`G` act smoothly on a
finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving {lean}`σ`, with
moment map {lean}`μ`, and let {lean}`p` be a fixed point. Then there is a smooth chart of {lean}`M`
at {lean}`p` with values in $`T_p M`, sending {lean}`p` to $`0`, whose source is preconnected and
{lean}`G`-invariant, such that

* $`g` acts in it by its differential $`d(g \cdot \cdot)_p`;
* it pulls the constant form $`\sigma_p` back to {lean}`σ`;
* its differential sends the fundamental vector field $`\xi_M` to $`A_{\xi}`, the generator of
  $`t \mapsto d(\exp(t \xi))_p`;
* $`\mu = \mu(p) + \mu_V \circ \operatorname{chart}` on its source, for the quadratic moment map
  $`\mu_V(v)(\xi) = \tfrac{1}{2} \sigma_p(A_{\xi} v, v)` of the isotropy representation.

At {lean}`p` every $`\xi` lies in the isotropy algebra
({name}`isotropy_fundamental_eq_top_of_forall_smul_eq`). -/
theorem exists_quadraticModelChart
    (hμ : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hp : ∀ g : G, g • p = p) :
    ∃ chart : PartialDiffeomorph I' 𝓘(ℝ, E') M E' ∞,
      p ∈ chart.source ∧ chart p = 0 ∧ IsPreconnected chart.source ∧
      (∀ g : G, ∀ x ∈ chart.source,
        g • x ∈ chart.source ∧ chart (g • x) = mfderiv I' I' (g • ·) p (chart x)) ∧
      (∀ x ∈ chart.source, ∀ v w : TangentSpace I' x,
        σ.eval₂ x v w = hσ.isNondegenerate.symplecticFormAt p
          (mvfderiv I' chart x v) (mvfderiv I' chart x w)) ∧
      (∀ x ∈ chart.source, ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p,
        mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' (ξ : GroupLieAlgebra I G) x) =
          isotropyLinearization I' p ξ (chart x)) ∧
      ∀ x ∈ chart.source, ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p,
        μ x ξ = μ p ξ + (hσ.isNondegenerate.symplecticFormAt p).linearMomentMap (chart x)
          (hσ.isNondegenerate.isotropySkewAdjoint (fun g _ ↦ hG g) ξ) := by
  obtain ⟨chart, hpc, hcp, hsrc, hequiv, hform, -⟩ :=
    hσ.exists_equivariant_darbouxChart (IG := I) hG hp
  -- The chart sends `ξ_M` to the linear vector field `v ↦ A_ξ v`.
  have hgen {x : M} (hx : x ∈ chart.source)
      (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy p) :
      mfderiv I' 𝓘(ℝ, E') chart x (fundamentalVectorField I' (ξ : GroupLieAlgebra I G) x) =
        isotropyLinearization I' p ξ (chart x) :=
    mfderiv_fundamentalVectorField_eq_isotropyLinearization (chart.mdifferentiableAt (by simp) hx)
      (fun g ↦ (hequiv g x hx).2) ξ
  refine ⟨chart, hpc, hcp, hsrc, hequiv, hform, fun x hx ↦ hgen hx, fun x hx ξ ↦ ?_⟩
  -- `μ^ξ` and `μ_V^ξ ∘ chart` differ by a constant on the source, and `μ_V^ξ` vanishes at
  -- `chart p = 0`.
  have hA := hσ.isNondegenerate.coe_isotropySkewAdjoint_apply (fun g _ ↦ hG g) ξ
  exact apply_eq_add_linearMomentMap hμ hsrc hform ξ _
    (fun y hy ↦ (hgen hy ξ).trans (hA _).symm) hx hpc hcp

end SmoothTwoForm.IsMomentMap

end TauCeti
