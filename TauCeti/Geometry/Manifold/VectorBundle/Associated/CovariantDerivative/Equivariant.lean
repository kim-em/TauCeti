/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Topology.FiberBundle.Associated.Principal
import scripts.DocRoles

set_option doc.verso true

/-!
# Induced covariant derivatives along a morphism of principal bundles

Let $`P` be a smooth principal $`G`-bundle and $`Q` a smooth principal $`H`-bundle over the same
base $`B`, and let $`\varphi : P \to Q` be a smooth fibrewise map that is equivariant along a
homomorphism $`\rho : G \to H`, $`\varphi (p \cdot g) = \varphi p \cdot \rho g`. This covers a
reduction of $`Q` to a subgroup and a lift of $`Q` along a covering homomorphism, such as a
$`\operatorname{Spin}^c` structure over the frame bundle. If $`G` acts linearly on $`F` through
$`\rho`, then $`[p, v] \mapsto [\varphi p, v]` identifies $`P \times_G F` with $`Q \times_H F`
({name}`TauCeti.AssociatedBundle.equivOfEquivariant`).

Connection forms $`A` on $`P` and $`A'` on $`Q` are _related by $`\varphi`_ when
$`\varphi^* A' = d\rho \circ A`, where $`d\rho` is the differential of $`\rho` at the identity.
Related connection forms induce the same covariant derivative under this identification:

$`\nabla^{A'}_v (\varphi_* \sigma) = \varphi_* (\nabla^A_v \sigma)`

({forward}`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`). Near a point, write
$`\sigma = [s, w]` along a local section $`s` of $`P`; then
$`\varphi_* \sigma = [\varphi \circ s, w]`, the local potential of $`A'` along $`\varphi \circ s` is
$`d\rho` of that of $`A` along $`s`, and $`d\rho(\xi)` acts on $`F` as $`\xi` does
({name}`MonoidHom.fundamentalLinearMap_groupLieAlgebraMap`). The local expression $`d + \rho_*(A)`
of the induced connection
({name}`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) thus gives the same
coefficient in the frames $`s` and $`\varphi \circ s`.

When $`d\rho` is a linear isomorphism $`e`, as for a covering homomorphism, every connection form
$`A'` on $`Q` lifts to the connection form $`e^{-1} \circ \varphi^* A'` on $`P`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`), and the two are related
by $`\varphi`. So the covariant derivative induced by the lift agrees with the one induced by $`A'`
({forward}`TauCeti.AssociatedBundle.covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant`).
For a $`\operatorname{Spin}^c` structure $`P`, mapped to the fibre product $`Q` of the oriented
orthonormal frame bundle and the determinant circle bundle along the covering
$`\operatorname{Spin}^c(n) \to \operatorname{SO}(n) \times \operatorname{U}(1)`, this compares the
connection that a lifted $`\operatorname{Spin}^c` connection induces on
$`P \times_{\operatorname{Spin}^c(n)} \mathbb{R}^n` with the one that the underlying pair of
connections induces on $`Q \times_{\operatorname{SO}(n) \times \operatorname{U}(1)} \mathbb{R}^n`.

## Main results

* {forward}`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`: related connection
  forms induce the same covariant derivative.
* {forward}`TauCeti.AssociatedBundle.covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant`:
  the case of a connection form lifted along a homomorphism with invertible differential.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections) and Chapter III, §1 (covariant differentiation on
  associated bundles).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §11.8 and §11.10 (connections induced on associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti.ManifoldTotalSpace TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G H F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  [DistribMulAction H F] [SMulCommClass H ℝ F] [ContinuousSMul H F]
  [ContMDiffSMul IH 𝓘(ℝ, F) 1 H F]

/-- *Related connection forms induce the same covariant derivative.* Let $`\varphi : P \to Q` be a
smooth fibrewise map equivariant along {lean}`ρ : G →* H`, with {lean}`ρ` differentiable at the
identity and {lean}`G` acting on {lean}`F` through {lean}`ρ`, and let {lean}`A`, {lean}`A'` be
connection forms on {lean}`P`, {lean}`Q` related by {lean}`φ`, $`\varphi^* A' = d\rho \circ A`. For
a section {lean}`σ` of $`P \times_G F` differentiable at {lean}`x`, its image
$`\varphi_* \sigma = [\varphi(p), v]` in $`Q \times_H F`
({name}`TauCeti.AssociatedBundle.equivOfEquivariant`) satisfies

$`\nabla^{A'}_v (\varphi_* \sigma) = \varphi_* (\nabla^A_v \sigma)`. -/
theorem covariantDerivative_equivOfEquivariant (ρ : G →* H) (hρ : MDifferentiableAt IG IH ρ 1)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφs : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) φ))
    (hF : ∀ (g : G) (v : F), g • v = ρ g • v)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hφs A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH) A)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A' (fun y ↦ equivOfEquivariant ρ φ hφ hF y (σ y)) x v =
      equivOfEquivariant ρ φ hφ hF x (covariantDerivative A σ x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  -- Near `x`, `σ = [s, w]` with `s` the preferred section of `P` at `x`.
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set w : B → F := fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2
  have hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x := by
    rw [← preferredSection_def]
    exact mdifferentiableAt_preferredSection x
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) w x := (mdifferentiableAt_section_iff IB σ).1 hσ
  have hσs : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (w y) :=
    eventually_eq_mk_symm_one_trivializationAt_snd (mem_baseSet_trivializationAt G P x) σ
  -- The image of `σ` is `[s', w]` for the local section `s' = φ ∘ s` of `Q`.
  set s' : ∀ y, Q y := fun y ↦ φ y (s y)
  have hs's : (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) =
      fiberwiseMap φ ∘ fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩ :=
    funext fun y ↦ (fiberwiseMap_homeomorph φ ⟨y, s y⟩).symm
  have hφx : MDifferentiableAt (IB.prod IG) (IB.prod IH) (fiberwiseMap (F := G) (F' := H) φ)
      (ManifoldTotalSpace.homeomorph G P ⟨x, s x⟩) :=
    (hφs _).mdifferentiableAt (by simp)
  have hs' : MDifferentiableAt IB (IB.prod IH)
      (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) x := by
    rw [hs's]
    exact hφx.comp x hs
  have hφσ : ∀ᶠ y in 𝓝 x, equivOfEquivariant ρ φ hφ hF y (σ y) = mk H (s' y) (w y) := by
    filter_upwards [hσs] with y hy
    rw [hy, equivOfEquivariant_mk]
  -- The local potential of `A'` along `s' = φ ∘ s` is `dρ` of that of `A` along `s`. The
  -- coefficients `ξ` live in `GroupLieAlgebra IG G`, which is `EG` only up to unfolding, so the
  -- rewrites below name the coefficient map `dρ` explicitly.
  set ξ : GroupLieAlgebra IG G := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]
  have hpot : mpullback (F := EH) IB (IB.prod IH)
      (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) A'.val x ![v] =
      ρ.groupLieAlgebraMap IG IH ξ := by
    -- The coefficient map `dρ` commutes with the pullback along `s`.
    rw [hs's, mpullback_comp_at hs hφx, ← SmoothForm.coe_mpullback _ hφs, hAA',
      SmoothForm.coe_mapCoeff (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH) A,
      TauCeti.mpullback_mapCoeff (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH) _ A.val,
      RoughForm.mapCoeff_apply (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH)]
    -- Left: `dρ` of the pulled-back value read in `EG`; right: `dρ ξ` with `ξ` that value read in
    -- `GroupLieAlgebra IG G`. The arguments agree once `GroupLieAlgebra IG G` unfolds to `EG`.
    exact congrArg (ρ.groupLieAlgebraMap IG IH) rfl
  -- Both sides are the class of the same coefficient, in the frame `s'`; `dρ ξ` acts on `F` as
  -- `ξ` does.
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA' hs' hw hφσ,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hw hσs, hpot, equivOfEquivariant_mk,
    ρ.fundamentalLinearMap_groupLieAlgebraMap hρ hF ξ]

/-- *Lifted connection forms induce the same covariant derivative.* Let $`\varphi : P \to Q` be a
smooth fibrewise map equivariant along {lean}`ρ : G →* H`, whose differential at the identity is a
continuous linear isomorphism {lean}`e`, as for a covering homomorphism, and let {lean}`G` act on
{lean}`F` through {lean}`ρ`. For a connection form {lean}`A'` on {lean}`Q`, its lift
$`e^{-1} \circ \varphi^* A'` to {lean}`P`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`) induces on
$`P \times_G F` the covariant derivative that {lean}`A'` induces on $`Q \times_H F`: for a section
{lean}`σ` differentiable at {lean}`x`,

$`\nabla^{A'}_v (\varphi_* \sigma) = \varphi_* (\nabla^{e^{-1} \circ \varphi^* A'}_v \sigma)`. -/
theorem covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant (ρ : G →* H)
    (hρ : MDifferentiableAt IG IH ρ 1) (e : EG ≃L[ℝ] EH)
    (he : (e : EG →L[ℝ] EH) = ρ.groupLieAlgebraMap IG IH)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφs : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) φ))
    (hF : ∀ (g : G) (v : F), g • v = ρ g • v)
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1} (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A' (fun y ↦ equivOfEquivariant ρ φ hφ hF y (σ y)) x v =
      equivOfEquivariant ρ φ hφ hF x (covariantDerivative
        (SmoothForm.mapCoeff (e.symm : EH →L[ℝ] EG) (SmoothForm.mpullback _ hφs A')) σ x v) := by
  refine covariantDerivative_equivOfEquivariant ρ hρ φ hφ hφs hF
    (hA'.mapCoeff_symm_mpullback ρ hφs
      (fun g ↦ fiberwiseMap_smul (f := fun a ↦ op (ρ a.unop)) (fun b p a ↦ hφ b p a.unop) (op g))
      e he) hA' ?_ hσ v
  -- `dρ ∘ e⁻¹` is the identity, since `dρ = e`.
  rw [← he, SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_comp_coe_symm,
    SmoothForm.mapCoeff_id, LinearMap.id_apply]

end TauCeti.AssociatedBundle
