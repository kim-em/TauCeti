/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import scripts.DocRoles

set_option doc.verso true

/-!
# Parallel sections of a flat connection are the invariants of its holonomy representation

Let $`A` be a flat connection form on a smooth principal $`G`-bundle $`P \to B` over a connected
finite-dimensional base without boundary, with Lie algebra $`\mathfrak{g}`, and fix a point $`x_0`
of the total space over $`b`. Its holonomy representation $`\rho`, a group homomorphism from
$`\pi_1(B, b)` to $`G` ({name}`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`) is
defined on homotopy classes of continuous loops, through the covering of the base by the total space
with the leaf topology of $`A`. Composed with the adjoint representation it makes $`\mathfrak{g}` a
representation $`\mathfrak{g}_{\operatorname{Ad} \rho}` of the fundamental group. This file proves
that evaluation at $`x_0` identifies the parallel sections of the adjoint bundle, the space
$`H^0_A(B; \operatorname{ad} P) = \ker(d_A : \Omega^0(B; \operatorname{ad} P) \to \Omega^1(B; \operatorname{ad} P))`,
with the invariants of this representation, the degree-zero group cohomology
$`H^0(\pi_1(B, b); \mathfrak{g}_{\operatorname{Ad} \rho})`:

$`H^0_A(B; \operatorname{ad} P) \simeq \mathfrak{g}^{\operatorname{Ad} \rho}`

({forward}`TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivInvariants`). This is
the comparison of the de Rham cohomology of the deformation complex of a flat connection with the
group cohomology of its holonomy representation, in degree zero.

Evaluation at $`x_0` already identifies $`H^0_A(B; \operatorname{ad} P)` with the holonomy
invariants ({name}`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv`), the
elements of $`\mathfrak{g}` fixed by the adjoint action of the holonomies along $`C^2` loops
({name}`TauCeti.PrincipalBundle.holonomyInvariants`). So it suffices to compare the two ways of
fixing $`\mathfrak{g}`, by the holonomies of $`C^2` loops and by the holonomy representation of the
classes of all continuous loops.

* *$`C^2` holonomies are values of the holonomy representation.* A $`C^2` loop from time $`s` to
  time $`t`, reparametrized affinely to $`[0, 1]`, is a continuous loop whose class the holonomy
  representation sends to the holonomy of the $`C^2` loop
  ({name}`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomySet_subset_range_holonomy`, in
  the file on the holonomy representation).
* *Parallel sections are locally constant on the leaves.* On the image of a horizontal local section
  $`s` over an open set $`U`, a parallel section $`\xi` has zero derivative along $`ds`, so
  $`\xi \circ s` is locally constant; these images form a basis of the leaf topology of a flat
  connection, so $`\xi` is locally constant for the leaf topology
  ({forward (full := TauCeti.PrincipalBundle.WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero)}`WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero`,
  in the namespace {name}`TauCeti.PrincipalBundle`).
* *Parallel sections are invariant under the holonomy representation.* The lift through $`x_0` of a
  continuous loop is continuous for the leaf topology and ends at $`x_0 \cdot \rho(\gamma)`, so
  $`\xi(x_0) = \xi(x_0 \cdot \rho(\gamma)) = \operatorname{Ad}(\rho(\gamma)^{-1}) \xi(x_0)`
  ({forward}`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_mem_invariants`). No
  $`C^2` representative of the loop is needed.

Together, the holonomy invariants are exactly the invariants of
$`\mathfrak{g}_{\operatorname{Ad} \rho}`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomyInvariants_eq_invariants`), and
$`\dim H^0_A(B; \operatorname{ad} P) = \dim \mathfrak{g}^{\operatorname{Ad} \rho}`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq_finrank_invariants`).

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.evalKerAdCovariantDeriv_mem_invariants`: the
  value at $`x_0` of a parallel section is an invariant of $`\mathfrak{g}_{\operatorname{Ad} \rho}`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.holonomyInvariants_eq_invariants`: the holonomy
  invariants of a flat connection are the invariants of $`\mathfrak{g}_{\operatorname{Ad} \rho}`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv_eq_invariants`:
  the values at $`x_0` of the parallel sections of the adjoint bundle are the invariants of
  $`\mathfrak{g}_{\operatorname{Ad} \rho}`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.kerAdCovariantDerivEquivInvariants`: evaluation
  at $`x_0` as a linear isomorphism
  $`H^0_A(B; \operatorname{ad} P) \simeq \mathfrak{g}^{\operatorname{Ad} \rho}`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans. Roy.
  Soc. London Ser. A 308 (1983), 523–615, Section 6 (the deformation complex of a flat connection
  and the cohomology of the fundamental group with coefficients in
  $`\mathfrak{g}_{\operatorname{Ad} \rho}`).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke Math. J. 80
  (1995), 737–756, §1 (the de Rham and group cohomology of $`\mathfrak{g}_{\operatorname{Ad} \rho}`
  in low degrees).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace WithHorizontalLeafTopology

/-! ### Parallel sections are locally constant on the leaves -/

section Flat

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]

/-- *A parallel section is locally constant on the leaves of a flat connection*: for a flat
connection form {lean}`A` and a zero-form {lean}`ξ` with $`d_A \xi = 0`, the map {lean}`ξ` is
locally constant on the total space with the leaf topology of {lean}`A`. -/
theorem isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hd : gaugeCovariantDeriv β A ξ = 0) :
    IsLocallyConstant fun x : WithHorizontalLeafTopology A ↦ ξ.val x.toTotalSpace 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨s, U, hU, hs, b, hbU, rfl⟩ := exists_isHorizontalSectionOn_mem_image_mk hβ hA hF x
  have hξ : MDifferentiable (IB.prod IG) 𝓘(ℝ, EG) fun y ↦ ξ.val y 0 :=
    ξ.contMDiff_apply_zero.mdifferentiable (by simp)
  -- `ξ ∘ s` has zero derivative on `U`, so it is constant near `b`.
  have hconst : (fun c ↦ ξ.val (s c) 0) =ᶠ[𝓝 b] fun _ ↦ ξ.val (s b) 0 := by
    refine MDifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
      (fun c hc ↦ ((hξ (s c)).comp c (hs.mdifferentiableAt hU hc)).mdifferentiableWithinAt) hU
      (fun c hc ↦ ?_) hbU
    ext v
    rw [mfderiv_comp_apply c (hξ (s c)) (hs.mdifferentiableAt hU hc)]
    exact mfderiv_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hd (hs.mfderiv_mem c hc v)
  obtain ⟨V, hVc, hV, hbV⟩ := mem_nhds_iff.1 (inter_mem hconst (hU.mem_nhds hbU))
  filter_upwards [(isOpen_image_mk (hs.mono fun c hc ↦ (hVc hc).2) hV).mem_nhds ⟨b, hbV, rfl⟩]
  rintro _ ⟨c, hc, rfl⟩
  exact (hVc hc).1

end Flat

end WithHorizontalLeafTopology

/-! ### The parallel sections are the invariants of $`\mathfrak{g}_{\operatorname{Ad} \rho}` -/

namespace IsConnectionForm

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- *A parallel section is invariant under the holonomy representation*: for a flat connection form
{lean}`A`, a parallel section {lean}`ξ` of the adjoint bundle and a point {lean}`x₀` over {lean}`b`,
the value $`\xi(x_0)` is fixed by the adjoint action of the holonomy $`\rho(\gamma)` of every class
$`\gamma \in \pi_1(B, b)`. -/
theorem evalKerAdCovariantDeriv_mem_invariants (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    evalKerAdCovariantDeriv hβ hA x₀ ξ ∈
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  set η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0 :=
    ((ξ : adTensorialForms G P IB IG 0) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)
  have hη : IsAdTensorialForm η :=
    mem_adTensorialForms.mp (ξ : adTensorialForms G P IB IG 0).property
  have hd : gaugeCovariantDeriv β A η = 0 := (mem_ker_adCovariantDeriv_iff hβ hA).mp ξ.property
  refine (Representation.mem_invariants _ _).2 fun γ ↦ ?_
  rw [MonoidHom.comp_apply, Lie.adjointRepresentation_apply, evalKerAdCovariantDeriv_apply]
  set c : Path b b := Quotient.out (FundamentalGroup.toPath γ)
  have hγ : γ = FundamentalGroup.fromPath (.mk c) := (FundamentalGroup.fromPath_mk_out γ).symm
  have hc₀ :
      c.toContinuousMap 0 = WithHorizontalLeafTopology.proj (⟨x₀⟩ : WithHorizontalLeafTopology A) :=
    by simp [hx₀]
  -- The lift of `c` through `x₀` ends at `x₀ · ρ(γ)`.
  have hΓ₁ : hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 1 =
      ⟨op (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ) • x₀⟩ :=
    (WithHorizontalLeafTopology.holonomy_eq_iff hp hx₀ (hp.isCoveringMap.liftPath_lifts _ _ hc₀)
      (hp.isCoveringMap.liftPath_zero _ _ hc₀)).1 (hγ ▸ rfl)
  -- Along the lift, `ξ` is constant.
  have hconst : η.val (hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 1).toTotalSpace 0 =
      η.val (hp.isCoveringMap.liftPath c.toContinuousMap ⟨x₀⟩ hc₀ 0).toTotalSpace 0 :=
    ((WithHorizontalLeafTopology.isLocallyConstant_apply_of_gaugeCovariantDeriv_eq_zero hβ hA hF
      hd).comp_continuous (ContinuousMap.continuous _)).apply_eq_of_preconnectedSpace 1 0
  rw [hΓ₁, hp.isCoveringMap.liftPath_zero, hη.apply_op_smul_zero] at hconst
  conv_lhs => rw [← hconst]
  exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv _ _

variable [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G]

include hβ in
/-- *The holonomy invariants of a flat connection are the invariants of
$`\mathfrak{g}_{\operatorname{Ad} \rho}`.* Over a connected finite-dimensional base without
boundary, an element of the Lie algebra is fixed by the adjoint action of the holonomies of
{lean}`A` along the $`C^2` loops based at {lean}`x₀` exactly when it is fixed by the adjoint action
of the holonomy representation $`\rho` of $`\pi_1(B, b)` based at {lean}`x₀`. -/
theorem holonomyInvariants_eq_invariants [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomyInvariants A x₀ =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ mem_holonomyInvariants.2 fun h hh ↦ ?_⟩
  · -- `v` is the value of a parallel section, which is invariant under the holonomy
    -- representation.
    rw [← hA.range_evalKerAdCovariantDeriv hβ x₀] at hv
    obtain ⟨ξ, rfl⟩ := LinearMap.mem_range.1 hv
    exact hA.evalKerAdCovariantDeriv_mem_invariants hβ hF hp hx₀ ξ
  · -- A `C²` holonomy is a value of the holonomy representation.
    obtain ⟨γ, rfl⟩ :=
      WithHorizontalLeafTopology.holonomySet_subset_range_holonomy hA hp x₀ hx₀ hh
    simpa only [MonoidHom.comp_apply, Lie.adjointRepresentation_apply] using
      (Representation.mem_invariants _ _).1 hv γ

/-- *The values of the parallel sections are the invariants of
$`\mathfrak{g}_{\operatorname{Ad} \rho}`.* Over a connected finite-dimensional base without
boundary, the values at {lean}`x₀` of the parallel sections of the adjoint bundle of a flat
connection are exactly the elements of the Lie algebra fixed by the adjoint action of its holonomy
representation based at {lean}`x₀`. -/
theorem range_evalKerAdCovariantDeriv_eq_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.range (evalKerAdCovariantDeriv hβ hA x₀) =
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.range_evalKerAdCovariantDeriv hβ x₀).trans
    (hA.holonomyInvariants_eq_invariants hβ hF hp x₀ hx₀)

/-- *$`H^0_A(B; \operatorname{ad} P) \simeq`
$`H^0(\pi_1(B, b); \mathfrak{g}_{\operatorname{Ad} \rho})`.*
Over a connected finite-dimensional base without boundary, evaluation at {lean}`x₀` is a linear
isomorphism from the parallel sections of the adjoint bundle of a flat connection onto the
invariants of the adjoint action of its holonomy representation based at {lean}`x₀`. -/
def kerAdCovariantDerivEquivInvariants [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    LinearMap.ker (adCovariantDeriv hβ hA) ≃ₗ[ℝ]
      Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) :=
  (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀).trans
    (LinearEquiv.ofEq _ _ (hA.holonomyInvariants_eq_invariants hβ hF hp x₀ hx₀))

/-- The isomorphism of $`H^0_A(B; \operatorname{ad} P)` with the invariants of
$`\mathfrak{g}_{\operatorname{Ad} \rho}` is evaluation at {lean}`x₀`. -/
@[simp]
theorem kerAdCovariantDerivEquivInvariants_apply [PreconnectedSpace B] (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b)
    (ξ : LinearMap.ker (adCovariantDeriv hβ hA)) :
    (hA.kerAdCovariantDerivEquivInvariants hβ hF hp x₀ hx₀ ξ : GroupLieAlgebra IG G) =
      evalKerAdCovariantDeriv hβ hA x₀ ξ := by
  rw [kerAdCovariantDerivEquivInvariants, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    kerAdCovariantDerivEquivHolonomyInvariants_apply]

/-- *$`\dim H^0_A(B; \operatorname{ad} P) = \dim \mathfrak{g}^{\operatorname{Ad} \rho}`*: over a
connected finite-dimensional base without boundary, the parallel sections of the adjoint bundle of a
flat connection form a space of the dimension of the invariants of the adjoint action of its
holonomy representation. -/
theorem finrank_ker_adCovariantDeriv_eq_finrank_invariants [PreconnectedSpace B]
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) :=
  (hA.kerAdCovariantDerivEquivInvariants hβ hF hp x₀ hx₀).finrank_eq

end IsConnectionForm

end TauCeti.PrincipalBundle
