/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed
import scripts.DocRoles

set_option doc.verso true

/-!
# The dimension of the framed deformation space through the holonomy representation

Let $`A` be a flat connection form on a smooth principal $`G`-bundle $`P \to B` over a connected
finite-dimensional base without boundary, with Lie algebra $`\mathfrak{g}`, and fix a point $`x_0`
of the total space over $`b`. Its framed deformation space
$`T_{\mathrm{fr}} = \ker(d_A : \Omega^1 \to \Omega^2) / d_A \{\xi \in \Omega^0 \mid \xi(x_0) = 0\}`
({name}`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is the first-order deformation space of
the framed moduli of flat connections at $`A`, and it sits in the short exact sequence
$`0 \to \mathfrak{g} / \operatorname{ev}(H^0_A) \to T_{\mathrm{fr}} \to H^1_A \to 0`, where
$`ev(H^0_A)` is the space of values at $`x_0` of the parallel sections of the adjoint bundle
({name}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`). Over a
connected base $`ev(H^0_A)` is a copy of $`H^0_A`, so
$`\dim T_{\mathrm{fr}} + \dim H^0_A = \dim H^1_A + \dim \mathfrak{g}`
({name}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`),
for finite-dimensional $`H^1_A(B; \operatorname{ad} P)`. This file writes the dimension count in
terms of the holonomy representation.

The values at $`x_0` of the parallel sections are the invariants
$`\mathfrak{g}^{\operatorname{Ad} \rho}` of the adjoint action of the holonomy representation
$`\rho : \pi_1(B, b) \to G`, a monoid homomorphism, based at $`x_0`
({name}`TauCeti.PrincipalBundle.IsConnectionForm.range_evalKerAdCovariantDeriv_eq_invariants`), so
$`\dim T_{\mathrm{fr}} + \dim \mathfrak{g}^{\operatorname{Ad} \rho} = \dim H^1_A + \dim \mathfrak{g}`
({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_invariants_eq`), for
finite-dimensional $`H^1_A`. Here $`\mathfrak{g} / \mathfrak{g}^{\operatorname{Ad} \rho}` is the
space of group coboundaries $`B^1(\pi_1(B, b); \mathfrak{g}_{\operatorname{Ad} \rho})`, the image of
$`v \mapsto (\gamma \mapsto \operatorname{Ad}(\rho(\gamma))(v) - v)`, so this count has the same
form as the dimension count of the sequence $`0 \to \mathfrak{g} / H^0 \to Z^1 \to H^1 \to 0` of
group cohomology. The identification of $`T_{\mathrm{fr}}` with the group cocycles
$`Z^1(\pi_1(B, b); \mathfrak{g}_{\operatorname{Ad} \rho})` is not proved here.

## Main results

* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_invariants_eq`:
  $`\dim T_{\mathrm{fr}} + \dim \mathfrak{g}^{\operatorname{Ad} \rho} = \dim H^1_A + \dim \mathfrak{g}`
  for finite-dimensional $`H^1_A`.

## References

* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the deformation complex of a flat
  connection).
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.adFramedDeformationSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PreconnectedSpace B] [T2Space G]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
  (x₀ : ManifoldTotalSpace G P) (hF : gaugeCurvature β A = 0)

include hF in
/-- *The dimension of the framed deformation space through the holonomy representation*, over a
connected base and for finite-dimensional $`H^1_A(B; \operatorname{ad} P)`:
$`\dim T_{\mathrm{fr}} + \dim \mathfrak{g}^{\operatorname{Ad} \rho} = \dim H^1_A + \dim \mathfrak{g}`,
where $`\mathfrak{g}^{\operatorname{Ad} \rho}` is the space of invariants of the adjoint action of
the holonomy representation $`\rho` of $`\pi_1(B, b)` based at {lean}`x₀`. -/
theorem finrank_add_finrank_invariants_eq [CompleteSpace EG] [BoundarylessManifold IG G]
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)]
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b : B}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ (Representation.invariants ((Lie.adjointRepresentation ℝ IG G).comp
          (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  rw [← hA.finrank_ker_adCovariantDeriv_eq_finrank_invariants hβ hF hp x₀ hx₀]
  exact finrank_add_finrank_ker_adCovariantDeriv_eq hβ hA x₀ hF

end TauCeti.PrincipalBundle.adFramedDeformationSpace
