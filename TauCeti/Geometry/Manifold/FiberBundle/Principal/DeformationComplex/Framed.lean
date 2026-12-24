/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Finsupp
import scripts.DocRoles

set_option doc.verso true

/-!
# The framed deformation space of a flat connection

Let $`A` be a flat connection form on a smooth principal $`G`-bundle $`P \to B`, with Lie algebra
$`\mathfrak{g}`, and fix a point $`x_0` of the total space. The _based_ (or framed) gauge group
consists of the gauge transformations equal to $`1` at $`x_0`; its Lie algebra is the space of
sections $`\xi` of the adjoint bundle with $`\xi(x_0) = 0`, the kernel of the evaluation map
$`\operatorname{evalAdTensorialForms}(x_0) : \Omega^0(B; \operatorname{ad} P) \to \mathfrak{g}`,
$`\xi \mapsto \xi(x_0)`. The first-order deformations of $`A` among flat connections, modulo the
infinitesimal based gauge action, form the *framed deformation space*

$`T_{\mathrm{fr}} = \ker (d_A : \Omega^1 \to \Omega^2) / d_A \{\xi \in \Omega^0 \mid \xi(x_0) = 0\}`

({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace`). It differs from the first cohomology
$`H^1_A(B; \operatorname{ad} P)` ({name}`TauCeti.PrincipalBundle.adCohomologyOne`) by the
infinitesimal gauge directions that the based gauge group does not see, which are parametrized by
their value at $`x_0`:

* Every class of $`H^1_A` lifts: the projection $`T_{\mathrm{fr}} \to H^1_A`
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne`) is surjective.
* The *coboundary* $`\mathfrak{g} \to T_{\mathrm{fr}}`, $`v \mapsto [d_A \xi]` for any section
  $`\xi` with $`\xi(x_0) = v`
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary`), is well defined because
  two such sections differ by a based section, and is defined on all of $`\mathfrak{g}` because
  sections of $`\operatorname{ad}(P)` take every value at $`x_0`
  ({name}`TauCeti.PrincipalBundle.exists_adTensorialForms_zero_apply_eq`).
* The sequence $`\mathfrak{g} \to T_{\mathrm{fr}} \to H^1_A \to 0` is exact
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.exact_coboundary_toCohomologyOne`),
  and the kernel of the coboundary consists of the values at $`x_0` of the parallel sections, the
  elements of $`H^0_A(B; \operatorname{ad} P) = \ker (d_A : \Omega^0 \to \Omega^1)`
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`). So the coboundary
  induces an injective map from $`\mathfrak{g}` modulo these values
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot`), and
  $`0 \to \mathfrak{g} / \operatorname{ev}(H^0_A) \to T_{\mathrm{fr}} \to H^1_A \to 0` is a short
  exact sequence.
* When $`H^1_A` is finite-dimensional, so is $`T_{\mathrm{fr}}`, and
  $`\dim T_{\mathrm{fr}} + \dim \operatorname{ev}(H^0_A) = \dim H^1_A + \dim \mathfrak{g}`
  ({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`).

The sequence is the de Rham side of the exact sequence
$`0 \to \mathfrak{g} / H^0_A \to Z^1 \to H^1_A \to 0` of the framed moduli of flat connections over
a surface, in which the framed deformation space is compared with the group cocycles
$`Z^1(\pi_1\Sigma; \mathfrak{g}_{\operatorname{Ad} \rho})` of the holonomy representation $`\rho`.
Over a preconnected base a parallel section is determined by its value at $`x_0`, being constant
along horizontal paths, so $`ev(H^0_A)` is a copy of $`H^0_A`, and the dimension count reads
$`\dim T_{\mathrm{fr}} = \dim H^1_A + \dim \mathfrak{g} - \dim H^0_A`
({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`).

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace` applied to hβ, hA and x₀: the framed
  deformation space.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne`: its projection onto
  $`H^1_A(B; \operatorname{ad} P)`.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary`: the coboundary
  $`\mathfrak{g} \to T_{\mathrm{fr}}`.

## Main results

* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.exact_coboundary_toCohomologyOne`,
  {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne_surjective`: exactness
  of $`\mathfrak{g} \to T_{\mathrm{fr}} \to H^1_A \to 0`.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.ker_coboundary`: the kernel of the
  coboundary is the set of values at $`x_0` of the parallel sections.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot_injective`: the induced
  map from $`\mathfrak{g}` modulo these values is injective.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_map_eq`: the
  dimension count.
* {forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.finrank_add_finrank_ker_adCovariantDeriv_eq`:
  the dimension count $`\dim T_{\mathrm{fr}} + \dim H^0_A = \dim H^1_A + \dim \mathfrak{g}` over a
  connected base.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the deformation complex of a flat connection).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function Manifold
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
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]

/-! ### The framed deformation space -/

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The *framed deformation space* of a connection form {lean}`A` at a point {lean}`x₀` of the total
space: the tensorial one-forms $`b` with $`d_A b = 0` modulo the covariant derivatives $`d_A \xi` of
the sections $`\xi` of the adjoint bundle with $`\xi(x_0) = 0`. For a flat connection, it is the
space of first-order deformations of {lean}`A` among flat connections modulo the infinitesimal
action of the gauge transformations equal to $`1` at {lean}`x₀`. -/
abbrev adFramedDeformationSpace (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Type _ :=
  LinearMap.ker (adCovariantExtDeriv hβ hA) ⧸
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
      (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype

/-- The additive group structure of the framed deformation space, the one of a quotient module.
Recorded as an instance because finding it through the quotient of the kernel exhausts the
typeclass budget. -/
instance (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    AddCommGroup (adFramedDeformationSpace hβ hA x₀) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of the framed deformation space, the one of a quotient
module. -/
instance (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    Module ℝ (adFramedDeformationSpace hβ hA x₀) :=
  Submodule.Quotient.module _

namespace adFramedDeformationSpace

variable (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P)

/-- The *class* in the framed deformation space of a tensorial one-form $`b` with $`d_A b = 0`. -/
def mk :
    LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  Submodule.mkQ _

theorem mk_apply (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ b = Submodule.Quotient.mk b :=
  (rfl)

/-- Every element of the framed deformation space is the class of a closed tensorial one-form. -/
theorem mk_surjective : Surjective (mk hβ hA x₀) :=
  Submodule.mkQ_surjective _

/-- A closed tensorial one-form has zero class in the framed deformation space exactly when it is
the covariant derivative $`d_A \xi` of a section $`\xi` of the adjoint bundle with $`\xi(x_0) = 0`.
-/
@[simp]
theorem mk_eq_zero_iff (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ b = 0 ↔
      ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv hβ hA ξ = b := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.mem_map]
  simp only [LinearMap.mem_ker]

/-- Two closed tensorial one-forms have the same class in the framed deformation space exactly when
they differ by the covariant derivative $`d_A \xi` of a section $`\xi` of the adjoint bundle with
$`\xi(x_0) = 0`. -/
theorem mk_eq_mk_iff (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mk hβ hA x₀ a = mk hβ hA x₀ b ↔
      ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧
        adCovariantDeriv hβ hA ξ = (a : adTensorialForms G P IB IG 1) - b := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- The based exact one-forms are among the exact ones: the submodule quotiented out by the framed
deformation space lies in the one quotiented out by $`H^1_A(B; \operatorname{ad} P)`. -/
private theorem comap_map_le_comap_range :
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype ≤
      (LinearMap.range (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype :=
  Submodule.comap_mono (LinearMap.map_le_range)

/-- The *projection of the framed deformation space onto the first cohomology*
$`H^1_A(B; \operatorname{ad} P)`, induced by the identity on closed tensorial one-forms. -/
def toCohomologyOne : adFramedDeformationSpace hβ hA x₀ →ₗ[ℝ] adCohomologyOne hβ hA :=
  Submodule.factor (comap_map_le_comap_range hβ hA x₀)

@[simp]
theorem toCohomologyOne_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    toCohomologyOne hβ hA x₀ (mk hβ hA x₀ b) = adCohomologyOne.mk hβ hA b := by
  rw [mk_apply, adCohomologyOne.mk_apply]
  exact Submodule.factor_mk (comap_map_le_comap_range hβ hA x₀) b

/-- *Every class of $`H^1_A(B; \operatorname{ad} P)` lifts to the framed deformation space.* -/
theorem toCohomologyOne_surjective : Surjective (toCohomologyOne hβ hA x₀) :=
  Submodule.factor_surjective (comap_map_le_comap_range hβ hA x₀)

/-! ### The coboundary -/

section Coboundary

variable (hF : gaugeCurvature β A = 0)

/-- The classes $`[d_A \xi]` of the covariant derivatives of the sections of the adjoint bundle, for
a flat connection. They vanish on the sections with $`\xi(x_0) = 0`, so they factor through the
evaluation at {lean}`x₀`, which gives the coboundary. -/
private def mkAdCovariantDeriv :
    adTensorialForms G P IB IG 0 →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  mk hβ hA x₀ ∘ₗ (adCovariantDeriv hβ hA).codRestrict _
    (adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF)

private theorem mkAdCovariantDeriv_apply (ξ : adTensorialForms G P IB IG 0) :
    mkAdCovariantDeriv hβ hA x₀ hF ξ =
      mk hβ hA x₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ :=
  (rfl)

/-- The class $`[d_A \xi]` vanishes for a section $`\xi` with $`\xi(x_0) = 0`. -/
private theorem ker_evalAdTensorialForms_le_ker_mkAdCovariantDeriv :
    LinearMap.ker (evalAdTensorialForms IB IG x₀) ≤
      LinearMap.ker (mkAdCovariantDeriv hβ hA x₀ hF) := fun ξ hξ ↦ by
  rw [LinearMap.mem_ker, mkAdCovariantDeriv_apply, mk_eq_zero_iff]
  exact ⟨ξ, hξ, rfl⟩

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- The *coboundary* $`\mathfrak{g} \to T_{\mathrm{fr}}` of a flat connection into its framed
deformation space: it sends $`v \in \mathfrak{g}` to the class $`[d_A \xi]` of the covariant
derivative of any section $`\xi` of the adjoint bundle with $`\xi(x_0) = v`
({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundary_eval`). These are the
infinitesimal gauge directions which the based gauge group does not see. -/
def coboundary : EG →ₗ[ℝ] adFramedDeformationSpace hβ hA x₀ :=
  (LinearMap.ker (evalAdTensorialForms IB IG x₀)).liftQ (mkAdCovariantDeriv hβ hA x₀ hF)
      (ker_evalAdTensorialForms_le_ker_mkAdCovariantDeriv hβ hA x₀ hF) ∘ₗ
    ((evalAdTensorialForms IB IG x₀).quotKerEquivOfSurjective
      (evalAdTensorialForms_surjective x₀)).symm.toLinearMap

/-- The coboundary of the value $`\xi(x_0)` of a section of the adjoint bundle is the class of its
covariant derivative $`d_A \xi`. -/
theorem coboundary_eval (ξ : adTensorialForms G P IB IG 0) :
    coboundary hβ hA x₀ hF ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0) =
      mk hβ hA x₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ := by
  rw [← evalAdTensorialForms_apply, coboundary, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.liftQ_apply, mkAdCovariantDeriv_apply]

/-- *The coboundary lands in the kernel of the projection to $`H^1_A`*: the class of $`d_A \xi` in
$`H^1_A(B; \operatorname{ad} P)` vanishes. -/
@[simp]
theorem toCohomologyOne_coboundary (v : EG) :
    toCohomologyOne hβ hA x₀ (coboundary hβ hA x₀ hF v) = 0 := by
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [evalAdTensorialForms_apply, coboundary_eval, toCohomologyOne_mk]
  exact adCohomologyOne.mk_adCovariantDeriv hβ hA hF ξ

/-- *Exactness of $`\mathfrak{g} \to T_{\mathrm{fr}} \to H^1_A`.* An element of the framed
deformation space projects to zero in $`H^1_A(B; \operatorname{ad} P)` exactly when it is the
coboundary of an element of $`\mathfrak{g}`. -/
theorem exact_coboundary_toCohomologyOne :
    Exact (coboundary hβ hA x₀ hF) (toCohomologyOne hβ hA x₀) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (LinearMap.ext (toCohomologyOne_coboundary hβ hA x₀ hF)) fun c hc ↦ ?_
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA x₀ c
  rw [toCohomologyOne_mk, adCohomologyOne.mk_eq_zero_iff] at hc
  obtain ⟨ξ, hξ⟩ := hc
  refine ⟨(ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ 0, ?_⟩
  rw [coboundary_eval]
  exact congrArg _ (Subtype.ext hξ)

/-- The coboundary has the same range as the kernel of the projection to
$`H^1_A(B; \operatorname{ad} P)`. -/
theorem range_coboundary :
    LinearMap.range (coboundary hβ hA x₀ hF) = LinearMap.ker (toCohomologyOne hβ hA x₀) :=
  ((LinearMap.exact_iff).1 (exact_coboundary_toCohomologyOne hβ hA x₀ hF)).symm

/-- *The kernel of the coboundary consists of the values of the parallel sections.* An element
$`v \in \mathfrak{g}` has zero coboundary exactly when $`v = \xi(x_0)` for a section $`\xi` of the
adjoint bundle with $`d_A \xi = 0`, that is, for an element of $`H^0_A(B; \operatorname{ad} P)`. -/
theorem ker_coboundary :
    LinearMap.ker (coboundary hβ hA x₀ hF) =
      (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) := by
  ext v
  obtain ⟨η, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [LinearMap.mem_ker, evalAdTensorialForms_apply, coboundary_eval, mk_eq_zero_iff,
    Submodule.mem_map]
  constructor
  · rintro ⟨ζ, hζ, hdζ⟩
    refine ⟨η - ζ, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hdζ.symm
    · rw [map_sub, hζ, sub_zero, evalAdTensorialForms_apply]
  · rintro ⟨ξ, hξ, hξη⟩
    refine ⟨η - ξ, by rw [map_sub, hξη, evalAdTensorialForms_apply, sub_self], ?_⟩
    rw [map_sub, LinearMap.mem_ker.1 hξ, sub_zero]

/-- The map induced by the coboundary on $`\mathfrak{g}` modulo the values at {lean}`x₀` of the
parallel sections of the adjoint bundle. It is injective
({forward}`TauCeti.PrincipalBundle.adFramedDeformationSpace.coboundaryQuot_injective`), so with
{name}`TauCeti.PrincipalBundle.adFramedDeformationSpace.toCohomologyOne` it forms the short exact
sequence $`0 \to \mathfrak{g} / \operatorname{ev}(H^0_A) \to T_{\mathrm{fr}} \to H^1_A \to 0`. -/
def coboundaryQuot :
    EG ⧸ (LinearMap.ker (adCovariantDeriv hβ hA)).map (evalAdTensorialForms IB IG x₀) →ₗ[ℝ]
      adFramedDeformationSpace hβ hA x₀ :=
  Submodule.liftQ _ (coboundary hβ hA x₀ hF) (ker_coboundary hβ hA x₀ hF).ge

@[simp]
theorem coboundaryQuot_mk (v : EG) :
    coboundaryQuot hβ hA x₀ hF (Submodule.Quotient.mk v) = coboundary hβ hA x₀ hF v :=
  (rfl)

/-- The map induced by the coboundary on $`\mathfrak{g}` modulo the values of the parallel sections
is injective. -/
theorem coboundaryQuot_injective : Injective (coboundaryQuot hβ hA x₀ hF) :=
  LinearMap.ker_eq_bot.1 <|
    Submodule.ker_liftQ_eq_bot _ _ _ (ker_coboundary hβ hA x₀ hF).le

/-- *Exactness of $`0 \to \mathfrak{g} / \operatorname{ev}(H^0_A) \to T_{\mathrm{fr}} \to H^1_A`* in
the middle. -/
theorem exact_coboundaryQuot_toCohomologyOne :
    Exact (coboundaryQuot hβ hA x₀ hF) (toCohomologyOne hβ hA x₀) := by
  rw [LinearMap.exact_iff, coboundaryQuot, Submodule.range_liftQ, range_coboundary]

/-! ### The dimension count -/

include hF in
/-- *The framed deformation space of a flat connection is finite-dimensional when
$`H^1_A(B; \operatorname{ad} P)` is*: it is an extension of $`H^1_A` by the image of the
finite-dimensional Lie algebra under the coboundary. -/
theorem finiteDimensional [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    FiniteDimensional ℝ (adFramedDeformationSpace hβ hA x₀) :=
  Module.Finite.of_exact (exact_coboundary_toCohomologyOne hβ hA x₀ hF)
    (toCohomologyOne_surjective hβ hA x₀)

include hF in
/-- *The dimension of the framed deformation space.* For a flat connection with finite-dimensional
$`H^1_A(B; \operatorname{ad} P)`,
$`\dim T_{\mathrm{fr}} + \dim \operatorname{ev}(H^0_A) = \dim H^1_A + \dim \mathfrak{g}`, where
$`ev(H^0_A)` is the space of values at {lean}`x₀` of the parallel sections of the adjoint bundle. -/
theorem finrank_add_finrank_map_eq [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ ((LinearMap.ker (adCovariantDeriv hβ hA)).map
          (evalAdTensorialForms IB IG x₀)) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  have := finiteDimensional hβ hA x₀ hF
  -- Rank–nullity for the surjective projection and for the coboundary.
  have hπ := LinearMap.finrank_range_add_finrank_ker (toCohomologyOne hβ hA x₀)
  have hδ := LinearMap.finrank_range_add_finrank_ker (coboundary hβ hA x₀ hF)
  rw [LinearMap.range_eq_top.2 (toCohomologyOne_surjective hβ hA x₀), finrank_top,
    ← range_coboundary hβ hA x₀ hF] at hπ
  rw [ker_coboundary] at hδ
  omega

include hF in
/-- *The dimension of the framed deformation space of a flat connection*, over a connected base and
for finite-dimensional $`H^1_A(B; \operatorname{ad} P)`:
$`\dim T_{\mathrm{fr}} + \dim H^0_A = \dim H^1_A + \dim \mathfrak{g}`, where $`H^0_A` is the space
of parallel sections of the adjoint bundle. So
$`\dim T_{\mathrm{fr}} = \dim H^1_A + \dim \mathfrak{g} - \dim H^0_A`. -/
theorem finrank_add_finrank_ker_adCovariantDeriv_eq [PreconnectedSpace B] [T2Space G]
    [FiniteDimensional ℝ (adCohomologyOne hβ hA)] :
    Module.finrank ℝ (adFramedDeformationSpace hβ hA x₀) +
        Module.finrank ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) =
      Module.finrank ℝ (adCohomologyOne hβ hA) + Module.finrank ℝ EG := by
  have h := finrank_add_finrank_map_eq hβ hA x₀ hF
  rw [hA.map_evalAdTensorialForms_ker_adCovariantDeriv hβ x₀] at h
  rwa [hA.finrank_ker_adCovariantDeriv_eq hβ x₀]

end Coboundary

end adFramedDeformationSpace

end TauCeti.PrincipalBundle
