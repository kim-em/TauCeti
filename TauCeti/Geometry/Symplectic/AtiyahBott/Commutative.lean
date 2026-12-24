/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Commutative
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Reduced
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The Atiyah–Bott form on $`H^1_A` is symplectic for a commutative structure group

Let $`P \to \Sigma` be a smooth principal $`G`-bundle over a closed oriented surface, whose
structure group $`G` is commutative, such as a torus, and let $`\kappa` be a symmetric nondegenerate
bilinear form on its Lie algebra $`\mathfrak{g}`. For a connection form $`A`, the Atiyah–Bott form
$`\Omega([a], [b]) = \int_{\Sigma} \kappa(a \land b)` descends to the first cohomology
$`H^1_A(\Sigma; \operatorname{ad} P)` of the deformation complex
({name}`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm`). This file proves that it is
nondegenerate there
({forward}`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_nondegenerate_of_isMulCommutative`),
hence a symplectic form on $`H^1_A(\Sigma; \operatorname{ad} P)`, which, when $`A` is flat, is the
tangent space of the moduli space of flat connections at $`[A]`; by
{name}`TauCeti.PrincipalBundle.finrank_adCohomologyOne_eq_two_mul_genus_mul_of_isMulCommutative` it
has dimension $`2g \dim \mathfrak{g}` on a surface of genus $`g`. Equivalently, the closed tensorial
one-forms that are Ω-orthogonal to all closed ones are exactly the infinitesimal gauge directions
$`d_A \xi`
({forward (full := TauCeti.PrincipalBundle.forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq_of_isMulCommutative)}`forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq_of_isMulCommutative`,
in the namespace {name}`TauCeti.PrincipalBundle`).

For a commutative group, $`H^1_A(\Sigma; \operatorname{ad} P)` is the de Rham cohomology of
$`\Sigma` with coefficients in $`\mathfrak{g}`
({name}`TauCeti.PrincipalBundle.adCohomologyOneEquivPi`) and $`\Omega` is the wedge-and-integration
pairing of $`\mathfrak{g}`-valued forms paired by $`\kappa`. Its nondegeneracy reduces to Poincaré
duality for real coefficients ({name}`TauCeti.deRhamCohomology.atiyahBottForm_nondegenerate`): if a
closed $`\mathfrak{g}`-valued one-form $`a` on $`\Sigma` has $`\int_{\Sigma} \kappa(a \land b) = 0`
for every closed $`b`, then for every $`z \in \mathfrak{g}` the real component $`\kappa(a, z)` pairs
to zero with every closed real one-form $`c`, testing against $`b = c z`, so it is exact. Every
functional on $`\mathfrak{g}` is such a component, $`\kappa` being nondegenerate, so $`a` is exact
({forward}`TauCeti.mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero`).

## Main results

* {forward}`TauCeti.mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero`: a closed
  $`\mathfrak{g}`-valued one-form on a closed oriented surface that is Ω-orthogonal to every closed
  one is exact.
* {forward}`TauCeti.PrincipalBundle.adCohomologyOne.atiyahBottForm_nondegenerate_of_isMulCommutative`:
  for a commutative structure group, the Atiyah–Bott form on $`H^1_A(\Sigma; \operatorname{ad} P)`
  is nondegenerate.
* {forward (full := TauCeti.PrincipalBundle.forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq_of_isMulCommutative)}`forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq_of_isMulCommutative`
  (in the namespace {name}`TauCeti.PrincipalBundle`): its null directions on the closed tensorial
  one-forms are the infinitesimal gauge directions.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §§6 and 9 (the symplectic form on the tangent
  spaces $`H^1` of the moduli space of flat connections).
* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces_, Duke Math. J. 80
  (1995), §1.2 (the nondegenerate alternating pairing on $`H^1_A(\Sigma; \operatorname{ad} P)`).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Closed $`\mathfrak{g}`-valued one-forms on a surface -/

section Base

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
  [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  (o : Manifold.Orientation I M (Fin 2)) {κ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] ℝ}

/-- *A closed $`\mathfrak{g}`-valued one-form Ω-orthogonal to the closed ones is exact.* On a closed
oriented surface, let {lean}`κ` be a bilinear form on the finite-dimensional space {lean}`𝔨` that is
nondegenerate in its first argument. If a closed {lean}`𝔨`-valued one-form {lean}`a` has
$`\int_M \kappa(a \land b) = 0` for every closed {lean}`𝔨`-valued one-form $`b`, then $`a = d\xi`
for a {lean}`𝔨`-valued function $`\xi`. -/
theorem mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) {a : SmoothForm I M 𝔨 1}
    (ha : a ∈ LinearMap.ker (mextDerivₗ I 1))
    (h : ∀ b ∈ LinearMap.ker (mextDerivₗ I 1), atiyahBottFormWith κ o a b = 0) :
    a ∈ LinearMap.range (mextDerivₗ I 0) := by
  rw [SmoothForm.mem_range_mextDerivₗ_iff_forall_mapCoeff]
  intro ℓ
  -- Every functional on `𝔨` is `κ(·, z)`: `u ↦ κ(u, ·)` is injective, so its flip is surjective.
  obtain ⟨z, hz⟩ := (LinearMap.flip_surjective_iff₁
      (B := ContinuousLinearMap.coeLM ℝ ∘ₗ (κ : 𝔨 →ₗ[ℝ] 𝔨 →L[ℝ] ℝ))).2
    ((injective_iff_map_eq_zero _).2 fun u hu ↦ hκ' u (LinearMap.congr_fun hu))
    (ℓ : 𝔨 →ₗ[ℝ] ℝ)
  obtain rfl : κ.flip z = ℓ := ContinuousLinearMap.ext (LinearMap.congr_fun hz)
  -- The component `κ(a, z)` is closed and pairs to zero with every closed real one-form `c`,
  -- tested against `b = c z`; by Poincaré duality it is exact.
  have hc : SmoothForm.mapCoeff (κ.flip z) a ∈ closedForms I M 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mapCoeff,
      LinearMap.mem_ker.1 ha, map_zero]
  have hzero : deRhamCohomology.mk I 1 ⟨_, hc⟩ = 0 :=
    (deRhamCohomology.atiyahBottForm_nondegenerate o).1 _ fun y ↦ by
      obtain ⟨c, rfl⟩ := deRhamCohomology.mk_surjective I 1 y
      have hb : SmoothForm.mapCoeff ((ContinuousLinearMap.id ℝ ℝ).smulRight z) c.val ∈
          LinearMap.ker (mextDerivₗ I 1) := by
        rw [LinearMap.mem_ker, SmoothForm.mextDerivₗ_mapCoeff,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 c.property, map_zero]
      have h' := h _ hb
      rw [atiyahBottFormWith_apply, ← SmoothForm.coe_wedgeWith,
        SmoothForm.wedgeWith_mapCoeff_smulRight, SmoothForm.coe_wedge] at h'
      rwa [deRhamCohomology.atiyahBottForm_mk, TauCeti.atiyahBottForm_apply]
  rwa [deRhamCohomology.mk_eq_zero_iff, exactForms_succ] at hzero

end Base

/-! ### The Atiyah–Bott form on $`H^1_A` -/

namespace PrincipalBundle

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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] [T2Space G] [IsMulCommutative G]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

omit [T2Space B] [FiniteDimensional ℝ EG] [T2Space G] in
/-- *For a commutative structure group the Atiyah–Bott form is that of the base*:
$`\Omega(a, b) = \int_{\Sigma} \kappa(a \land b)` for tensorial one-forms is the Atiyah–Bott form of
the $`\mathfrak{g}`-valued one-forms on the base to which they descend. -/
theorem atiyahBottForm_eq_atiyahBottFormWith_of_isMulCommutative
    (a b : adTensorialForms G P IB IG 1) :
    atiyahBottForm hκ o a b =
      atiyahBottFormWith κ o (adTensorialFormsEquiv G P IB IG 1 a)
        (adTensorialFormsEquiv G P IB IG 1 b) := by
  rw [atiyahBottForm_apply, adPairing_eq_wedgeWith_adTensorialFormsEquiv,
    atiyahBottFormWith_apply, SmoothForm.coe_wedgeWith]

/-- *The Atiyah–Bott form on $`H^1_A` is symplectic for a commutative structure group.* For a
connection form {lean}`A` on a principal bundle over a closed oriented surface whose structure group
is commutative, and a symmetric nondegenerate invariant bilinear form {lean}`κ`, the Atiyah–Bott
form $`\Omega([a], [b]) = \int_{\Sigma} \kappa(a \land b)` on $`H^1_A(\Sigma; \operatorname{ad} P)`
is nondegenerate. -/
theorem adCohomologyOne.atiyahBottForm_nondegenerate_of_isMulCommutative
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A) :
    (adCohomologyOne.atiyahBottForm hκ o hβ hκs hA).Nondegenerate := by
  refine (adCohomologyOne.atiyahBottForm_isAlt hκ o hβ hκs hA).isRefl
    |>.nondegenerate_iff_separatingLeft.2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := adCohomologyOne.mk_surjective hβ hA x
  obtain ⟨ψ, hψ⟩ := mem_range_mextDerivₗ_of_forall_atiyahBottFormWith_eq_zero o hκ'
    ((mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA).1 a.property) fun b hb ↦ by
      have hb' : (adTensorialFormsEquiv G P IB IG 1).symm b ∈
          LinearMap.ker (adCovariantExtDeriv hβ hA) := by
        rwa [mem_ker_adCovariantExtDeriv_iff_of_isMulCommutative hβ hA,
          LinearEquiv.apply_symm_apply]
      have h := hx (adCohomologyOne.mk hβ hA ⟨_, hb'⟩)
      rwa [adCohomologyOne.atiyahBottForm_mk_mk,
        atiyahBottForm_eq_atiyahBottFormWith_of_isMulCommutative, LinearEquiv.apply_symm_apply] at h
  exact (adCohomologyOne.mk_eq_zero_iff hβ hA a).2
    (LinearMap.mem_range.1
      ((mem_range_adCovariantDeriv_iff_of_isMulCommutative hβ hA).2 ⟨ψ, hψ⟩))

/-- *The null directions of the Atiyah–Bott form on the closed tensorial one-forms are the gauge
directions.* For a commutative structure group, a tensorial one-form {lean}`a` with $`d_A a = 0` has
$`\Omega(a, b) = 0` for every tensorial one-form $`b` with $`d_A b = 0` exactly when $`a = d_A \xi`
for a section $`\xi` of $`\operatorname{ad}(P)`, a tangent vector of the gauge orbit. -/
theorem forall_atiyahBottForm_eq_zero_iff_exists_adCovariantDeriv_eq_of_isMulCommutative
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (a : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    (∀ b : LinearMap.ker (adCovariantExtDeriv hβ hA),
        atiyahBottForm hκ o (a : adTensorialForms G P IB IG 1) b = 0) ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = a := by
  rw [← adCohomologyOne.mk_eq_zero_iff]
  refine ⟨fun h ↦ (adCohomologyOne.atiyahBottForm_nondegenerate_of_isMulCommutative hκ o hβ hκs
    hκ' hA).1 _ fun y ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := adCohomologyOne.mk_surjective hβ hA y
    rw [adCohomologyOne.atiyahBottForm_mk_mk, h b]
  · rw [← adCohomologyOne.atiyahBottForm_mk_mk hκ o hβ hκs, h, map_zero, LinearMap.zero_apply]

end PrincipalBundle

end TauCeti
