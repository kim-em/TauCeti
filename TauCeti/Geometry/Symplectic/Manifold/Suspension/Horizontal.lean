/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Horizontal tangent planes and the vertical energy density of a symplectic suspension

Let $`\varphi` be a diffeomorphism of a locally compact Hausdorff smooth manifold $`M`, let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its smooth mapping
torus, with projection $`p : Y_{\varphi} \to \mathbb{R} / \mathbb{Z}`, vector field
$`T = \partial_t` and fiber form $`\sigma_v` of a $`\varphi`-invariant two-form $`\sigma`, and let
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}`. At each point of $`X_{\varphi}`
this file splits the tangent space as

$`T X_{\varphi} = H \oplus V`,

where the _horizontal plane_ $`H = \operatorname{span}(\partial_s, T)`
({forward}`TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace`) consists of the vectors whose
mapping torus component is a multiple of $`T`, and the _vertical space_ $`V`
({forward}`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`) is the pullback along the
projection $`X_{\varphi} \to Y_{\varphi}` of the vertical tangent space $`\ker dp` of the mapping
torus. The vertical component $`\xi_V` of a tangent vector $`\xi` is its image under Mathlib's
projection {name}`Submodule.projection` onto $`V` along $`H`.

Write $`\omega_v` for the fiber form $`\sigma_v` pulled back to $`X_{\varphi}`. Since $`\omega_v`
kills both $`\partial_s` and $`T`, it only sees vertical components:
$`\omega_v(\xi, \eta) = \omega_v(\xi_V, \eta_V)`. Now let $`J` be a smooth almost complex structure
on $`X_{\varphi}` of _block_ form at a point: $`J \partial_s = T` (hence $`J T = -\partial_s`) and
$`J` preserves $`V`. Then $`J` preserves $`H` too, and

$`\omega_v(\xi, J \xi) = \omega_v(\xi_V, J \xi_V)`

({forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_projection`). If
moreover $`\omega_v` tames the restriction of $`J` to $`V`, this is nonnegative, and it vanishes
exactly when $`\xi` is horizontal. For a smooth map $`u` from an almost complex manifold $`(C, j)`
that is pseudoholomorphic at $`c`, the Cauchy–Riemann equation
$`\operatorname{du}(j(e)) = J(\operatorname{du}(e))` turns this into the pointwise identity for the
vertical energy density

$`(u^* \omega_v)(e, j e) = \omega_v((\operatorname{du}(e))_V, J (\operatorname{du}(e))_V) \ge 0`,

with equality exactly when $`\operatorname{du}(e)` lies in the horizontal plane
({forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff`).
These pointwise statements are the local input to the classification of compact pseudoholomorphic
curves of zero $`\omega_v`-area in $`X_{\varphi}` as tori $`(\mathbb{R} / \mathbb{Z}) \times \gamma`
over closed orbits $`\gamma` of the suspension flow. The block hypotheses are imposed only at the
points used, and no compatibility of $`J` with the full symplectic form
$`\Omega = ds \land dt + \sigma_v` is needed.

Every tangent vector splits as $`\xi = v + a \partial_s + b T` with $`v \in V`
({forward}`TauCeti.SmoothMappingTorus.exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul`),
and in this splitting $`\Omega(\xi, \eta) = a d - c b + \omega_v(v, w)` for
$`\eta = w + c \partial_s + d T`
({forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`). For a block
structure, $`J \xi = J v - b \partial_s + a T`, so
$`\Omega(\xi, J \xi) = a^2 + b^2 + \omega_v(v, J v)`. Hence when $`\omega_v` tames $`J` on $`V`, the
form $`\Omega` tames $`J` at that point
({forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_apply_pos`). Conversely, the block form
is automatic for $`\Omega`-invariant structures: if $`J \partial_s = T` and $`J` preserves
$`\Omega`, then $`J` preserves $`V`
({forward}`TauCeti.SmoothMappingTorus.apply_mem_suspensionVerticalSubspace`).

## Main definitions

* {forward_lean}`TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace φ q`: the
  plane $`H = \operatorname{span}(\partial_s, T)` at $`q`.
* {forward_lean}`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace φ q`: the vertical
  space $`V`, the pullback of $`\ker dp`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace_eq_span`: $`H` is the span of
  $`\partial_s` and $`T`.
* {forward}`TauCeti.SmoothMappingTorus.mfderiv_snd_comp_mem_span_of_mem_suspensionHorizontalSubspace`:
  if the tangent image $`\operatorname{du}(e)` of a map $`u` into $`X_{\varphi}` is horizontal, then
  the mapping torus component of $`u` maps $`e` into the line spanned by $`T`.
* {forward}`TauCeti.SmoothMappingTorus.isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace`:
  $`T X_{\varphi} = V \oplus H`.
* {forward}`TauCeti.SmoothMappingTorus.symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff`,
  {forward}`TauCeti.SmoothMappingTorus.mem_suspensionVerticalSubspace_mk_iff`: in the coordinates
  $`(s, t, x)`, the vertical vectors are those of the form $`0 \partial_s + 0 \partial_t + v`.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_projection_projection`:
  $`\omega_v` only sees vertical components.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_mk`: in the coordinates
  $`(s, t, x)`, $`\omega_v` pairs $`a \partial_s + b \partial_t + v` with
  $`a' \partial_s + b' \partial_t + v'` to $`\sigma(v, v')`.
* {forward}`TauCeti.SmoothMappingTorus.apply_mem_suspensionHorizontalSubspace`: a block structure
  preserves $`H`.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_projection`:
  $`\omega_v(\xi, J \xi) = \omega_v(\xi_V, J \xi_V)` for a block structure.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_nonneg`,
  {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff`: under
  vertical tameness, $`\omega_v(\xi, J \xi) \ge 0`, with equality exactly for horizontal $`\xi`.
* {forward}`TauCeti.SmoothMappingTorus.exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul`,
  {forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`: the splitting
  $`\xi = v + a \partial_s + b T` of a tangent vector, and $`\Omega` in this splitting.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_apply_pos`: under vertical tameness,
  $`\Omega` tames a block structure.
* {forward}`TauCeti.SmoothMappingTorus.apply_mem_suspensionVerticalSubspace`: an $`\Omega`-invariant
  structure with $`J \partial_s = T` preserves $`V`.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_projection`,
  {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg`,
  {forward}`TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff`:
  the vertical energy density of a pseudoholomorphic map.
* {forward}`TauCeti.SmoothMappingTorus.mpullback_mpullback_snd_fiberForm_apply_basis_nonneg`: on a
  surface oriented so that the frames $`(e, j e)` are positive, the top form $`u^* \omega_v` is
  nonnegative on positively oriented frames.
* {forward}`TauCeti.SmoothMappingTorus.mpullback_mpullback_snd_fiberForm_eq_zero`: $`\omega_v` pulls
  back to zero along a map whose tangent images are horizontal.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic &
  Geometric Topology 5 (2005), 301–354 (block almost complex structures on
  $`\mathbb{R} \times Y_{\varphi}` and the pointwise nonnegativity of $`\omega_{\varphi}` on their
  holomorphic curves).
* Eleny-Nicoleta Ionel and Thomas H. Parker, _Gromov invariants and symplectic maps_,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  $`S^1 \times Y_{\varphi}`).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The horizontal and vertical subspaces -/

/-- The horizontal plane $`H = \operatorname{span}(\partial_s, T)` of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` at {lean}`q`: the tangent vectors
whose mapping torus component is a multiple of the vector field $`T = \partial_t`. -/
def suspensionHorizontalSubspace (q : UnitAddCircle × SmoothMappingTorus φ) :
    Submodule ℝ (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  ((⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ) q.1)).prod (ℝ ∙ timeVectorField φ q.2)).comap
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv.toLinearMap

/-- The vertical space $`V` of $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` at
{lean}`q`: the pullback along the projection $`X_{\varphi} \to Y_{\varphi}` of the vertical tangent
space $`\ker dp` of the mapping torus, so the tangent vectors with zero circle component and
vertical mapping torus component. -/
def suspensionVerticalSubspace (q : UnitAddCircle × SmoothMappingTorus φ) :
    Submodule ℝ (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  ((⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ) q.1)).prod
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2).ker).comap
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv.toLinearMap

variable {φ} {q : UnitAddCircle × SmoothMappingTorus φ}
  {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}

/-- A tangent vector of $`X_{\varphi}` is horizontal exactly when its mapping torus component is a
multiple of $`T`. -/
@[simp]
theorem mem_suspensionHorizontalSubspace_iff :
    ξ ∈ suspensionHorizontalSubspace φ q ↔
      (Manifold.tangentSpaceProdEquiv q ξ).2 ∈ ℝ ∙ timeVectorField φ q.2 := by
  simp only [suspensionHorizontalSubspace, Submodule.mem_comap, Submodule.mem_prod,
    Submodule.mem_top, true_and, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

/-- A tangent vector of $`X_{\varphi}` is vertical exactly when its circle component vanishes and
its mapping torus component is vertical. -/
@[simp]
theorem mem_suspensionVerticalSubspace_iff :
    ξ ∈ suspensionVerticalSubspace φ q ↔
      (Manifold.tangentSpaceProdEquiv q ξ).1 = 0 ∧
        mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2 (Manifold.tangentSpaceProdEquiv q ξ).2 = 0 := by
  simp only [suspensionVerticalSubspace, Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_bot,
    LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]

variable (φ q) in
/-- The vector $`\partial_s` of the circle factor is horizontal. -/
theorem symm_one_zero_mem_suspensionHorizontalSubspace :
    (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) ∈ suspensionHorizontalSubspace φ q := by
  rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.zero_mem _

variable (φ q) in
/-- The vector field $`T` of the mapping torus factor is horizontal. -/
theorem symm_zero_timeVectorField_mem_suspensionHorizontalSubspace :
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) ∈
      suspensionHorizontalSubspace φ q := by
  rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.mem_span_singleton_self _

variable (φ q) in
/-- The horizontal plane is the span of $`\partial_s` and $`T`. -/
theorem suspensionHorizontalSubspace_eq_span :
    suspensionHorizontalSubspace φ q = Submodule.span ℝ
      {(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0),
        (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)} := by
  refine le_antisymm (fun ξ hξ ↦ Submodule.mem_span_pair.2 ?_) (Submodule.span_le.2 ?_)
  · set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (mem_suspensionHorizontalSubspace_iff.1 hξ)
    -- The circle tangent space `TangentSpace 𝓘(ℝ) q.1` is `ℝ` by definition, so the circle
    -- component of `ξ` is a real number `a`, the coefficient of `∂_s`.
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (e ξ).1 = a := ⟨_, rfl⟩
    refine ⟨a, b, e.injective ?_⟩
    rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, ha]
      -- In `ℝ`, the scalar action is multiplication.
      exact (show a * 1 + b * 0 = a by ring)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      exact hb
  · exact Set.insert_subset (symm_one_zero_mem_suspensionHorizontalSubspace φ q)
      (Set.singleton_subset_iff.2 (symm_zero_timeVectorField_mem_suspensionHorizontalSubspace φ q))

open Module in
/-- The horizontal space has dimension two at every point, independently of the dimension
of the fibre manifold. -/
@[simp]
theorem finrank_suspensionHorizontalSubspace [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    finrank ℝ (suspensionHorizontalSubspace φ q) = 2 := by
  let e := (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv
  rw [suspensionHorizontalSubspace, (e.ofSubmodule' _).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq]
  simp [finrank_span_singleton (timeVectorField_ne_zero φ q.2)]

section Differential

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] {u : C → UnitAddCircle × SmoothMappingTorus φ}

/-- If the tangent image $`\operatorname{du}(e)` of a map {lean}`u` into
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` lies in the horizontal plane
$`\operatorname{span}(\partial_s, T)`, then the tangent image of {lean}`e` under the mapping torus
component of {lean}`u` lies in the line spanned by $`T`. -/
theorem mfderiv_snd_comp_mem_span_of_mem_suspensionHorizontalSubspace {c : C}
    (hu : MDifferentiableAt I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c) {e : TangentSpace I' c}
    (hH : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c)) :
    mfderiv I' (𝓘(ℝ).prod I) (Prod.snd ∘ u) c e ∈ ℝ ∙ timeVectorField φ (u c).2 := by
  have h := mem_suspensionHorizontalSubspace_iff.1 hH
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  rwa [mfderiv_comp c mdifferentiableAt_snd hu, mfderiv_snd]

end Differential

variable [IsManifold I ∞ M]

/-- In the coordinates $`(s, t, x)`, the tangent vector $`a \partial_s + b \partial_t + v` of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` at $`(\theta, [t, x])` is vertical
exactly when {lean}`a` and {lean}`b` vanish. -/
theorem symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)).symm
        (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) ∈
        suspensionVerticalSubspace φ (θ, mk φ t x) ↔
      a = 0 ∧ b = 0 := by
  rw [mem_suspensionVerticalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  -- The circle component is `a`, and `dp` sends the mapping torus component to `b`.
  dsimp only
  rw [mfderiv_proj_mfderiv_uncurry_mk]
  -- The circle tangent space `TangentSpace 𝓘(ℝ) θ` is `ℝ` by definition, so its zero is `0 : ℝ`.
  exact Iff.rfl

/-- At $`(\theta, [t, x])`, a tangent vector of
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` is vertical exactly when, in the
coordinates $`(s, t, x)`, it is $`0 \partial_s + 0 \partial_t + v` for a tangent vector $`v` of
{lean}`M` at {lean}`x`. -/
theorem mem_suspensionVerticalSubspace_mk_iff {θ : UnitAddCircle} {t : ℝ} {x : M}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x)} :
    ξ ∈ suspensionVerticalSubspace φ (θ, mk φ t x) ↔
      ∃ v : TangentSpace I x, ξ = (Manifold.tangentSpaceProdEquiv _).symm
        ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v))) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸
    (symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff θ t x 0 0 v).2 ⟨rfl, rfl⟩⟩
  obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv θ t x ξ
  obtain ⟨rfl, rfl⟩ :=
    (symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff θ t x a b v).1 hξ
  exact ⟨v, rfl⟩

variable (φ q) in
/-- The tangent space of $`X_{\varphi}` is the direct sum $`V \oplus H` of the vertical space and
the horizontal plane $`\operatorname{span}(\partial_s, T)`. -/
theorem isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace :
    IsCompl (suspensionVerticalSubspace φ q) (suspensionHorizontalSubspace φ q) := by
  have hY := isCompl_span_timeVectorField_ker_mfderiv_proj φ q.2
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q
  refine ⟨Submodule.disjoint_def.2 fun ξ hV hH ↦ ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_suspensionVerticalSubspace_iff] at hV
    rw [mem_suspensionHorizontalSubspace_iff] at hH
    -- The mapping torus component lies in `ℝ T ⊓ ker dp = 0`.
    have h₂ : (e ξ).2 = 0 := Submodule.disjoint_def.1 hY.disjoint _ hH (LinearMap.mem_ker.2 hV.2)
    exact e.map_eq_zero_iff.1 (Prod.ext hV.1 h₂)
  · refine Submodule.eq_top_iff'.2 fun ξ ↦ ?_
    -- Split the mapping torus component as `w = c T + w_V`, and put `∂_s` in the horizontal part.
    obtain ⟨c, hc, w, hw, hcw⟩ :=
      Submodule.mem_sup.1 (hY.sup_eq_top.symm ▸ Submodule.mem_top : (e ξ).2 ∈ _)
    refine Submodule.mem_sup.2 ⟨e.symm (0, w), ?_, e.symm ((e ξ).1, c), ?_, ?_⟩
    · rw [mem_suspensionVerticalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨rfl, hw⟩
    · rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
      exact hc
    · rw [← map_add, e.symm_apply_eq]
      exact Prod.ext (zero_add _) ((add_comm _ _).trans hcw)

variable (q) in
/-- Every tangent vector of $`X_{\varphi}` is a vertical vector plus a combination
$`a \partial_s + b T`. -/
theorem exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    ∃ v ∈ suspensionVerticalSubspace φ q, ∃ a b : ℝ,
      ξ = v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
  obtain ⟨v, hv, h, hh, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q).sup_eq_top ▸
      Submodule.mem_top : ξ ∈ _)
  rw [suspensionHorizontalSubspace_eq_span] at hh
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hh
  exact ⟨v, hv, a, b, by rw [add_assoc]⟩

/-! ### The pulled back fiber form and vertical components -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : SmoothForm I M F 2}
  {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- The fiber form $`\sigma_v`, pulled back to $`X_{\varphi}`, vanishes when a horizontal vector
fills its first slot. -/
theorem eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left
    (hξ : ξ ∈ suspensionHorizontalSubspace φ q) (η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
      η = 0 := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (mem_suspensionHorizontalSubspace_iff.1 hξ)
  rw [SmoothForm.eval₂_mpullback_snd, ← hb, SmoothBundleForm.eval₂_smul_left,
    eval₂_fiberForm_timeVectorField_left, smul_zero]

/-- The fiber form $`\sigma_v`, pulled back to $`X_{\varphi}`, vanishes when a horizontal vector
fills its second slot. -/
theorem eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right
    (η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) (hξ : ξ ∈ suspensionHorizontalSubspace φ q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q η
      ξ = 0 := by
  rw [SmoothBundleForm.eval₂_swap,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left hξ, neg_zero]

/-- The fiber form $`\sigma_v`, pulled back to $`X_{\varphi}`, only sees vertical components:
$`\omega_v(\xi, \eta) = \omega_v(\xi_V, \eta_V)`. -/
theorem eval₂_mpullback_snd_fiberForm_projection_projection
    (ξ η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) η) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ξ η := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  -- Split both vectors into their vertical and horizontal components.
  conv_rhs => rw [← Submodule.projection_add_projection_eq_self hc ξ,
    ← Submodule.projection_add_projection_eq_self hc η]
  have hH (ζ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
      (suspensionHorizontalSubspace φ q).projection (suspensionVerticalSubspace φ q) hc.symm ζ ∈
        suspensionHorizontalSubspace φ q :=
    Submodule.projection_apply_mem _ _
  rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right _ (hH η),
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH ξ),
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH ξ)]
  simp

/-- In the coordinates $`(s, t, x)` of $`\mathbb{R} \times \mathbb{R} \times M`, the fiber form
$`\sigma_v` pulled back to $`X_{\varphi}` is {lean}`σ`: at $`(\theta, [t, x])` it pairs
$`a \partial_s + b \partial_t + v` with $`a' \partial_s + b' \partial_t + v'` to $`\sigma(v, v')`.
-/
theorem eval₂_mpullback_snd_fiberForm_mk (θ : UnitAddCircle) (t : ℝ) (x : M) (a a' b b' : ℝ)
    (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
        (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      SmoothBundleForm.eval₂ σ x v v' := by
  rw [SmoothForm.eval₂_mpullback_snd]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [eval₂_fiberForm_mfderiv_uncurry_mk]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-! ### Block almost complex structures -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
  (UnitAddCircle × SmoothMappingTorus φ)}

/-- An almost complex structure with $`J \partial_s = T` sends $`T` to $`-\partial_s`. -/
theorem apply_symm_zero_timeVectorField
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) :
    J q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) := by
  rw [← hS, SmoothAlmostComplexStructure.apply_apply]

/-- An almost complex structure with $`J \partial_s = T` preserves the horizontal plane
$`\operatorname{span}(\partial_s, T)`. -/
theorem apply_mem_suspensionHorizontalSubspace
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hξ : ξ ∈ suspensionHorizontalSubspace φ q) : J q ξ ∈ suspensionHorizontalSubspace φ q := by
  rw [suspensionHorizontalSubspace_eq_span, Submodule.mem_span_pair] at hξ ⊢
  obtain ⟨a, b, rfl⟩ := hξ
  -- `J (a ∂_s + b T) = a T - b ∂_s`.
  have hJ : J q (a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
      b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      a • J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) +
        b • J q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) := by
    -- `J q` is the underlying continuous linear endomorphism of the tangent space.
    rw [← map_smul (J.toEndomorphism q), ← map_smul (J.toEndomorphism q),
      ← map_add (J.toEndomorphism q)]
  rw [hJ, hS, apply_symm_zero_timeVectorField hS]
  exact ⟨-b, a, by rw [smul_neg, neg_smul, add_comm]⟩

/-- For an almost complex structure of block form at {lean}`q`, with $`J \partial_s = T` and
$`J V \subseteq V`, the fiber form $`\sigma_v` pulled back to $`X_{\varphi}` evaluates on {lean}`ξ`
and $`J \xi` through the vertical component: $`\omega_v(\xi, J \xi) = \omega_v(\xi_V, J \xi_V)`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_eq_projection
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
        (J q ξ) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)
        (J q ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)) := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc ξ
  set h := (suspensionHorizontalSubspace φ q).projection (suspensionVerticalSubspace φ q) hc.symm ξ
  have hv : v ∈ suspensionVerticalSubspace φ q := Submodule.projection_apply_mem _ _
  have hh : h ∈ suspensionHorizontalSubspace φ q := Submodule.projection_apply_mem _ _
  -- Write `ξ = v + h`; then `J ξ = J v + J h` with `J v` vertical and `J h` horizontal.
  have hξ : ξ = v + h := (Submodule.projection_add_projection_eq_self hc ξ).symm
  have hJ : J q ξ = J q v + J q h := by
    rw [hξ]
    -- `J q` is the underlying continuous linear endomorphism of the tangent space.
    exact map_add (J.toEndomorphism q) v h
  have hJv : (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc
      (J q v) = J q v :=
    Submodule.projection_apply_of_mem_left hc (hV v hv)
  have hJh : (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc
      (J q h) = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).2 (apply_mem_suspensionHorizontalSubspace hS hh)
  rw [← eval₂_mpullback_snd_fiberForm_projection_projection ξ (J q ξ), hJ, map_add, hJv, hJh,
    add_zero]

/-- For an almost complex structure of block form at {lean}`q` whose restriction to the vertical
space is tamed by $`\omega_v`, the fiber form $`\sigma_v` pulled back to $`X_{\varphi}` is
nonnegative on {lean}`ξ` and $`J \xi`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_nonneg {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    0 ≤ SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
      (J q ξ) := by
  rw [eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV]
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
    (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (Submodule.zero_mem _)]
  · exact (htame v (Submodule.projection_apply_mem _ _) hv).le

/-- For an almost complex structure of block form at {lean}`q` whose restriction to the vertical
space is tamed by $`\omega_v`, the value $`\omega_v(\xi, J \xi)` vanishes exactly when {lean}`ξ`
lies in the horizontal plane $`\operatorname{span}(\partial_s, T)`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
        (J q ξ) = 0 ↔ ξ ∈ suspensionHorizontalSubspace φ q := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  rw [eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV,
    ← Submodule.projection_apply_eq_zero_iff hc]
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc ξ
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hv
    exact (htame v (Submodule.projection_apply_mem _ _) hv).ne' h
  · rw [hv,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (Submodule.zero_mem _)]

/-! ### The suspension form in the splitting $`V \oplus H` -/

variable (q) in
/-- In the splitting $`\xi = v + a \partial_s + b T`, $`\eta = w + c \partial_s + d T` with
{lean}`v` and {lean}`w` vertical, the suspension form is
$`\Omega(\xi, \eta) = a d - c b + \omega_v(v, w)`. -/
theorem eval₂_suspensionForm_add_smul_add_smul {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (hw : w ∈ suspensionVerticalSubspace φ q)
    (a b c d : ℝ) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q
        (v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
          b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
        (w + c • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
          d • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      a * d - c * b + SmoothBundleForm.eval₂
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q v w := by
  -- The horizontal parts lie in the horizontal plane `H`, which `ω_v` kills.
  have hH (a b : ℝ) : a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
      b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) ∈
        suspensionHorizontalSubspace φ q :=
    add_mem (Submodule.smul_mem _ _ (symm_one_zero_mem_suspensionHorizontalSubspace φ q))
      (Submodule.smul_mem _ _ (symm_zero_timeVectorField_mem_suspensionHorizontalSubspace φ q))
  have hω : SmoothBundleForm.eval₂
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
      (v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
      (w + c • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        d • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      SmoothBundleForm.eval₂
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q v w := by
    rw [add_assoc v, add_assoc w, SmoothBundleForm.eval₂_add_left,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH a b), add_zero,
      SmoothBundleForm.eval₂_add_right,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right _ (hH c d), add_zero]
  -- `Ω = ds ∧ dt + ω_v`, where `ds` and `dt` read off the coefficients of `∂_s` and `T`.
  rw [← hω, eval₂_suspensionForm, SmoothForm.eval₂_mpullback_snd, add_left_inj]
  obtain ⟨hv₁, hv₂⟩ := mem_suspensionVerticalSubspace_iff.1 hv
  obtain ⟨hw₁, hw₂⟩ := mem_suspensionVerticalSubspace_iff.1 hw
  have hT := mfderiv_proj_timeVectorField φ q.2
  -- The tangent lines `TangentSpace 𝓘(ℝ) y` of the circle are `ℝ`, where scalar multiplication
  -- is multiplication.
  have hmul : ∀ (y : UnitAddCircle) (c x : ℝ), c • (show TangentSpace 𝓘(ℝ) y from x) = c * x :=
    fun _ _ _ ↦ rfl
  simp only [AddCircle.timeForm_apply, timeForm_apply, Matrix.cons_val_zero, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, hv₁, hv₂, hw₁, hw₂, hT, hmul, map_zero]
  -- The remaining arithmetic takes place in the tangent lines of the circle, which are `ℝ`.
  exact (by ring : ((0 : ℝ) + a * 1 + b * 0) * (0 + 0 + d * 1) -
    (0 + c * 1 + d * 0) * (0 + 0 + b * 1) = a * d - c * b)

/-- *$`\Omega` tames an almost complex structure of block form.* If at {lean}`q` the almost complex
structure {lean}`J` has block form ($`J \partial_s = T` and {lean}`J` preserves the vertical space
$`V`) and its restriction to $`V` is tamed by $`\omega_v`, then $`\Omega(\xi, J \xi) > 0` for every
nonzero tangent vector {lean}`ξ` at {lean}`q`: writing $`\xi = v + a \partial_s + b T`,
$`\Omega(\xi, J \xi) = a^2 + b^2 + \omega_v(v, J v)`. -/
theorem eval₂_suspensionForm_apply_pos {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ≠ 0) :
    0 < SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q ξ (J q ξ) := by
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  -- `J q` is the underlying continuous linear endomorphism of the tangent space.
  have hadd : ∀ x y : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q, J q (x + y) = J q x + J q y :=
    fun x y ↦ map_add (J.toEndomorphism q) x y
  have hsmul : ∀ (c : ℝ) (x : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
      J q (c • x) = c • J q x :=
    fun c x ↦ map_smul (J.toEndomorphism q) c x
  rw [hadd, hadd, hsmul, hsmul, hS, apply_symm_zero_timeVectorField hS, smul_neg, ← neg_smul,
    add_assoc (J q v), add_comm (a • _), ← add_assoc,
    eval₂_suspensionForm_add_smul_add_smul q hv (hV v hv)]
  rcases eq_or_ne v 0 with rfl | hv0
  · -- A nonzero horizontal vector `a ∂_s + b T` has `a² + b² > 0`.
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hab
      rw [hab.1, hab.2, zero_smul, zero_smul, add_zero, add_zero] at hξ
      exact hξ rfl
    rw [SmoothBundleForm.eval₂_zero_left]
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  · -- A nonzero vertical component: `ω_v` tames `J` on `V`.
    nlinarith [htame v hv hv0, sq_nonneg a, sq_nonneg b]

/-- *An $`\Omega`-invariant structure with $`J \partial_s = T` preserves $`V`.* If at {lean}`q` the
almost complex structure {lean}`J` sends $`\partial_s` to $`T` and preserves
$`\Omega = ds \land dt + \sigma_v`, then it preserves the vertical space $`V`: writing
$`J v = w + c \partial_s + d T`, invariance gives
$`c = \Omega(J v, J \partial_s) = \Omega(v, \partial_s) = 0` and
$`d = \Omega(J v, J T) = \Omega(v, T) = 0`. -/
theorem apply_mem_suspensionVerticalSubspace {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hinv : ∀ ξ η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q,
      SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q (J q ξ) (J q η) =
        SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q ξ η)
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q) :
    J q v ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨w, hw, c, d, hJv⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q (J q v)
  have h0 := (suspensionVerticalSubspace φ q).zero_mem
  -- Pair `J v` with `J ∂_s = T` and with `J T = -∂_s`, and `v` with `∂_s` and with `T`.
  have hc := hinv v ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0))
  have hd := hinv v ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  rw [hS, hJv] at hc
  rw [apply_symm_zero_timeVectorField hS, hJv] at hd
  have hcT := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hw h0 c d 0 1
  have hdS := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hw h0 c d (-1) 0
  have hvS := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hv h0 0 0 1 0
  have hvT := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hv h0 0 0 0 1
  simp only [zero_smul, one_smul, neg_smul, add_zero, zero_add, SmoothBundleForm.eval₂_zero_right,
    mul_zero, zero_mul, mul_one, sub_zero, zero_sub, neg_mul, one_mul, neg_neg] at hcT hdS hvS hvT
  rw [hcT, hvS] at hc
  rw [hdS, hvT] at hd
  rw [hJv, hc, hd, zero_smul, zero_smul, add_zero, add_zero]
  exact hw

/-! ### The vertical energy density of a pseudoholomorphic map -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] {j : SmoothAlmostComplexStructure I' C}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {c : C}

/-- For a smooth map {lean}`u` that is pseudoholomorphic at {lean}`c`, into $`X_{\varphi}` with an
almost complex structure of block form at {lean}`u c`, the pullback of $`\omega_v` evaluates on
{lean}`e` and $`j e` through the vertical component of $`\operatorname{du}(e)`:
$`(u^* \omega_v)(e, j e) = \omega_v((\operatorname{du}(e))_V, J (\operatorname{du}(e))_V)`. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_projection
    (hhol : IsPseudoholomorphicAt j J u c)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (e : TangentSpace I' c) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
        (u c)
        ((suspensionVerticalSubspace φ (u c)).projection (suspensionHorizontalSubspace φ (u c))
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ (u c))
          (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e))
        (J (u c) ((suspensionVerticalSubspace φ (u c)).projection
          (suspensionHorizontalSubspace φ (u c))
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ (u c))
          (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e))) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute,
    eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV]

/-- For a smooth map {lean}`u` that is pseudoholomorphic at {lean}`c`, into $`X_{\varphi}` with an
almost complex structure of block form at {lean}`u c` whose vertical restriction is tamed by
$`\omega_v`, the vertical energy density $`(u^* \omega_v)(e, j e)` is nonnegative. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hhol : IsPseudoholomorphicAt j J u c) (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (e : TangentSpace I' c) :
    0 ≤ SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute]
  exact eval₂_mpullback_snd_fiberForm_apply_nonneg hS hV htame _

/-- For a smooth map {lean}`u` that is pseudoholomorphic at {lean}`c`, into $`X_{\varphi}` with an
almost complex structure of block form at {lean}`u c` whose vertical restriction is tamed by
$`\omega_v`, the vertical energy density $`(u^* \omega_v)(e, j e)` vanishes exactly when
$`\operatorname{du}(e)` lies in the horizontal plane $`\operatorname{span}(\partial_s, T)`. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hhol : IsPseudoholomorphicAt j J u c) (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (e : TangentSpace I' c) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) = 0 ↔
      mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute]
  exact eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff hS hV htame _

/-- The fiber form $`\sigma_v`, pulled back to $`X_{\varphi}`, pulls back to zero along a smooth map
whose tangent images all lie in the horizontal plane $`\operatorname{span}(\partial_s, T)`. -/
theorem mpullback_mpullback_snd_fiberForm_eq_zero
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hH : ∀ c (e : TangentSpace I' c),
      mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c)) :
    SmoothForm.mpullback u hu (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) =
      0 := by
  refine SmoothBundleForm.ext_eval₂ fun c e e' ↦ ?_
  rw [SmoothForm.eval₂_mpullback,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH c e)]
  simp

open Module in
/-- Let {lean}`u` be a smooth map from a surface {lean}`C`, oriented so that the frames $`(e, j e)`
are positive, that is pseudoholomorphic at {lean}`c`, into $`X_{\varphi}` with an almost complex
structure of block form at {lean}`u c` whose vertical restriction is tamed by $`\omega_v`. Then the
top form $`u^* \omega_v` is nonnegative on every positively oriented frame of the tangent plane at
{lean}`c`. -/
theorem mpullback_mpullback_snd_fiberForm_apply_basis_nonneg [FiniteDimensional ℝ E']
    {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    {o : Manifold.Orientation I' C (Fin 2)}
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : IsPseudoholomorphicAt j J u c)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (b : Basis (Fin 2) ℝ (TangentSpace I' c)) (hb : b.orientation = o.orientationAt c) :
    0 ≤ (SmoothForm.mpullback u hu
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val c b :=
  j.apply_basis_nonneg_of_forall_nonneg (ho c) (fun e ↦ by
    rw [← SmoothBundleForm.eval₂_apply]
    exact eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg hhol hu hS hV htame e) b hb

end SmoothMappingTorus

end TauCeti
