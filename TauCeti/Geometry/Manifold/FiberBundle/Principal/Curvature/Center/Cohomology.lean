/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The twisted cohomology $`H^k(B; \mathfrak{z}_P)` and the central curvature class

Let $`P \to B` be a smooth principal $`K`-bundle whose structure group $`K` is a compact Lie group,
possibly disconnected, with Lie algebra
$`\mathfrak{k} = \mathfrak{z} \oplus [\mathfrak{k}, \mathfrak{k}]`, and let $`p_{\mathfrak{z}}` be
the projection onto the centre along the derived algebra. The tensorial forms with central values,
the fixed points of $`p_{\mathfrak{z}}` ({name}`TauCeti.PrincipalBundle.adCenterProjection`), are
the forms on the base with values in the flat bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`, which need not be trivial when $`K`
is disconnected. On them the covariant derivative $`d^{\mathfrak{z}}` of the canonical flat
connection of $`\mathfrak{z}_P` is the exterior derivative of the total space, whatever connection
is used to write it ({name}`TauCeti.PrincipalBundle.coe_adCovariantExtDeriv_adCenterProjection`).
This file builds the cohomology of this twisted de Rham complex in every degree, and the class of
the central curvature in degree two.

* *The twisted cohomology.* The _closed central $`k`-forms_
  ({forward}`TauCeti.PrincipalBundle.adCenterClosedForms`) are the tensorial $`k`-forms $`\eta` with
  central values and $`d\eta = 0`; the _exact central $`k`-forms_
  ({forward}`TauCeti.PrincipalBundle.adCenterExactForms`) are $`0` in degree $`0`, and in degree
  $`k + 1` the forms $`d^{\mathfrak{z}} a = d a` for $`a` a tensorial $`k`-form with central values,
  written $`a = p_{\mathfrak{z}} b`. The second are among the first
  ({forward}`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`), and the quotient
  is $`H^k(B; \mathfrak{z}_P)` ({forward}`TauCeti.PrincipalBundle.adCenterCohomology`). Neither
  space refers to a connection; for any connection form $`A`, the exact central two-forms are the
  covariant derivatives $`d_A a` of central tensorial one-forms
  ({forward}`TauCeti.PrincipalBundle.mem_adCenterExactForms_iff_adCovariantExtDeriv`).
* *The gauge action.* Pulling back along the automorphism $`\Phi_u : x \mapsto x \cdot u(x)` of a
  gauge transformation $`u` preserves both spaces, so it induces a linear automorphism of
  $`H^k(B; \mathfrak{z}_P)` ({forward}`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv`), and
  these form a right action of the gauge group
  ({forward}`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_mul`). Pointwise $`\Phi_u^*` acts
  on central values by $`\operatorname{Ad}(u^{-1})`, which only depends on the connected component
  of $`u`, and need not be the identity: on the trivial $`O(2)`-bundle, the constant gauge
  transformation at a reflection acts on central forms by $`-1`.
* *The central curvature class.* For a connection form $`A`, the central part
  $`F^{\mathfrak{z}}_A = p_{\mathfrak{z}} \circ F_A` of its curvature is a closed central two-form,
  with class $`[F^{\mathfrak{z}}_A] \in H^2(B; \mathfrak{z}_P)`
  ({forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass`). Since
  $`F^{\mathfrak{z}}_A = F^{\mathfrak{z}}_{A'} + d^{\mathfrak{z}} (A - A')_{\mathfrak{z}}`, this
  class does not depend on $`A` ({forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`): it
  is an invariant of the bundle. It is fixed by every gauge transformation
  ({forward}`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_adCenterCurvatureClass`), because
  $`F^{\mathfrak{z}}_{\Phi_u^* A} = \Phi_u^* F^{\mathfrak{z}}_A`, even where the gauge group acts
  nontrivially on $`H^2(B; \mathfrak{z}_P)`.
* *The central curvatures form an affine space.* The central curvatures of the connection forms on
  $`P` are exactly the forms $`F^{\mathfrak{z}}_A + \eta` with $`\eta` an exact central two-form
  ({forward}`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`): the
  connection form $`A + p_{\mathfrak{z}} b` has central curvature
  $`F^{\mathfrak{z}}_A + d^{\mathfrak{z}} (p_{\mathfrak{z}} b)`. This is the twisted form of
  {name}`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`, and needs no
  element of $`\mathfrak{k}` fixed by the adjoint action.
* *The obstruction to central flatness.* The class vanishes exactly when the bundle carries a
  connection form whose curvature has zero central part
  ({forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`): if
  $`F^{\mathfrak{z}}_A = d^{\mathfrak{z}} (p_{\mathfrak{z}} b)`, the connection
  $`A - p_{\mathfrak{z}} b` has $`F^{\mathfrak{z}} = 0`. In particular a flat connection forces the
  class to vanish
  ({forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`).

* *Comparison with the real classes.* An {name}`TauCeti.Lie.Ad`-invariant linear map
  $`L : \mathfrak{k} \to \mathbb{R}` pairs a closed central $`k`-form $`\eta` to a closed real
  $`k`-form $`\langle L, \eta\rangle_B` on the base, and exact forms to exact forms, so it induces a
  linear map $`H^k(B; \mathfrak{z}_P) \to H^k(B)`
  ({forward}`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing`). Since $`L` kills
  $`[\mathfrak{k}, \mathfrak{k}]`, $`L \circ p_{\mathfrak{z}} = L`, and this map sends the central
  curvature class to the de Rham class of the form $`L \circ F_A` of
  {module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central`
  ({forward}`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing_adCenterCurvatureClass`).
  Such an $`L` also vanishes on $`\operatorname{Ad}(g) X - X`, so these real classes only see the
  coinvariants of $`\mathfrak{z}` under the component group, whereas $`[F^{\mathfrak{z}}_A]` keeps
  the whole centre with its twisting.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.adCenterClosedForms`,
  {forward}`TauCeti.PrincipalBundle.adCenterExactForms`: the closed and the exact tensorial
  $`k`-forms with central values.
* {forward}`TauCeti.PrincipalBundle.adCenterCohomology`: the twisted de Rham cohomology
  $`H^k(B; \mathfrak{z}_P)`.
* {forward}`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv`: the action of a gauge
  transformation on $`H^k(B; \mathfrak{z}_P)`.
* {forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass`: the central curvature class
  $`[F^{\mathfrak{z}}_A]`.
* {forward}`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing`: the map
  $`H^k(B; \mathfrak{z}_P) \to H^k(B)` induced by an {name}`TauCeti.Lie.Ad`-invariant linear form on
  $`\mathfrak{k}`.

## Main results

* {forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`:
  $`[F^{\mathfrak{z}}_A] = [F^{\mathfrak{z}}_{A'}]` for any two connection forms.
* {forward}`TauCeti.PrincipalBundle.adCenterCohomology.gaugeEquiv_adCenterCurvatureClass`: the
  central curvature class is gauge invariant.
* {forward}`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_add_iff`: the central
  curvatures form the affine space
  $`F^{\mathfrak{z}}_A + d^{\mathfrak{z}} \Omega^1(B; \mathfrak{z}_P)`.
* {forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_iff`: the class vanishes exactly
  when some connection has curvature with zero central part.
* {forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`: a
  flat connection forces the class to vanish.
* {forward}`TauCeti.PrincipalBundle.adCenterCohomology.descendedPairing_adCenterCurvatureClass`: an
  {name}`TauCeti.Lie.Ad`-invariant linear form sends $`[F^{\mathfrak{z}}_A]` to the de Rham class of
  $`L \circ F_A`.

## References

* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke Math. J. 80
  (1995), 737–756, §1.2 (the central part of the curvature and its class).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the central curvature determined by the
  topology of the bundle).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Closed and exact central forms -/

variable (G P IB IG) in
/-- The *closed central {lean}`k`-forms*: the tensorial {lean}`k`-forms $`\eta` of type
{name}`TauCeti.Lie.Ad` with central values, $`p_{\mathfrak{z}} \circ \eta = \eta`, and with
$`d\eta = 0` on the total space. These are the {lean}`k`-forms on the base with values in the flat
bundle $`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}` that are closed for its flat
connection. -/
def adCenterClosedForms (k : ℕ) : Submodule ℝ (adTensorialForms G P IB IG k) :=
  LinearMap.ker (adCenterProjection G P IB IG k - LinearMap.id) ⊓
    LinearMap.ker ((mextDerivₗ (IB.prod IG) k).comp (adTensorialForms G P IB IG k).subtype)

@[simp]
theorem mem_adCenterClosedForms {k : ℕ} {η : adTensorialForms G P IB IG k} :
    η ∈ adCenterClosedForms G P IB IG k ↔
      adCenterProjection G P IB IG k η = η ∧
        mextDerivₗ (IB.prod IG) k (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
          0 := by
  simp [adCenterClosedForms, sub_eq_zero]

variable (G P IB IG) in
/-- The *exact central {lean}`k`-forms*: none but $`0` in degree $`0`, and in degree $`k + 1` the
exterior derivatives $`d (p_{\mathfrak{z}} \circ b)` of the central parts of tensorial
{lean}`k`-forms $`b`. These are the derivatives $`d^{\mathfrak{z}} a` of the {lean}`k`-forms $`a` on
the base with values in $`\mathfrak{z}_P`, for the flat connection of $`\mathfrak{z}_P`; every such
$`a` is $`p_{\mathfrak{z}} \circ a`. -/
def adCenterExactForms : (k : ℕ) → Submodule ℝ (adTensorialForms G P IB IG k)
  | 0 => ⊥
  | k + 1 => (LinearMap.range ((mextDerivₗ (IB.prod IG) k).comp
      ((adTensorialForms G P IB IG k).subtype.comp (adCenterProjection G P IB IG k)))).comap
      (adTensorialForms G P IB IG (k + 1)).subtype

@[simp]
theorem adCenterExactForms_zero : adCenterExactForms G P IB IG 0 = ⊥ :=
  (rfl)

@[simp]
theorem mem_adCenterExactForms {k : ℕ} {η : adTensorialForms G P IB IG (k + 1)} :
    η ∈ adCenterExactForms G P IB IG (k + 1) ↔
      ∃ b : adTensorialForms G P IB IG k,
        mextDerivₗ (IB.prod IG) k
            (adCenterProjection G P IB IG k b :
              SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
          (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG (k + 1)) := by
  simp [adCenterExactForms]

/-- *Exact central forms are closed central forms*: $`d (p_{\mathfrak{z}} \circ b)` has central
values, since $`p_{\mathfrak{z}}` commutes with $`d` and is idempotent, and it is closed, since
$`d \circ d = 0`. -/
theorem adCenterExactForms_le_adCenterClosedForms (k : ℕ) :
    adCenterExactForms G P IB IG k ≤ adCenterClosedForms G P IB IG k := by
  rcases k with _ | k
  · exact bot_le
  intro η hη
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨Subtype.ext ?_, ?_⟩
  · rw [coe_adCenterProjection, ← hb,
      ← SmoothForm.mextDerivₗ_mapCoeff (F := EG) (G := EG) (Lie.centerProjection IG G),
      ← coe_adCenterProjection, adCenterProjection_adCenterProjection]
  · rw [← hb]
    exact LinearMap.congr_fun
      (mextDerivₗ_comp_mextDerivₗ (I := IB.prod IG) (M := ManifoldTotalSpace G P) (F := EG) k) _

/-! ### The twisted cohomology $`H^k(B; \mathfrak{z}_P)` -/

variable (G P IB IG) in
/-- The *cohomology $`H^k(B; \mathfrak{z}_P)`* of the base with coefficients in the flat bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{z}`, for a compact structure group: the
closed central tensorial {lean}`k`-forms modulo the exact ones
({name}`TauCeti.PrincipalBundle.adCenterExactForms_le_adCenterClosedForms`). -/
abbrev adCenterCohomology (k : ℕ) : Type _ :=
  adCenterClosedForms G P IB IG k ⧸
    (adCenterExactForms G P IB IG k).comap (adCenterClosedForms G P IB IG k).subtype

/-- The additive group structure of $`H^k(B; \mathfrak{z}_P)`, the one of a quotient module.
Recorded as an instance because finding it through the quotient of a submodule of tensorial forms
exhausts the typeclass budget. -/
instance (k : ℕ) : AddCommGroup (adCenterCohomology G P IB IG k) :=
  Submodule.Quotient.addCommGroup _

/-- The real vector space structure of $`H^k(B; \mathfrak{z}_P)`, the one of a quotient module. -/
instance (k : ℕ) : Module ℝ (adCenterCohomology G P IB IG k) :=
  Submodule.Quotient.module _

namespace adCenterCohomology

variable (G P IB IG) in
/-- The *class* in $`H^k(B; \mathfrak{z}_P)` of a closed central tensorial {lean}`k`-form. -/
def mk (k : ℕ) : adCenterClosedForms G P IB IG k →ₗ[ℝ] adCenterCohomology G P IB IG k :=
  Submodule.mkQ _

theorem mk_apply {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = Submodule.Quotient.mk η :=
  (rfl)

/-- Every class in $`H^k(B; \mathfrak{z}_P)` is represented by a closed central tensorial
{lean}`k`-form. -/
theorem mk_surjective (k : ℕ) : Surjective (mk G P IB IG k) :=
  Submodule.mkQ_surjective _

/-- A closed central form has zero class exactly when it is an exact central form; in positive
degree, when it is $`d (p_{\mathfrak{z}} \circ b)` for a tensorial form $`b`
({name}`TauCeti.PrincipalBundle.mem_adCenterExactForms`). -/
@[simp]
theorem mk_eq_zero_iff {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = 0 ↔ (η : adTensorialForms G P IB IG k) ∈ adCenterExactForms G P IB IG k := by
  rw [mk_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

/-- Two closed central forms have the same class exactly when they differ by an exact central
form. -/
theorem mk_eq_mk_iff {k : ℕ} (η η' : adCenterClosedForms G P IB IG k) :
    mk G P IB IG k η = mk G P IB IG k η' ↔
      (η : adTensorialForms G P IB IG k) - η' ∈ adCenterExactForms G P IB IG k := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

end adCenterCohomology

/-! ### The gauge action -/

section Gauge

variable [PrincipalBundle G P]

/-- A gauge transformation maps closed central forms to closed central forms: $`\Phi_u^*` commutes
with $`p_{\mathfrak{z}}` and with $`d`. -/
theorem gaugePullback_mem_adCenterClosedForms (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} (hη : η ∈ adCenterClosedForms G P IB IG k) :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG k := by
  obtain ⟨hp, hd⟩ := mem_adCenterClosedForms.1 hη
  refine mem_adCenterClosedForms.2 ⟨by rw [adCenterProjection_gaugePullback, hp], ?_⟩
  rw [coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hd, map_zero]

/-- A gauge transformation maps exact central forms to exact central forms:
$`\Phi_u^* d (p_{\mathfrak{z}} \circ b) = d (p_{\mathfrak{z}} \circ \Phi_u^* b)`. -/
theorem gaugePullback_mem_adCenterExactForms (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} (hη : η ∈ adCenterExactForms G P IB IG k) :
    gaugePullback u η ∈ adCenterExactForms G P IB IG k := by
  rcases k with _ | k
  · rw [adCenterExactForms_zero, Submodule.mem_bot] at hη ⊢
    rw [hη, map_zero]
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  refine mem_adCenterExactForms.2 ⟨gaugePullback u b, ?_⟩
  rw [adCenterProjection_gaugePullback, coe_gaugePullback, SmoothForm.mextDerivₗ_mpullback, hb,
    coe_gaugePullback]

omit [FiniteDimensional ℝ EG] [CompactSpace G] in
/-- A submodule of tensorial forms mapped into itself by every gauge transformation contains
$`\Phi_u^* \eta` exactly when it contains {lean}`η`, since $`\Phi_u^*` has inverse
$`\Phi_{u^{-1}}^*`. -/
private theorem gaugePullback_mem_iff {k : ℕ} {S : Submodule ℝ (adTensorialForms G P IB IG k)}
    (hS : ∀ (u : gaugeGroup G P IB IG) η, η ∈ S → gaugePullback u η ∈ S)
    (u : gaugeGroup G P IB IG) {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ S ↔ η ∈ S :=
  ⟨fun h ↦ by
    have h' := hS u⁻¹ _ h
    rwa [← gaugePullbackEquiv_symm_apply, ← gaugePullbackEquiv_apply,
      LinearEquiv.symm_apply_apply] at h',
    hS u η⟩

/-- A tensorial form is a closed central form exactly when its pullback by a gauge transformation
is. Not {attr}`@[simp]`: {tactic}`simp` unfolds the membership with
{name}`TauCeti.PrincipalBundle.mem_adCenterClosedForms`. -/
theorem gaugePullback_mem_adCenterClosedForms_iff (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ adCenterClosedForms G P IB IG k ↔ η ∈ adCenterClosedForms G P IB IG k :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterClosedForms u) u

/-- A tensorial form is an exact central form exactly when its pullback by a gauge transformation
is. -/
@[simp]
theorem gaugePullback_mem_adCenterExactForms_iff (u : gaugeGroup G P IB IG) {k : ℕ}
    {η : adTensorialForms G P IB IG k} :
    gaugePullback u η ∈ adCenterExactForms G P IB IG k ↔ η ∈ adCenterExactForms G P IB IG k :=
  gaugePullback_mem_iff (fun u _ ↦ gaugePullback_mem_adCenterExactForms u) u

/-- A gauge transformation maps the closed central forms onto themselves. -/
theorem map_gaugePullbackEquiv_adCenterClosedForms (u : gaugeGroup G P IB IG) (k : ℕ) :
    (adCenterClosedForms G P IB IG k).map
        (gaugePullbackEquiv (k := k) u : adTensorialForms G P IB IG k →ₗ[ℝ] _) =
      adCenterClosedForms G P IB IG k :=
  SetLike.ext fun η ↦ by
    rw [Submodule.mem_map_equiv, gaugePullbackEquiv_symm_apply,
      gaugePullback_mem_adCenterClosedForms_iff]

namespace adCenterCohomology

/-- The *action of a gauge transformation* {lean}`u` on $`H^k(B; \mathfrak{z}_P)`, induced by the
pullback along $`\Phi_u : x \mapsto x \cdot u(x)`. On central values $`\Phi_u^*` acts pointwise by
$`\operatorname{Ad}(u^{-1})`, which depends only on the connected component of {lean}`u`, so this
action can be nontrivial when the structure group is disconnected. -/
def gaugeEquiv (u : gaugeGroup G P IB IG) {k : ℕ} :
    adCenterCohomology G P IB IG k ≃ₗ[ℝ] adCenterCohomology G P IB IG k :=
  Submodule.Quotient.equiv _ _
    ((gaugePullbackEquiv u).ofSubmodules _ _ (map_gaugePullbackEquiv_adCenterClosedForms u k)) <| by
      ext ⟨η, hη⟩
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply,
        gaugePullbackEquiv_symm_apply, gaugePullback_mem_adCenterExactForms_iff]

@[simp]
theorem gaugeEquiv_mk (u : gaugeGroup G P IB IG) {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    gaugeEquiv u (mk G P IB IG k η) =
      mk G P IB IG k ⟨gaugePullback u η, gaugePullback_mem_adCenterClosedForms u η.property⟩ := by
  rw [mk_apply, mk_apply, gaugeEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  ext1
  simp

/-- The gauge transformations act on $`H^k(B; \mathfrak{z}_P)` on the right:
$`\Phi_{u v}^* = \Phi_v^* \circ \Phi_u^*`. -/
theorem gaugeEquiv_mul (u v : gaugeGroup G P IB IG) {k : ℕ} :
    gaugeEquiv (k := k) (u * v) = (gaugeEquiv u).trans (gaugeEquiv v) := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective k c
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, gaugeEquiv_mk, gaugePullback_mul,
    LinearMap.comp_apply]

/-- The identity gauge transformation acts trivially on $`H^k(B; \mathfrak{z}_P)`. -/
@[simp]
theorem gaugeEquiv_one {k : ℕ} :
    gaugeEquiv (k := k) (1 : gaugeGroup G P IB IG) = LinearEquiv.refl ℝ _ := by
  refine LinearEquiv.toLinearMap_injective <| LinearMap.ext fun c ↦ ?_
  obtain ⟨η, rfl⟩ := mk_surjective k c
  simp only [LinearEquiv.coe_toLinearMap, gaugeEquiv_mk, gaugePullback_one, LinearMap.id_apply,
    LinearEquiv.refl_apply]

end adCenterCohomology

end Gauge

/-! ### The central curvature class -/

section Connection

variable [PrincipalBundle G P]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  [IB.Boundaryless] [IG.Boundaryless] {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- For a connection form {lean}`A`, the exact central two-forms are the covariant derivatives
$`d_A a` of the central tensorial one-forms $`a = p_{\mathfrak{z}} \circ b`: on central forms
$`d_A = d`. -/
theorem mem_adCenterExactForms_iff_adCovariantExtDeriv (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    η ∈ adCenterExactForms G P IB IG 2 ↔
      ∃ b : adTensorialForms G P IB IG 1,
        adCovariantExtDeriv hβ hA (adCenterProjection G P IB IG 1 b) = η := by
  simp only [mem_adCenterExactForms, Subtype.ext_iff, coe_adCovariantExtDeriv_adCenterProjection,
    coe_adCenterProjection]

/-- The *central curvature* $`F^{\mathfrak{z}}_A = p_{\mathfrak{z}} \circ F_A` of a connection form
is a closed central two-form. -/
theorem adCenterProjection_adCurvature_mem_adCenterClosedForms (hA : IsConnectionForm A) :
    adCenterProjection G P IB IG 2 (adCurvature hβ hA) ∈ adCenterClosedForms G P IB IG 2 :=
  mem_adCenterClosedForms.2 ⟨adCenterProjection_adCenterProjection _,
    mextDerivₗ_coe_adCenterProjection_adCurvature hβ hA⟩

/-- The *central curvature class* $`[F^{\mathfrak{z}}_A] \in H^2(B; \mathfrak{z}_P)` of a connection
form {lean}`A`: the class of the central part of its curvature. It does not depend on {lean}`A`
({forward}`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq`). -/
def adCenterCurvatureClass (hA : IsConnectionForm A) : adCenterCohomology G P IB IG 2 :=
  adCenterCohomology.mk G P IB IG 2
    ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩

theorem adCenterCurvatureClass_def (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA =
      adCenterCohomology.mk G P IB IG 2
        ⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA⟩ :=
  (rfl)

/-- *The central curvature class does not depend on the connection*:
$`[F^{\mathfrak{z}}_A] = [F^{\mathfrak{z}}_{A'}]` for any two connection forms, since
$`F^{\mathfrak{z}}_A = F^{\mathfrak{z}}_{A'} + d^{\mathfrak{z}} (A - A')_{\mathfrak{z}}`. It is an
invariant of the principal bundle. -/
theorem adCenterCurvatureClass_eq (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    adCenterCurvatureClass hβ hA = adCenterCurvatureClass hβ hA' := by
  rw [adCenterCurvatureClass_def, adCenterCurvatureClass_def, adCenterCohomology.mk_eq_mk_iff,
    mem_adCenterExactForms]
  refine ⟨⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩, ?_⟩
  -- Unfold the coercions of the anonymous constructors, whose membership proofs mention the
  -- central curvatures and so block rewriting them.
  dsimp only
  rw [adCenterProjection_adCurvature_eq_add hβ hA hA', add_sub_cancel_left,
    coe_adCovariantExtDeriv_adCenterProjection, coe_adCenterProjection]

/-- *The central curvatures form an affine space modelled on the exact central two-forms.* A
tensorial two-form {lean}`η` satisfies $`F^{\mathfrak{z}}_{A'} = F^{\mathfrak{z}}_A + \eta` for some
connection form $`A'` exactly when {lean}`η` is an exact central two-form. -/
theorem exists_adCenterProjection_adCurvature_eq_add_iff (hA : IsConnectionForm A)
    {η : adTensorialForms G P IB IG 2} :
    (∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') =
          adCenterProjection G P IB IG 2 (adCurvature hβ hA) + η) ↔
      η ∈ adCenterExactForms G P IB IG 2 := by
  rw [mem_adCenterExactForms_iff_adCovariantExtDeriv hβ hA]
  constructor
  · rintro ⟨A', hA', h⟩
    rw [adCenterProjection_adCurvature_eq_add hβ hA' hA, add_right_inj] at h
    exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    refine ⟨A + (adCenterProjection G P IB IG 1 b : SmoothForm _ _ EG 1),
      hA.add_isAdTensorialForm (mem_adTensorialForms.1 (adCenterProjection G P IB IG 1 b).property),
      ?_⟩
    rw [adCenterProjection_adCurvature_add hβ hA, adCenterProjection_adCenterProjection]

/-- *The central curvature class is the obstruction to central flatness*:
$`[F^{\mathfrak{z}}_A] = 0` exactly when the bundle carries a connection form $`A'` whose curvature
has zero central part, $`F^{\mathfrak{z}}_{A'} = 0`. If
$`F^{\mathfrak{z}}_A = d^{\mathfrak{z}} (p_{\mathfrak{z}} b)`, then $`A' = A - p_{\mathfrak{z}} b`
is such a connection. -/
theorem adCenterCurvatureClass_eq_zero_iff (hA : IsConnectionForm A) :
    adCenterCurvatureClass hβ hA = 0 ↔
      ∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') = 0 := by
  constructor
  · rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff, mem_adCenterExactForms]
    rintro ⟨b, hb⟩
    -- Subtract the central one-form `a = p_𝔷 b` whose derivative is `F^𝔷_A`.
    set a := -adCenterProjection G P IB IG 1 b with ha
    refine ⟨A + a, hA.add_isAdTensorialForm (mem_adTensorialForms.1 a.property), ?_⟩
    rw [adCenterProjection_adCurvature_add hβ hA a, ha, map_neg,
      adCenterProjection_adCenterProjection, map_neg, add_neg_eq_zero]
    refine Subtype.ext ?_
    rw [coe_adCovariantExtDeriv_adCenterProjection, ← coe_adCenterProjection, hb]
  · rintro ⟨A', hA', h⟩
    rw [adCenterCurvatureClass_eq hβ hA hA', adCenterCurvatureClass_def,
      show (⟨_, adCenterProjection_adCurvature_mem_adCenterClosedForms hβ hA'⟩ :
        adCenterClosedForms G P IB IG 2) = 0 from Subtype.ext h, map_zero]

/-- *Flat connections force the central curvature class to vanish.* If the bundle carries a flat
connection form {lean}`A'`, then $`[F^{\mathfrak{z}}_A] = 0` for every connection form {lean}`A`. -/
theorem adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    adCenterCurvatureClass hβ hA = 0 :=
  (adCenterCurvatureClass_eq_zero_iff hβ hA).2
    ⟨A', hA', by rw [show adCurvature hβ hA' = 0 from
      Subtype.ext (by rw [coe_adCurvature, hflat, Submodule.coe_zero]), map_zero]⟩

namespace adCenterCohomology

/-- *The central curvature class is gauge invariant*: every gauge transformation fixes
$`[F^{\mathfrak{z}}_A]`, since $`F^{\mathfrak{z}}_{\Phi_u^* A} = \Phi_u^* F^{\mathfrak{z}}_A` and
the class does not depend on the connection. -/
theorem gaugeEquiv_adCenterCurvatureClass (hA : IsConnectionForm A)
    (u : gaugeGroup G P IB IG) :
    gaugeEquiv u (adCenterCurvatureClass hβ hA) = adCenterCurvatureClass hβ hA := by
  rw [adCenterCurvatureClass_def, gaugeEquiv_mk]
  refine Eq.trans ?_ (adCenterCurvatureClass_eq hβ (hA.mpullback_gaugeMap u.property) hA)
  rw [adCenterCurvatureClass_def]
  congr 1
  ext1
  exact (adCenterProjection_adCurvature_mpullback_gaugeMap hβ hA u).symm

end adCenterCohomology

end Connection

/-! ### Comparison with the real classes of {name}`TauCeti.Lie.Ad`-invariant linear forms -/

section Pairing

variable [PrincipalBundle G P] [IB.Boundaryless] [IG.Boundaryless] {L : EG →L[ℝ] ℝ}
  (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)

/-- The descended pairing of an exact central form $`d (p_{\mathfrak{z}} \circ b)` with {lean}`L` is
the exact form $`d \langle L, p_{\mathfrak{z}} \circ b\rangle_B` on the base. -/
theorem descendedPairing_mem_exactForms {k : ℕ} {η : adTensorialForms G P IB IG k}
    (hη : η ∈ adCenterExactForms G P IB IG k) :
    PrincipalBundle.descendedPairing hL η ∈ exactForms IB B k := by
  rcases k with _ | k
  · rw [adCenterExactForms_zero, Submodule.mem_bot] at hη
    rw [hη, map_zero]
    exact zero_mem _
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  rw [descendedPairing_eq_mextDerivₗ hb.symm, exactForms_succ]
  exact LinearMap.mem_range_self _ _

namespace adCenterCohomology

/-- The *real class of an {name}`TauCeti.Lie.Ad`-invariant linear form* on
$`H^k(B; \mathfrak{z}_P)`: the linear map $`H^k(B; \mathfrak{z}_P) \to H^k(B)`,
$`[\eta] \mapsto [\langle L, \eta\rangle_B]`, induced by the descended pairing with a real linear
form {lean}`L` on the Lie algebra invariant under the adjoint action
({name}`TauCeti.PrincipalBundle.descendedPairing`). -/
def descendedPairing {k : ℕ} : adCenterCohomology G P IB IG k →ₗ[ℝ] deRhamCohomology IB B k :=
  Submodule.liftQ _ (deRhamCohomology.mk IB k ∘ₗ
    (PrincipalBundle.descendedPairing hL ∘ₗ (adCenterClosedForms G P IB IG k).subtype).codRestrict _
      fun η ↦ (isClosed_descendedPairing (hL := hL)
        (mem_adCenterClosedForms.1 η.property).2).mem_closedForms)
    fun _ hη ↦ LinearMap.mem_ker.2 <|
      (deRhamCohomology.mk_eq_zero_iff IB k _).2 (descendedPairing_mem_exactForms hL hη)

@[simp]
theorem descendedPairing_mk {k : ℕ} (η : adCenterClosedForms G P IB IG k) :
    descendedPairing hL (mk G P IB IG k η) =
      deRhamCohomology.mk IB k
        ⟨PrincipalBundle.descendedPairing hL (η : adTensorialForms G P IB IG k),
          (isClosed_descendedPairing (hL := hL)
            (mem_adCenterClosedForms.1 η.property).2).mem_closedForms⟩ :=
  (rfl)

variable {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- *The central curvature class refines the real curvature classes*: an
{name}`TauCeti.Lie.Ad`-invariant linear form {lean}`L` sends
$`[F^{\mathfrak{z}}_A] \in H^2(B; \mathfrak{z}_P)` to the de Rham class of the closed form
$`\langle L, F_A\rangle_B`, because {lean}`L` kills the derived algebra and so
$`L \circ p_{\mathfrak{z}} = L`. -/
theorem descendedPairing_adCenterCurvatureClass (hA : IsConnectionForm A) :
    descendedPairing hL (adCenterCurvatureClass hβ hA) =
      deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩ := by
  -- `L ∘ p_𝔷 = L`, since `L` kills brackets.
  have hLp (X : GroupLieAlgebra IG G) : L (Lie.centerProjection IG G X) = L X := by
    rw [Lie.centerProjection_apply]
    exact LieAlgebra.apply_centerProjection_of_forall_apply_lie_eq_zero _
      (f := ((L : EG →ₗ[ℝ] ℝ) : GroupLieAlgebra IG G →ₗ[ℝ] ℝ))
      (Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq hL) X
  rw [adCenterCurvatureClass_def, descendedPairing_mk]
  congr 2
  rw [IsConnectionForm.eq_curvaturePairing_iff, mpullback_proj_descendedPairing]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    RoughForm.mapCoeff_apply, adCenterProjection_val_apply, coe_adCurvature]
  exact hLp _

end adCenterCohomology

end Pairing

end TauCeti.PrincipalBundle
