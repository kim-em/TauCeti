/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Commutative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Surface
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Lie.Subgroup.Commutative
import scripts.DocRoles

set_option doc.verso true

/-!
# The moduli torus of flat connections on a principal circle bundle

Let $`P \to B` be a smooth principal circle bundle, with structure group $`U(1)` = {name}`Circle`,
over a finite-dimensional boundaryless manifold $`B`, and suppose that $`P` carries a flat
connection form $`A_0`. This holds for the trivial bundle, and over a closed oriented surface it
holds exactly for the bundles of degree zero, by Chern–Weil theory (which is not used here). This
file identifies the moduli space {name}`TauCeti.PrincipalBundle.flatModuli` of flat connections on
$`P` modulo the gauge group of $`P` with the moduli space of flat connections on the trivial bundle,
and hence with the torus $`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})`.

Write $`\xi` for the generator of $`t \mapsto \exp(i t)` in the Lie algebra of the circle.

* *Flat connections.* The structure group is commutative, so the connection forms on $`P` are the
  translates $`A_0 + \pi^*(a \xi)` of $`A_0` by the real one-forms $`a` on the base
  ({name}`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`), and the
  curvature of $`A_0 + \pi^*(a \xi)` is $`\pi^*(da\, \xi)`. So the flat connections are exactly the
  translates by the closed one-forms ({forward}`TauCeti.closedFormsEquivFlatCircleConnectionForms`).
* *Gauge transformations.* The gauge group of $`P` is the group of smooth maps
  $`\bar{u} : B \to U(1)` ({name}`TauCeti.PrincipalBundle.gaugeGroupEquivContMDiffMap`), acting by
  $`u \bullet A = A + \pi^*((\bar{u}^{-1})^* \theta)`, and the Maurer–Cartan form $`\theta` of the
  circle pulls back to the real logarithmic derivative, $`w^* \theta = \lambda_w \xi` with
  $`w^{-1}\, dw = i \lambda_w` ({name}`ContMDiffMap.mpullback_leftMaurerCartanForm_circle`). So $`u`
  acts on the closed form $`a` by $`a \mapsto a - \lambda_{\bar{u}}`, which is the gauge action
  {name}`TauCeti.circleGaugeAction` on the trivial bundle.

Hence the gauge orbits of flat connections on $`P` are the classes of closed forms modulo the real
logarithmic derivatives ({forward}`TauCeti.flatModuliCircleEquivClosedFormsQuotient`), that is
$`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})` ({forward}`TauCeti.flatModuliCircleEquivDeRhamQuotient`).
On a compact connected base this is a torus $`(\mathbb{R} / 2\pi\mathbb{Z})^b` with
$`b = \dim H^1_{dR}(B)` ({forward}`TauCeti.nonempty_flatModuli_circle_equiv_of_compactSpace`), and
over a closed connected oriented surface of genus $`g` it is $`(\mathbb{R} / 2\pi\mathbb{Z})^{2g}`
({forward}`TauCeti.surfaceFlatModuliCircleEquiv`), the Atiyah–Bott torus of flat
$`U(1)`-connections. The identifications depend on the choice of $`A_0`: changing it translates the
closed forms. They are equivalences of sets; no topology on
{name (full := TauCeti.PrincipalBundle.flatModuli)}`flatModuli` is constructed here.

## Main definitions

* {forward}`TauCeti.closedFormsEquivFlatCircleConnectionForms`: the flat connections on $`P` are the
  translates $`A_0 + \pi^*(a \xi)` by the closed real one-forms $`a`.
* {forward}`TauCeti.flatModuliCircleEquivClosedFormsQuotient`: flat connections on $`P` modulo gauge
  are the closed one-forms modulo the real logarithmic derivatives of circle-valued maps.
* {forward}`TauCeti.flatModuliCircleEquivDeRhamQuotient`: flat connections on $`P` modulo gauge are
  $`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})`.
* {forward}`TauCeti.surfaceFlatModuliCircleEquiv`: over a closed oriented surface of genus $`g`,
  flat connections on $`P` modulo gauge are the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{2g}`.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the torus of flat $`U(1)`-connections over a
  surface of genus $`g`).
-/

public section

noncomputable section

open Bundle Function Manifold Module MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Real
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

/-- The model space of the Lie algebra of the circle. -/
local notation "𝔲₁" => EuclideanSpace ℝ (Fin 1)

/-- The real line read in the Lie algebra of the circle: `t ↦ t ξ` for the generator `ξ` of
`t ↦ exp (i t)`. -/
local notation "ι₁" => (circleGroupLieAlgebraEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))

/-- The coordinate of the Lie algebra of the circle normalized by `ξ ↦ 1`, inverse to `ι₁`. -/
local notation "κ₁" => (circleGroupLieAlgebraEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)

variable {B : Type} [TopologicalSpace B]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [IsManifold IB ∞ B] [IB.Boundaryless]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁} (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
  {A₀ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1}

/-- The pullback along the bundle projection of the form `a ξ`, for a real one-form `a` on the
base. -/
local notation "liftξ " a:max =>
  SmoothForm.mpullback (proj Circle P) (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
    (SmoothForm.mapCoeff ι₁ a)

omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- The real forms on the base embed into the forms on the total space by $`a \mapsto \pi^*(a \xi)`.
-/
private theorem lift_injective {k : ℕ} : Injective fun a : SmoothForm IB B ℝ k ↦ liftξ a := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ Circle P IB (𝓡 1)
  refine (SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective Circle P) (hsub.surjective_mfderiv (by simp))).comp ?_
  intro a a' h
  simpa [SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_comp_coe_symm,
    SmoothForm.mapCoeff_id] using congrArg (SmoothForm.mapCoeff κ₁) h

include hβ in
omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- The curvature of $`A_0 + \pi^*(a \xi)` is $`\pi^*(da\, \xi)` when {lean}`A₀` is flat: the Lie
algebra of the circle is commutative, so the curvature is the exterior derivative. -/
private theorem gaugeCurvature_add_lift (hA₀ : gaugeCurvature β A₀ = 0)
    (a : SmoothForm IB B ℝ 1) :
    gaugeCurvature β (A₀ + liftξ a) =
      SmoothForm.mpullback (proj Circle P) (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff ι₁ (mextDerivₗ IB 1 a)) := by
  obtain rfl := Lie.eq_zero_of_forall_eq_lie_of_isMulCommutative hβ
  rw [gaugeCurvature_zero_bracket] at hA₀ ⊢
  rw [map_add, hA₀, zero_add, SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mapCoeff]

include hβ in
omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- When {lean}`A₀` is flat, $`A_0 + \pi^*(a \xi)` is flat exactly when {lean}`a` is closed. -/
private theorem gaugeCurvature_add_lift_eq_zero_iff (hA₀ : gaugeCurvature β A₀ = 0)
    (a : SmoothForm IB B ℝ 1) :
    gaugeCurvature β (A₀ + liftξ a) = 0 ↔ a ∈ closedForms IB B 1 := by
  rw [gaugeCurvature_add_lift hβ hA₀, mem_closedForms_iff_mextDerivₗ_eq_zero]
  refine ⟨fun h ↦ lift_injective (P := P) ?_, fun h ↦ ?_⟩
  · simpa using h
  · rw [h, map_zero, map_zero]

/-! ### Flat connections as closed forms -/

/-- The translate $`A_0 + \pi^*(a \xi)` of a flat connection form by a closed one-form {lean}`a` is
a flat connection form. -/
private theorem add_lift_mem_flatConnectionForms
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    A₀ + liftξ a.val ∈ flatConnectionForms Circle P IB (𝓡 1) hβ :=
  have hA₀' := (mem_flatConnectionForms_iff hβ).1 hA₀
  (mem_flatConnectionForms_iff hβ).2 ⟨hA₀'.1.add_mpullback_proj _,
    (gaugeCurvature_add_lift_eq_zero_iff hβ hA₀'.2 a.val).2 a.property⟩

/-- Every flat connection form {lean}`A` is a translate $`A_0 + \pi^*(a \xi)` of the flat connection
form {lean}`A₀` by a closed one-form $`a`. -/
private theorem exists_closedForm_eq_add_lift
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ)
    {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1}
    (hA : A ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    ∃ a : closedForms IB B 1, A = A₀ + liftξ a.val := by
  have hA₀' := (mem_flatConnectionForms_iff hβ).1 hA₀
  have hA' := (mem_flatConnectionForms_iff hβ).1 hA
  obtain ⟨η, rfl, -⟩ := hA₀'.1.existsUnique_eq_add_mpullback_proj hA'.1
  -- `η` is `(κ₁ η) ξ`, since `κ₁` and `ι₁` are inverse.
  have hη : SmoothForm.mapCoeff ι₁ (SmoothForm.mapCoeff κ₁ η) = η := by
    rw [SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_symm_comp_coe,
      SmoothForm.mapCoeff_id, LinearMap.id_apply]
  have hmem : SmoothForm.mapCoeff κ₁ η ∈ closedForms IB B 1 := by
    rw [← gaugeCurvature_add_lift_eq_zero_iff hβ hA₀'.2, hη]
    exact hA'.2
  exact ⟨⟨_, hmem⟩, by rw [hη]⟩

/-- *The flat connections on a principal circle bundle are the translates of one of them by the
closed one-forms on the base.* If {lean}`A₀` is a flat connection form on {lean}`P`, then
$`a \mapsto A_0 + \pi^*(a \xi)` is a bijection from the closed real one-forms $`a` on {lean}`B` onto
the flat connection forms on {lean}`P`, where $`\xi` is the generator of $`t \mapsto \exp(i t)`. -/
def closedFormsEquivFlatCircleConnectionForms
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    closedForms IB B 1 ≃ flatConnectionForms Circle P IB (𝓡 1) hβ :=
  Equiv.ofBijective (fun a ↦ ⟨A₀ + liftξ a.val, add_lift_mem_flatConnectionForms hβ hA₀ a⟩)
    ⟨fun _ _ h ↦ Subtype.ext <| lift_injective (P := P) <|
      add_left_cancel (congrArg Subtype.val h),
    fun A ↦ (exists_closedForm_eq_add_lift hβ hA₀ A.property).imp fun _ h ↦ Subtype.ext h.symm⟩

/-- The flat connection of a closed one-form {lean}`a` is $`A_0 + \pi^*(a \xi)`. -/
@[simp]
theorem coe_closedFormsEquivFlatCircleConnectionForms_apply
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a :
        SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1) =
      A₀ + SmoothForm.mpullback (proj Circle P)
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1)) (SmoothForm.mapCoeff ι₁ a.val) :=
  (rfl)

/-- The flat connection form {lean}`A` is the translate $`A_0 + \pi^*(a \xi)` by its closed one-form
$`a`. -/
theorem add_mpullback_proj_closedFormsEquivFlatCircleConnectionForms_symm
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ)
    (A : flatConnectionForms Circle P IB (𝓡 1) hβ) :
    A₀ + SmoothForm.mpullback (proj Circle P)
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff ι₁ ((closedFormsEquivFlatCircleConnectionForms hβ hA₀).symm A).val) =
      A :=
  congrArg Subtype.val ((closedFormsEquivFlatCircleConnectionForms hβ hA₀).apply_symm_apply A)

/-- *The gauge action on the translates of {lean}`A₀`.* A gauge function {lean}`u` of the circle
bundle, with smooth map $`\bar{u} : B \to U(1)` on the base, sends $`A_0 + \pi^*(a \xi)` to
$`A_0 + \pi^*((a - \lambda_{\bar{u}}) \xi)`, where $`\lambda_{\bar{u}}` is the real logarithmic
derivative of {forward_lean}`ū`, $`\bar{u}^{-1}\, d\bar{u} = i \lambda_{\bar{u}}`. This is the gauge
action {name}`TauCeti.circleGaugeAction` of {forward_lean}`ū` on the connection $`d + i a` of the
trivial bundle. -/
theorem gaugeGroup_smul_add_mpullback_proj_eq_circleGaugeAction
    (hA₀ : PrincipalBundle.IsConnectionForm A₀) (u : gaugeGroup Circle P IB (𝓡 1))
    (a : SmoothForm IB B ℝ 1) :
    u • (A₀ + liftξ a) =
      A₀ + liftξ (circleGaugeAction (gaugeGroupEquivContMDiffMap Circle P IB (𝓡 1) u) a) := by
  rw [(hA₀.add_mpullback_proj (SmoothForm.mapCoeff ι₁ a)).gaugeGroup_smul_eq_add_mpullback_proj u,
    ContMDiffMap.mpullback_leftMaurerCartanForm_circle, map_inv, ContMDiffMap.circleLogDeriv_inv,
    circleGaugeAction_apply]
  simp only [map_sub, map_neg]
  abel

/-- Two translates of a connection form {lean}`A₀` by closed one-forms are related by a gauge
transformation exactly when the one-forms differ by the real logarithmic derivative of a
circle-valued map. -/
private theorem exists_smul_add_lift_eq_iff (hA₀ : PrincipalBundle.IsConnectionForm A₀)
    (a b : closedForms IB B 1) :
    (∃ u : gaugeGroup Circle P IB (𝓡 1), u • (A₀ + liftξ a.val) = A₀ + liftξ b.val) ↔
      -b + a ∈ circleLogDerivSubgroup IB B := by
  rw [mem_circleLogDerivSubgroup_iff,
    (gaugeGroupEquivContMDiffMap Circle P IB (𝓡 1)).surjective.exists]
  refine exists_congr fun u ↦ ?_
  rw [gaugeGroup_smul_add_mpullback_proj_eq_circleGaugeAction hA₀, add_right_inj,
    lift_injective.eq_iff, circleGaugeAction_apply]
  push_cast
  constructor <;> intro h
  · rw [← h]; abel
  · rw [h]; abel

/-! ### The moduli space -/

/-- *Flat connections on a principal circle bundle modulo gauge are closed one-forms modulo the
logarithmic derivatives.* If {lean}`P` carries a flat connection form {lean}`A₀`, then
$`A_0 + \pi^*(a \xi) \mapsto a` identifies the moduli space of flat connections on {lean}`P`, the
flat connection forms modulo the gauge group of {lean}`P`, with the closed real one-forms on
{lean}`B` modulo the real logarithmic derivatives of the smooth circle-valued maps, which is the
moduli space of flat connections on the trivial circle bundle. -/
def flatModuliCircleEquivClosedFormsQuotient (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    flatModuli Circle P IB (𝓡 1) hβ ≃ closedForms IB B 1 ⧸ circleLogDerivSubgroup IB B :=
  (Quotient.congr (closedFormsEquivFlatCircleConnectionForms hβ hA₀) fun a b ↦ by
    rw [QuotientAddGroup.leftRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      ← exists_smul_add_lift_eq_iff ((mem_flatConnectionForms_iff hβ).1 hA₀).1 b a]
    simp only [Subtype.ext_iff, SubMulAction.val_smul,
      coe_closedFormsEquivFlatCircleConnectionForms_apply]).symm

/-- The moduli class of the flat connection $`A_0 + \pi^*(a \xi)` is the class of {lean}`a`. -/
@[simp]
theorem flatModuliCircleEquivClosedFormsQuotient_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    flatModuliCircleEquivClosedFormsQuotient hβ hA₀
        (Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a)) =
      (QuotientAddGroup.mk a : closedForms IB B 1 ⧸ circleLogDerivSubgroup IB B) := by
  rw [flatModuliCircleEquivClosedFormsQuotient, Equiv.symm_apply_eq]
  exact (Quotient.congr_mk _ _ a).symm

/-- The flat connections whose moduli class is the class of {lean}`a` are those gauge equivalent to
$`A_0 + \pi^*(a \xi)`. -/
@[simp]
theorem flatModuliCircleEquivClosedFormsQuotient_symm_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    (flatModuliCircleEquivClosedFormsQuotient hβ hA₀).symm (QuotientAddGroup.mk a) =
      Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a) :=
  (Equiv.symm_apply_eq _).2 (flatModuliCircleEquivClosedFormsQuotient_mk hβ hA₀ a).symm

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- *Flat connections on a principal circle bundle modulo gauge are
$`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})`.* If {lean}`P` carries a flat connection form {lean}`A₀`,
then $`A_0 + \pi^*(a \xi) \mapsto [a]` identifies the moduli space of flat connections on {lean}`P`
with the quotient of the first de Rham cohomology of the base by the classes with periods in
$`2\pi\mathbb{Z}`. -/
def flatModuliCircleEquivDeRhamQuotient (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    flatModuli Circle P IB (𝓡 1) hβ ≃
      deRhamCohomology IB B 1 ⧸ deRhamCohomology.circlePeriodLattice IB B :=
  (flatModuliCircleEquivClosedFormsQuotient hβ hA₀).trans (flatCircleModuliEquiv IB B).toEquiv

/-- The moduli class of the flat connection $`A_0 + \pi^*(a \xi)` is the class of $`[a]` in
$`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})`. -/
@[simp]
theorem flatModuliCircleEquivDeRhamQuotient_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    flatModuliCircleEquivDeRhamQuotient hβ hA₀
        (Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a)) =
      (QuotientAddGroup.mk (deRhamCohomology.mk IB 1 a) :
        deRhamCohomology IB B 1 ⧸ deRhamCohomology.circlePeriodLattice IB B) := by
  rw [flatModuliCircleEquivDeRhamQuotient, Equiv.trans_apply,
    flatModuliCircleEquivClosedFormsQuotient_mk, (flatCircleModuliEquiv IB B).toEquiv_eq_coe,
    (flatCircleModuliEquiv IB B).coe_toEquiv]
  exact flatCircleModuliEquiv_mk a

/-- The flat connections whose moduli class is the class of $`[a]` in
$`H^1_{dR}(B) / 2\pi H^1(B; \mathbb{Z})` are those gauge equivalent to $`A_0 + \pi^*(a \xi)`. -/
@[simp]
theorem flatModuliCircleEquivDeRhamQuotient_symm_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    (flatModuliCircleEquivDeRhamQuotient hβ hA₀).symm
        (QuotientAddGroup.mk (deRhamCohomology.mk IB 1 a) :
          deRhamCohomology IB B 1 ⧸ deRhamCohomology.circlePeriodLattice IB B) =
      Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a) :=
  (Equiv.symm_apply_eq _).2 (flatModuliCircleEquivDeRhamQuotient_mk hβ hA₀ a).symm

/-- *On a compact connected base, flat connections on a principal circle bundle modulo gauge form
the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^b`*, $`b = \dim H^1_{dR}(B)`, as soon as the bundle
carries a flat connection. -/
theorem nonempty_flatModuli_circle_equiv_of_compactSpace [CompactSpace B] [PathConnectedSpace B]
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    Nonempty (flatModuli Circle P IB (𝓡 1) hβ ≃
      (Fin (finrank ℝ (deRhamCohomology IB B 1)) → AddCircle (2 * π))) :=
  (nonempty_flatCircleModuli_addEquiv_of_compactSpace IB B).map fun e ↦
    (flatModuliCircleEquivClosedFormsQuotient hβ hA₀).trans e.toEquiv

section Surface

variable {B E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [PathConnectedSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ, E) ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P 𝓘(ℝ, E) (𝓡 1)]
  {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁} (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
  {A₀ : SmoothForm (𝓘(ℝ, E).prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1}

/-- *Flat connections on a principal circle bundle over a closed oriented surface of genus $`g`,
modulo gauge, form the torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{2g}`*, as soon as the bundle carries a
flat connection {lean}`A₀`, for instance when it has degree zero. The class of $`A_0 + \pi^*(a \xi)`
goes to the point of the flat connection $`d + i a` on the trivial bundle
({forward}`TauCeti.surfaceFlatModuliCircleEquiv_mk_apply`), whose coordinates are the periods of
$`a` modulo $`2\pi` on $`2g` integral homology classes. -/
def surfaceFlatModuliCircleEquiv (hA₀ : A₀ ∈ flatConnectionForms Circle P 𝓘(ℝ, E) (𝓡 1) hβ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) B (Fin 2)) (hn : finrank ℝ E = 2) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, E)
    flatModuli Circle P 𝓘(ℝ, E) (𝓡 1) hβ ≃
      (Fin (2 * RiemannSurface.genus B) → AddCircle (2 * π)) :=
  (flatModuliCircleEquivClosedFormsQuotient hβ hA₀).trans
    (surfaceFlatCircleHolonomyEquiv o hn).toEquiv

/-- The torus point of the class of the flat connection $`A_0 + \pi^*(a \xi)` over a closed oriented
surface is that of the flat connection $`d + i a` on the trivial bundle, whose coordinates are the
periods of {lean}`a` modulo $`2\pi` on $`2g` integral homology classes
({name}`TauCeti.surfaceFlatCircleHolonomyEquiv_mk_apply`). -/
@[simp]
theorem surfaceFlatModuliCircleEquiv_mk_apply
    (hA₀ : A₀ ∈ flatConnectionForms Circle P 𝓘(ℝ, E) (𝓡 1) hβ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) B (Fin 2)) (hn : finrank ℝ E = 2)
    (a : closedForms 𝓘(ℝ, E) B 1) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, E)
    surfaceFlatModuliCircleEquiv hβ hA₀ o hn
        (Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a)) =
      surfaceFlatCircleHolonomyEquiv o hn (QuotientAddGroup.mk a) := by
  rw [surfaceFlatModuliCircleEquiv, Equiv.trans_apply, flatModuliCircleEquivClosedFormsQuotient_mk]
  -- `e.toEquiv x` and `e x` agree by definition of the coercion of an `AddEquiv`. Rewriting with
  -- `AddEquiv.toEquiv_eq_coe` instead times out in synthesizing the additive group structure of
  -- the closed forms, under the instance `FiniteCWType.of_isManifold` that the statement binds.
  exact (rfl)

/-- Over a closed oriented surface, the flat connections whose torus point is that of the flat
connection $`d + i a` on the trivial bundle are those gauge equivalent to $`A_0 + \pi^*(a \xi)`. -/
@[simp]
theorem surfaceFlatModuliCircleEquiv_symm_apply_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P 𝓘(ℝ, E) (𝓡 1) hβ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) B (Fin 2)) (hn : finrank ℝ E = 2)
    (a : closedForms 𝓘(ℝ, E) B 1) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, E)
    (surfaceFlatModuliCircleEquiv hβ hA₀ o hn).symm
        (surfaceFlatCircleHolonomyEquiv o hn (QuotientAddGroup.mk a)) =
      Quotient.mk'' (closedFormsEquivFlatCircleConnectionForms hβ hA₀ a) :=
  (Equiv.symm_apply_eq _).2 (surfaceFlatModuliCircleEquiv_mk_apply hβ hA₀ o hn a).symm

end Surface

end TauCeti
