/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The gauge group as a group acting on forms and on connections

Let $`P \to B` be a smooth principal $`G`-bundle, with gauge group $`\mathcal{G}`
({name}`TauCeti.PrincipalBundle.gaugeGroup`) acting on the total space by
$`\Phi_u(x) = x \cdot u(x)`. Pullback along $`\Phi_u` is a right action of $`\mathcal{G}` on the
forms on the total space ({name}`TauCeti.PrincipalBundle.mpullback_gaugeMap_mul`). This file bundles
the corresponding left action

$`u \cdot \varphi = (\Phi_{u^{-1}})^* \varphi`

as a {name}`DistribMulAction` of $`\mathcal{G}` on the smooth forms of every degree and coefficient
space ({forward}`TauCeti.PrincipalBundle.gaugeGroup_smul_def`), commuting with real scalars. On a
connection form it is the left gauge action
$`u \cdot A = \operatorname{Ad}(u) A + (u^{-1})^* \theta`, for a matrix group
$`u A u^{-1} - (du) u^{-1}`. So gauge orbits, stabilizers and orbit spaces of forms are Mathlib's
{name}`MulAction.orbit`, {name}`MulAction.stabilizer` and {name}`MulAction.orbitRel.Quotient`. The
stabilizer of a form for this action is the stabilizer
{name}`TauCeti.PrincipalBundle.gaugeStabilizer` defined through pullback
({forward}`TauCeti.PrincipalBundle.stabilizer_eq_gaugeStabilizer`).

The connection forms are invariant ({forward}`TauCeti.PrincipalBundle.connectionForms`), and the
curvature transforms by the adjoint action, $`F_{u \cdot A} = \operatorname{Ad}(u) F_A`
({forward}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_smul_apply`). Hence the flat
connection forms, the connection forms with $`F_A = 0`, are invariant as well
({forward}`TauCeti.PrincipalBundle.flatConnectionForms`). Their orbit spaces, the moduli spaces of
flat connections, are constructed in
{module -checked}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.instDistribMulActionGaugeGroupSmoothForm`: the gauge group acts
  on the forms on the total space by $`u \cdot \varphi = (\Phi_{u^{-1}})^* \varphi`
  ({forward}`TauCeti.PrincipalBundle.gaugeGroup_smul_def`).
* {forward}`TauCeti.PrincipalBundle.connectionForms`: the connection forms, as a sub-action.
* {forward}`TauCeti.PrincipalBundle.flatConnectionForms`: the flat connection forms, as a
  sub-action.

## Main results

* {forward}`TauCeti.PrincipalBundle.inv_smul_eq_mpullback`:
  $`u^{-1} \cdot \varphi = \Phi_u^* \varphi`.
* {forward}`TauCeti.PrincipalBundle.stabilizer_eq_gaugeStabilizer`: the stabilizer of a form for
  this action is its stabilizer under pullback.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_smul_apply`:
  $`F_{u \cdot A} = \operatorname{Ad}(u) F_A`.
* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_smul_eq_zero_iff`: flatness is
  gauge invariant.

## References

* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 2 (the gauge group acting on the space of
  connections).
* D. S. Freed, _Classical Chern–Simons theory, Part 1_, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections and curvature).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The action on forms -/

/-- *The gauge group acts on the forms on the total space* by
$`u \cdot \varphi = (\Phi_{u^{-1}})^* \varphi`, the pullback along the inverse gauge transformation
$`x \mapsto x \cdot u(x)^{-1}`. This turns the right action by pullback into a left action, by
linear maps. On a connection form it is the left gauge action
$`u \cdot A = \operatorname{Ad}(u) A + (u^{-1})^* \theta`. -/
instance instDistribMulActionGaugeGroupSmoothForm :
    DistribMulAction (gaugeGroup G P IB IG)
      (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) where
  smul u φ := SmoothForm.mpullback
    (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) φ
  one_smul φ := by
    refine (SmoothForm.mpullback_congr _ _ ?_ φ).trans (mpullback_gaugeMap_one φ)
    rw [inv_one]
  mul_smul u v φ := by
    refine (SmoothForm.mpullback_congr _ _ ?_ φ).trans (mpullback_gaugeMap_mul (v⁻¹).property
      (contMDiff_of_mem_gaugeGroup (u⁻¹).property) φ)
    rw [mul_inv_rev, Subgroup.coe_mul]
  smul_zero _ := map_zero _
  smul_add _ := map_add _

/-- The action of a gauge function on a form is the pullback along the inverse gauge
transformation. -/
theorem gaugeGroup_smul_def (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    u • φ = SmoothForm.mpullback
      (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) φ :=
  (rfl)

/-- The inverse of a gauge function acts by pullback along its gauge transformation:
$`u^{-1} \cdot \varphi = \Phi_u^* \varphi`. -/
theorem inv_smul_eq_mpullback (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    u⁻¹ • φ = SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ := by
  rw [gaugeGroup_smul_def]
  exact SmoothForm.mpullback_congr _ _ (by rw [inv_inv]) φ

/-- The gauge action on forms commutes with real scalars: each gauge function acts linearly. -/
instance instSMulCommClassGaugeGroupSmoothForm :
    SMulCommClass (gaugeGroup G P IB IG) ℝ
      (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) where
  smul_comm u c φ := by
    rw [gaugeGroup_smul_def, gaugeGroup_smul_def, map_smul]

/-- *The stabilizer of a form for the gauge action* is its stabilizer
{name}`TauCeti.PrincipalBundle.gaugeStabilizer` for pullback: $`u \cdot \varphi = \varphi` exactly
when $`\Phi_u^* \varphi = \varphi`. -/
theorem stabilizer_eq_gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    MulAction.stabilizer (gaugeGroup G P IB IG) φ = gaugeStabilizer φ := by
  ext u
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff, inv_smul_eq_mpullback, mem_gaugeStabilizer_iff]

/-! ### Connection forms -/

variable (G P IB IG) in
/-- The *connection forms* on the total space, as a sub-action of the gauge action on
$`\mathfrak{g}`-valued $`1`-forms: the gauge transform of a connection form is a connection form
({name}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`). -/
def connectionForms :
    SubMulAction (gaugeGroup G P IB IG) (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    where
  carrier := {A | IsConnectionForm A}
  smul_mem' u _ hA := IsConnectionForm.mpullback_gaugeMap hA (u⁻¹).property

@[simp]
theorem mem_connectionForms_iff {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    A ∈ connectionForms G P IB IG ↔ IsConnectionForm A :=
  Iff.rfl

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- *The curvature of a gauge transform*: $`F_{u \cdot A} = \operatorname{Ad}(u) F_A`, pointwise. -/
theorem gaugeCurvature_smul_apply (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β (u • A)).val x ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) ((u : ManifoldTotalSpace G P → G) x)
        ((gaugeCurvature β A).val x ![v, w]) := by
  rw [gaugeGroup_smul_def, hA.gaugeCurvature_mpullback_gaugeMap_apply hβ
    (contMDiff_of_mem_gaugeGroup u⁻¹.property), Subgroup.coe_inv, Pi.inv_apply, inv_inv]

/-- A gauge transform of a flat connection form is flat. -/
theorem gaugeCurvature_smul_eq_zero (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0) (u : gaugeGroup G P IB IG) :
    gaugeCurvature β (u • A) = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    hA.gaugeCurvature_smul_apply hβ u, hF]
  exact map_zero _

/-- *Flatness is gauge invariant*: $`F_{u \cdot A} = 0` exactly when $`F_A = 0`. -/
theorem gaugeCurvature_smul_eq_zero_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) :
    gaugeCurvature β (u • A) = 0 ↔ gaugeCurvature β A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ hA.gaugeCurvature_smul_eq_zero hβ h u⟩
  have hu : IsConnectionForm (u • A) := (connectionForms G P IB IG).smul_mem u hA
  simpa using hu.gaugeCurvature_smul_eq_zero hβ h u⁻¹

end IsConnectionForm

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

variable (G P IB IG) in
/-- The *flat connection forms* on the total space, the connection forms $`A` with $`F_A = 0`, as a
sub-action of the gauge action on $`\mathfrak{g}`-valued $`1`-forms. Here {lean}`β` is the bracket
of $`\mathfrak{g}`, through which the curvature $`F_A = dA + \frac{1}{2} [A \wedge A]` is defined.
-/
def flatConnectionForms (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    SubMulAction (gaugeGroup G P IB IG) (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    where
  carrier := {A | IsConnectionForm A ∧ gaugeCurvature β A = 0}
  smul_mem' u _ hA := ⟨(connectionForms G P IB IG).smul_mem u hA.1,
    hA.1.gaugeCurvature_smul_eq_zero hβ hA.2 u⟩

@[simp]
theorem mem_flatConnectionForms_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    A ∈ flatConnectionForms G P IB IG hβ ↔ IsConnectionForm A ∧ gaugeCurvature β A = 0 :=
  Iff.rfl

/-- Flat connection forms are connection forms. -/
theorem flatConnectionForms_le_connectionForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    flatConnectionForms G P IB IG hβ ≤ connectionForms G P IB IG :=
  fun _ hA ↦ hA.1

end TauCeti.PrincipalBundle
