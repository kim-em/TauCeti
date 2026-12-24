/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Geometry.Contact.StableHamiltonian.Distribution
public import TauCeti.Geometry.Contact.StableHamiltonian.Flat
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Manifold.TwoForm.Characteristic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.Flow.Monodromy
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.Flow.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic flow of a stable Hamiltonian structure

Let $`(\alpha, \omega)` be a stable Hamiltonian structure on a finite-dimensional boundaryless
manifold $`M` ({name}`TauCeti.SmoothForm.IsStableHamiltonian`), with characteristic vector field
$`R` ({name}`TauCeti.SmoothForm.characteristicVectorField`), the vector field with $`\alpha(R) = 1`,
$`\iota_R \omega = 0`, which also satisfies $`\iota_R d\alpha = 0`. These are the end data of the
cylindrical compactness theorem of Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, and the closed orbits
of $`R` are the asymptotic limits of the holomorphic curves it counts. This file constructs the flow
of $`R` and the linear algebra of its closed orbits, generalizing the Reeb flow of a contact form,
which is the case $`\omega = d\alpha`, to the closed-$`\alpha` (Levi-flat) case and to every other
stable Hamiltonian structure.

The characteristic vector field is smooth
({name}`TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicVectorField`, in
{module}`TauCeti.Geometry.Contact.StableHamiltonian.Flat`), so it has a local flow.

* *Invariance.* Wherever the local flow $`\varphi` of $`R` ({name}`TauCeti.flowOf`) is defined, it
  preserves both forms: $`\varphi_t^* \alpha = \alpha` because $`\alpha(R) = 1` and
  $`\iota_R d\alpha = 0`, and $`\varphi_t^* \omega = \omega` because $`\omega` is closed and
  $`\iota_R \omega = 0`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply)}`IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply`,
  {forward (full := TauCeti.SmoothForm.IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply_twoForm)}`IsStableHamiltonian.mpullback_flowOf_characteristicVectorField_apply_twoForm`).
  So its differential preserves the hyperplane field $`\xi = \ker \alpha`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff)}`IsStableHamiltonian.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff`).
* *Symplectic transport.* The form $`\omega` is a linear symplectic form on each hyperplane $`\xi_x`
  ({name}`TauCeti.SmoothForm.kerSymplecticForm`, in
  {module}`TauCeti.Geometry.Contact.StableHamiltonian.Distribution`). Wherever the flow takes $`p`
  to $`q`, its differential restricts to a linear symplectomorphism
  $`(\xi_p, \omega_p) \simeq (\xi_q, \omega_q)`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.kerFlowEquiv)}`IsStableHamiltonian.kerFlowEquiv`,
  {forward (full := TauCeti.SmoothForm.IsStableHamiltonian.isSymplectomorphism_kerFlowEquiv)}`IsStableHamiltonian.isSymplectomorphism_kerFlowEquiv`).
* *Linearized return maps.* At a point $`p` returning to itself at time $`T`, the restriction of
  $`d\varphi_T(p)` to $`\xi_p` is the linearized return map
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn)}`IsStableHamiltonian.linearizedReturn`),
  a linear symplectomorphism of $`(\xi_p, \omega_p)`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.isSymplectomorphism_linearizedReturnEquiv)}`IsStableHamiltonian.isSymplectomorphism_linearizedReturnEquiv`).
  Its iterates are the return maps at the multiples of $`T`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn_natCast_mul)}`IsStableHamiltonian.linearizedReturn_natCast_mul`),
  the return map at a sum of return times is the composite
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn_add)}`IsStableHamiltonian.linearizedReturn_add`),
  and flowing along the orbit conjugates it to the return map at the new base point
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.conj_kerFlowEquiv_linearizedReturn)}`IsStableHamiltonian.conj_kerFlowEquiv_linearizedReturn`),
  so its characteristic polynomial and eigenvalues are invariants of the orbit
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.hasEigenvalue_linearizedReturn_iff_of_flowOf)}`IsStableHamiltonian.hasEigenvalue_linearizedReturn_iff_of_flowOf`).
  Since $`d\varphi_T(p)` fixes $`R(p)` and preserves $`\xi_p`, the characteristic polynomial of the
  full monodromy $`d\varphi_T(p)` is $`(X - 1)` times that of the linearized return map
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.charpoly_mfderiv_flowOf_characteristicVectorField)}`IsStableHamiltonian.charpoly_mfderiv_flowOf_characteristicVectorField`).
  So whether $`1` is an eigenvalue of the linearized return map, the nondegeneracy condition that
  the compactness theorem imposes on closed orbits, depends only on the orbit and not on the base
  point.
* *Poincaré sections.* For a local function $`g` with $`dg_p(R(p)) \ne 0`, whose level set is a
  section transverse to the flow, projection along $`R(p)`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.kerSectionEquivKerDistribution)}`IsStableHamiltonian.kerSectionEquivKerDistribution`)
  conjugates the normal return derivative of the section to the linearized return map
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.kerSectionEquivKerDistribution_conj_normalReturnDerivative)}`IsStableHamiltonian.kerSectionEquivKerDistribution_conj_normalReturnDerivative`),
  so they have the same characteristic polynomial
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.charpoly_normalReturnDerivative_eq)}`IsStableHamiltonian.charpoly_normalReturnDerivative_eq`),
  and the return derivative has the same nonzero eigenvalues
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.hasEigenvalue_returnDerivative_iff)}`IsStableHamiltonian.hasEigenvalue_returnDerivative_iff`).
  So $`1` is not an eigenvalue of the linearized return map exactly when some transverse section has
  a return derivative without eigenvalue $`1`.
* *The complete flow.* When $`R` is complete, as on a compact manifold
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.isCompleteVectorField_characteristicVectorField)}`IsStableHamiltonian.isCompleteVectorField_characteristicVectorField`),
  its flow is a global flow
  {forward (full := TauCeti.SmoothForm.IsStableHamiltonian.characteristicFlow)}`IsStableHamiltonian.characteristicFlow`
  without rest points
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.exists_characteristicFlow_ne)}`IsStableHamiltonian.exists_characteristicFlow_ne`),
  whose orbits are the integral curves of $`R`. It is jointly smooth
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.contMDiff_characteristicFlow_uncurry)}`IsStableHamiltonian.contMDiff_characteristicFlow_uncurry`),
  its time-$`t` maps are the global flow diffeomorphisms
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.characteristicFlow_eq_globalFlowDiffeomorph)}`IsStableHamiltonian.characteristicFlow_eq_globalFlowDiffeomorph`),
  and their differentials preserve $`R`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.mfderiv_characteristicFlow_apply_self)}`IsStableHamiltonian.mfderiv_characteristicFlow_apply_self`).
  Its closed orbits are studied in
  {module -checked}`TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic`.
* *Action.* Since $`\alpha(R) = 1`, the integral of $`\alpha` along an integral curve of $`R` over
  $`a..b` is $`b - a`
  ({forward (full := TauCeti.SmoothForm.IsStableHamiltonian.pathIntegral_of_isMIntegralCurve)}`IsStableHamiltonian.pathIntegral_of_isMIntegralCurve`).

For a contact form $`\alpha`, the characteristic vector field of $`(\alpha, d\alpha)` is by
definition the Reeb vector field
({name (scope := "TauCeti.Geometry.Contact.Reeb")}`TauCeti.SmoothForm.characteristicVectorField_mextDerivₗ`).
The Reeb-flow API of {module -checked}`TauCeti.Geometry.Contact.Flow`
({name (scope := "TauCeti.Geometry.Contact.Flow")}`TauCeti.SmoothForm.IsContactForm.kerFlowEquiv`,
{name (scope := "TauCeti.Geometry.Contact.Flow")}`TauCeti.SmoothForm.IsContactForm.linearizedReebReturn`,
{name (scope := "TauCeti.Geometry.Contact.Flow")}`TauCeti.SmoothForm.IsContactForm.reebFlow` and
their lemmas) is the case $`\omega = d\alpha` of the one here, and is derived from it.

## Main declarations

* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField`,
  {forward}`TauCeti.SmoothForm.IsStableHamiltonian.apply_mfderiv_flowOf_characteristicVectorField_twoForm`:
  the differential of the local flow preserves $`\alpha` and $`\omega`.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.kerFlowLinearMap`,
  {forward}`TauCeti.SmoothForm.IsStableHamiltonian.kerFlowEquiv`: transport of $`\xi` along the
  local flow.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturn`,
  {forward}`TauCeti.SmoothForm.IsStableHamiltonian.linearizedReturnEquiv`: the linearized return map
  of a closed orbit.
* {forward}`TauCeti.SmoothForm.IsStableHamiltonian.characteristicFlow`: the complete characteristic
  flow.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2.1 and §2.3.
* K. Cieliebak, K. Mohnke, _Compactness for punctured holomorphic curves_, J. Symplectic Geom. 3
  (2005), 589–654, §2.
-/

public section

noncomputable section

open Bundle Function Manifold Module Polynomial Set Filter
open scoped Manifold Topology

namespace TauCeti.SmoothForm

/-! ### The local characteristic flow -/

section Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

namespace IsStableHamiltonian

variable (h : α.IsStableHamiltonian ω)
include h

omit [I.Boundaryless] [T2Space M] in
/-- The characteristic vector field of a stable Hamiltonian structure is $`C^1`. -/
private theorem contMDiff_one_characteristicVectorField :
    ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, α.characteristicVectorField ω x⟩ : TangentBundle I M)) :=
  h.contMDiff_characteristicVectorField.of_le (by simp)

/-- *The local characteristic flow preserves {lean}`α`.* Wherever the flow of the characteristic
vector field through {lean}`x` is defined at time {lean}`t`, its time-{lean}`t` map pulls {lean}`α`
back to itself at {lean}`x`, since $`\alpha(R) = 1` and $`\iota_R d\alpha = 0`. -/
theorem mpullback_flowOf_characteristicVectorField_apply {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) :
    TauCeti.mpullback I I (flowOf (α.characteristicVectorField ω) t) α.val x = α.val x :=
  mpullback_flowOf_apply_of_interior_mextDeriv_eq_zero
    (contMDiff_one_characteristicVectorField h)
    (fun y ↦ apply_characteristicVectorField (h.isContact y))
    h.interior_mextDeriv_characteristicVectorField hx

/-- *The local characteristic flow preserves {lean}`ω`.* Wherever the flow of the characteristic
vector field through {lean}`x` is defined at time {lean}`t`, its time-{lean}`t` map pulls {lean}`ω`
back to itself at {lean}`x`, since {lean}`ω` is closed and $`\iota_R \omega = 0`. -/
theorem mpullback_flowOf_characteristicVectorField_apply_twoForm {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) :
    TauCeti.mpullback I I (flowOf (α.characteristicVectorField ω) t) ω.val x = ω.val x :=
  mpullback_flowOf_apply_of_mem_ker h.isClosed (contMDiff_one_characteristicVectorField h)
    (fun y ↦ mem_ker_bilinFormAt_iff.2 (apply_characteristicVectorField_left (h.isContact y))) hx

/-- Wherever the local characteristic flow is defined, its differential preserves {lean}`α`
pointwise. -/
@[simp]
theorem apply_mfderiv_flowOf_characteristicVectorField {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v : TangentSpace I x) :
    α.val (flowOf (α.characteristicVectorField ω) t x)
        ![mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v] = α.val x ![v] := by
  have h := congrArg (fun β ↦ β ![v]) (h.mpullback_flowOf_characteristicVectorField_apply hx)
  simpa only [TauCeti.mpullback_apply, Matrix.cons_val_fin_one,
    ← Matrix.vec_single_eq_const] using h

/-- Wherever the local characteristic flow is defined, its differential preserves {lean}`ω`
pointwise. -/
@[simp]
theorem apply_mfderiv_flowOf_characteristicVectorField_twoForm {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v w : TangentSpace I x) :
    ω.val (flowOf (α.characteristicVectorField ω) t x)
        ![mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v,
          mfderiv I I (flowOf (α.characteristicVectorField ω) t) x w] = ω.val x ![v, w] := by
  simpa only [bilinFormAt_apply, SmoothBundleForm.eval₂_apply] using
    bilinFormAt_mfderiv_flowOf h.isClosed (contMDiff_one_characteristicVectorField h)
      (fun y ↦ mem_ker_bilinFormAt_iff.2 (apply_characteristicVectorField_left (h.isContact y)))
      hx v w

/-- The differential of the local characteristic flow preserves and reflects membership in
$`\ker \alpha`. -/
theorem mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain (α.characteristicVectorField ω)) (v : TangentSpace I x) :
    mfderiv I I (flowOf (α.characteristicVectorField ω) t) x v ∈
        α.kerDistribution (flowOf (α.characteristicVectorField ω) t x) ↔
      v ∈ α.kerDistribution x := by
  rw [mem_kerDistribution, mem_kerDistribution, h.apply_mfderiv_flowOf_characteristicVectorField hx]

/-! ### Transport of the hyperplane field -/

/-- The differential of the local characteristic flow at {lean}`p`, restricted to the hyperplanes
$`\xi_p \to \xi_q` of $`\ker \alpha`, when {lean}`flowOf (α.characteristicVectorField ω) t p = q`.
-/
def kerFlowLinearMap {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    α.kerDistribution p →ₗ[ℝ] α.kerDistribution q := by
  subst hq
  exact (mfderiv I I (flowOf (α.characteristicVectorField ω) t) p).toLinearMap.restrict
    fun v hv ↦ (h.mfderiv_flowOf_characteristicVectorField_mem_kerDistribution_iff ht v).2 hv

/-- Evaluating {name}`kerFlowLinearMap` is applying the differential of the local characteristic
flow. -/
@[simp]
theorem coe_kerFlowLinearMap_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (v : α.kerDistribution p) :
    (h.kerFlowLinearMap ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) t) p v := by
  subst hq
  rfl

/-- At time $`0`, {name}`kerFlowLinearMap` is the identity of $`\xi_p`. -/
@[simp]
theorem kerFlowLinearMap_zero {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) 0 p = p) :
    h.kerFlowLinearMap h0 hp = LinearMap.id := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [h.coe_kerFlowLinearMap_apply, LinearMap.id_apply]
  exact mfderiv_flowOf_zero_apply_eq_self (α.characteristicVectorField ω) p v.val

/-- Composition law for {name}`kerFlowLinearMap` along the local characteristic flow. -/
theorem kerFlowLinearMap_comp {s t : ℝ} {p q r : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (ht : (t, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hr : flowOf (α.characteristicVectorField ω) t q = r)
    (hst : (s + t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hsr : flowOf (α.characteristicVectorField ω) (s + t) p = r) :
    (h.kerFlowLinearMap ht hr).comp (h.kerFlowLinearMap hs hq) = h.kerFlowLinearMap hst hsr := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
    h.coe_kerFlowLinearMap_apply]
  exact mfderiv_flowOf_add_apply (contMDiff_one_characteristicVectorField h) hs hq ht v.val

/-- The linear equivalence $`\xi_p \simeq_{\mathbb{R}} \xi_q` induced by the differential of the
local characteristic flow when {lean}`flowOf (α.characteristicVectorField ω) t p = q`. Its inverse
is transport along time $`-t`. -/
def kerFlowEquiv {t : ℝ} {p q : M} (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution q :=
  let hv := contMDiff_one_characteristicVectorField h
  have hneg : (-t, q) ∈ flowDomain (α.characteristicVectorField ω) :=
    hq ▸ neg_mem_flowDomain_flowOf hv ht
  have hback : flowOf (α.characteristicVectorField ω) (-t) q = p := hq ▸ flowOf_neg_flowOf hv ht
  LinearEquiv.ofLinearMap (h.kerFlowLinearMap ht hq) (h.kerFlowLinearMap hneg hback)
    (LinearMap.ext fun u ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
        LinearMap.id_apply]
      subst hq
      exact mfderiv_flowOf_mfderiv_flowOf_neg_apply hv ht u.val)
    (LinearMap.ext fun v ↦ Subtype.ext <| by
      rw [LinearMap.comp_apply, h.coe_kerFlowLinearMap_apply, h.coe_kerFlowLinearMap_apply,
        LinearMap.id_apply]
      subst hq
      exact mfderiv_flowOf_neg_mfderiv_flowOf_apply hv ht v.val)

/-- The linear map underlying {name}`kerFlowEquiv` is {name}`kerFlowLinearMap`. -/
@[simp]
theorem toLinearMap_kerFlowEquiv {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    (h.kerFlowEquiv ht hq).toLinearMap = h.kerFlowLinearMap ht hq := by
  unfold kerFlowEquiv
  rfl

/-- Evaluating {name}`kerFlowEquiv` is applying the differential of the local characteristic flow.
-/
@[simp]
theorem coe_kerFlowEquiv_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (v : α.kerDistribution p) :
    (h.kerFlowEquiv ht hq v : TangentSpace I q) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) t) p v := by
  unfold kerFlowEquiv
  exact h.coe_kerFlowLinearMap_apply ht hq v

/-- The inverse of {name}`kerFlowEquiv` is the differential of the local characteristic flow at time
$`-t`. -/
@[simp]
theorem coe_kerFlowEquiv_symm_apply {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) (u : α.kerDistribution q) :
    ((h.kerFlowEquiv ht hq).symm u : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) (-t)) q u := by
  let hv := contMDiff_one_characteristicVectorField h
  unfold kerFlowEquiv
  exact h.coe_kerFlowLinearMap_apply
    (hq ▸ neg_mem_flowDomain_flowOf hv ht) (hq ▸ flowOf_neg_flowOf hv ht) u

/-- *The local characteristic flow acts on $`\xi = \ker \alpha` by linear symplectomorphisms of
{lean}`ω`.* -/
theorem isSymplectomorphism_kerFlowEquiv {t : ℝ} {p q : M}
    (ht : (t, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) t p = q) :
    SymplecticForm.IsSymplectomorphism (kerSymplecticForm (h.isContact p))
      (kerSymplecticForm (h.isContact q)) (h.kerFlowEquiv ht hq) := by
  subst hq
  rw [SymplecticForm.isSymplectomorphism_iff]
  intro v w
  simp only [kerSymplecticForm_apply, coe_kerFlowEquiv_apply,
    h.apply_mfderiv_flowOf_characteristicVectorField_twoForm ht]

/-! ### The linearized return map of a closed orbit -/

/-- *The linearized return map* at a point {lean}`p` returning to itself at time {lean}`T` under the
characteristic flow: the restriction of
$`d(\operatorname{flowOf}(\operatorname{characteristicVectorField}(\alpha, \omega), T))_p` to
$`\xi_p`. -/
def linearizedReturn {T : ℝ} {p : M} (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    Module.End ℝ (α.kerDistribution p) :=
  h.kerFlowLinearMap hT hp

/-- The linearized return map packaged as a linear equivalence of $`\xi_p`. -/
def linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    α.kerDistribution p ≃ₗ[ℝ] α.kerDistribution p :=
  h.kerFlowEquiv hT hp

/-- The linear map underlying {name}`linearizedReturnEquiv` is {name}`linearizedReturn`. -/
@[simp]
theorem toLinearMap_linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    (h.linearizedReturnEquiv hT hp).toLinearMap = h.linearizedReturn hT hp := by
  unfold linearizedReturnEquiv linearizedReturn
  exact h.toLinearMap_kerFlowEquiv hT hp

/-- Evaluating {name}`linearizedReturnEquiv` is applying the differential of the time-{lean}`T` map.
-/
@[simp]
theorem coe_linearizedReturnEquiv_apply {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (v : α.kerDistribution p) :
    (h.linearizedReturnEquiv hT hp v : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) T) p v :=
  h.coe_kerFlowEquiv_apply hT hp v

/-- The inverse of {name}`linearizedReturnEquiv` is the differential of the time-$`(-T)` map. -/
@[simp]
theorem coe_linearizedReturnEquiv_symm_apply {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (v : α.kerDistribution p) :
    ((h.linearizedReturnEquiv hT hp).symm v : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) (-T)) p v :=
  h.coe_kerFlowEquiv_symm_apply hT hp v

/-- Evaluating the linearized return map is applying the differential of the time-{lean}`T` map. -/
@[simp]
theorem coe_linearizedReturn_apply {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (v : α.kerDistribution p) :
    (h.linearizedReturn hT hp v : TangentSpace I p) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) T) p v := by
  unfold linearizedReturn
  exact h.coe_kerFlowLinearMap_apply hT hp v

/-- Equal return times define the same linearized return map. -/
theorem linearizedReturn_congr_time {T₁ T₂ : ℝ} {p : M}
    (hT₁ : (T₁, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₁ : flowOf (α.characteristicVectorField ω) T₁ p = p)
    (hT₂ : (T₂, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₂ : flowOf (α.characteristicVectorField ω) T₂ p = p) (hT : T₁ = T₂) :
    h.linearizedReturn hT₁ hp₁ = h.linearizedReturn hT₂ hp₂ := by
  subst hT
  rfl

/-- At return time $`0`, the linearized return map is $`1`. -/
@[simp]
theorem linearizedReturn_zero {p : M}
    (h0 : ((0 : ℝ), p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) 0 p = p) :
    h.linearizedReturn h0 hp = 1 :=
  h.kerFlowLinearMap_zero h0 hp

/-- *The linearized return map is a linear symplectomorphism of $`(\xi_p, \omega_p)`.* -/
theorem isSymplectomorphism_linearizedReturnEquiv {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    SymplecticForm.IsSymplectomorphism (kerSymplecticForm (h.isContact p))
      (kerSymplecticForm (h.isContact p)) (h.linearizedReturnEquiv hT hp) :=
  h.isSymplectomorphism_kerFlowEquiv hT hp

/-- *Iterates of the linearized return map.* At an iterate return time $`k \cdot T`, the
linearized return map is the {lean}`k`-th power of the one at time {lean}`T`. -/
theorem linearizedReturn_natCast_mul {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (k : ℕ)
    (hkT : ((k : ℝ) * T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hkp : flowOf (α.characteristicVectorField ω) ((k : ℝ) * T) p = p) :
    h.linearizedReturn hkT hkp = h.linearizedReturn hT hp ^ k := by
  have hv := contMDiff_one_characteristicVectorField h
  induction k with
  | zero =>
    simp_rw [Nat.cast_zero, zero_mul, pow_zero] at hkT hkp ⊢
    exact h.linearizedReturn_zero hkT hkp
  | succ k ih =>
    obtain ⟨hkT', hkp'⟩ := flowOf_natCast_mul_of_flowOf_eq hv hT hp k
    have hadd : T + (k : ℝ) * T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    rw [pow_succ, ← ih hkT' hkp']
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [mul_apply_eq_comp, h.coe_linearizedReturn_apply, h.coe_linearizedReturn_apply,
      h.coe_linearizedReturn_apply, ← hadd]
    exact (mfderiv_flowOf_add_apply hv hT hp hkT' v.val).symm

/-- *Composition of linearized return maps.* The linearized return map at a sum of return times
is the composite of the return maps. -/
theorem linearizedReturn_add {T₁ T₂ : ℝ} {p : M}
    (hT₁ : (T₁, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₁ : flowOf (α.characteristicVectorField ω) T₁ p = p)
    (hT₂ : (T₂, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₂ : flowOf (α.characteristicVectorField ω) T₂ p = p)
    (hT₁₂ : (T₁ + T₂, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp₁₂ : flowOf (α.characteristicVectorField ω) (T₁ + T₂) p = p) :
    h.linearizedReturn hT₁₂ hp₁₂ = h.linearizedReturn hT₂ hp₂ * h.linearizedReturn hT₁ hp₁ := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, h.coe_linearizedReturn_apply, h.coe_linearizedReturn_apply,
    h.coe_linearizedReturn_apply]
  exact (mfderiv_flowOf_add_apply (contMDiff_one_characteristicVectorField h) hT₁ hp₁ hT₂
    v.val).symm

/-- *Base-point conjugacy along a closed orbit.* Flowing {lean}`p` to {lean}`q` at time {lean}`s`
conjugates the linearized return map at {lean}`p` to that at {lean}`q` by {name}`kerFlowEquiv`. -/
theorem conj_kerFlowEquiv_linearizedReturn {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hTq : (T, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hq' : flowOf (α.characteristicVectorField ω) T q = q) :
    (h.kerFlowEquiv hs hq).conj (h.linearizedReturn hT hp) = h.linearizedReturn hTq hq' := by
  have hv := contMDiff_one_characteristicVectorField h
  have hintertwine : ∀ v : α.kerDistribution p,
      h.kerFlowEquiv hs hq (h.linearizedReturn hT hp v) =
        h.linearizedReturn hTq hq' (h.kerFlowEquiv hs hq v) := fun v ↦ Subtype.ext <| by
    rw [h.coe_kerFlowEquiv_apply, h.coe_linearizedReturn_apply, h.coe_linearizedReturn_apply,
      h.coe_kerFlowEquiv_apply, mfderiv_flowOf_add_apply hv hT hp hs v.val,
      mfderiv_flowOf_add_apply hv hs hq hTq v.val, add_comm]
  refine LinearMap.ext fun u ↦ ?_
  rw [LinearEquiv.conj_apply_apply, hintertwine, LinearEquiv.apply_symm_apply]

/-- The characteristic polynomial of the linearized return map is invariant along the orbit. -/
theorem charpoly_linearizedReturn_eq_of_flowOf {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hTq : (T, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hq' : flowOf (α.characteristicVectorField ω) T q = q) :
    (h.linearizedReturn hT hp).charpoly = (h.linearizedReturn hTq hq').charpoly := by
  rw [← h.conj_kerFlowEquiv_linearizedReturn hs hq hT hp hTq hq', LinearEquiv.charpoly_conj]

/-- The eigenvalues of the linearized return map are invariant along the orbit. -/
theorem hasEigenvalue_linearizedReturn_iff_of_flowOf {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hq : flowOf (α.characteristicVectorField ω) s p = q)
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hTq : (T, q) ∈ flowDomain (α.characteristicVectorField ω))
    (hq' : flowOf (α.characteristicVectorField ω) T q = q) (μ : ℝ) :
    (h.linearizedReturn hT hp).HasEigenvalue μ ↔ (h.linearizedReturn hTq hq').HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_linearizedReturn_eq_of_flowOf hs hq hT hp hTq hq']

/-- *Monodromy splitting of a closed orbit.* Because $`T_p M = \xi_p \oplus \mathbb{R} R(p)` is
preserved by $`d\varphi_T(p)`, with $`d\varphi_T(p)(R(p)) = R(p)`, the characteristic polynomial of
the full monodromy $`d\varphi_T(p)` is $`(X - 1)` times that of the linearized return map on
$`\xi_p`. -/
theorem charpoly_mfderiv_flowOf_characteristicVectorField {T : ℝ} {p : M}
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    (mfderiv I I (flowOf (α.characteristicVectorField ω) T) p).toLinearMap.charpoly =
      (X - 1) * (h.linearizedReturn hT hp).charpoly :=
  charpoly_mfderiv_flowOf_eq_X_sub_one_mul_of_isCompl (contMDiff_one_characteristicVectorField h)
    hT hp (characteristicVectorField_ne_zero (h.isContact p))
    (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p))
    (h.coe_linearizedReturn_apply hT hp)

/-! ### Comparison with Poincaré sections -/

section SectionComparison

variable {g : M → ℝ} {T : ℝ} {p : M}

/-- The projection along $`R(p)` gives a linear equivalence between the tangent space $`\ker dg_p`
of any function {lean}`g` with $`dg_p(R(p)) \ne 0` and the hyperplane $`\xi_p = \ker \alpha_p`. -/
def kerSectionEquivKerDistribution (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0) :
    LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ) ≃ₗ[ℝ] α.kerDistribution p :=
  Submodule.equivOfIsCompl _ _ (ℝ ∙ α.characteristicVectorField ω p)
    (isCompl_ker_mvfderiv_span_singleton hgv)
    (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p))

omit [I.Boundaryless] [T2Space M] in
/-- {name}`kerSectionEquivKerDistribution` evaluates by projecting onto $`\xi_p` along
$`\mathbb{R} \cdot R(p)`. -/
@[simp]
theorem kerSectionEquivKerDistribution_apply
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0)
    (v : LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)) :
    h.kerSectionEquivKerDistribution hgv v =
      (α.kerDistribution p).projectionOnto (ℝ ∙ α.characteristicVectorField ω p)
        (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p)) v :=
  Submodule.equivOfIsCompl_apply _ _ _ _ _ v

omit [I.Boundaryless] [T2Space M] in
/-- The inverse of {name}`kerSectionEquivKerDistribution` evaluates by projecting onto $`\ker dg_p`
along $`\mathbb{R} \cdot R(p)`. -/
@[simp]
theorem kerSectionEquivKerDistribution_symm_apply
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0) (v : α.kerDistribution p) :
    (h.kerSectionEquivKerDistribution hgv).symm v =
      (LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)).projectionOnto
        (ℝ ∙ α.characteristicVectorField ω p) (isCompl_ker_mvfderiv_span_singleton hgv) v :=
  Submodule.equivOfIsCompl_symm_apply _ _ _ _ _ v

/-- *The linearized return map is conjugate to the normal return derivative.* For any local
transverse section $`\{g = g(p)\}`, the projection along $`R(p)` conjugates
{name}`TauCeti.normalReturnDerivative` to the linearized return map on $`\xi_p`, for the branch at
the specified return time {lean}`T`, including covered periods. -/
theorem kerSectionEquivKerDistribution_conj_normalReturnDerivative
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0)
    {hK : LinearMap.range (returnDerivative (α.characteristicVectorField ω) g T p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    (h.kerSectionEquivKerDistribution hgv).conj
        (normalReturnDerivative (α.characteristicVectorField ω) g T p hK) =
      h.linearizedReturn hT hp :=
  equivOfIsCompl_conj_normalReturnDerivative (contMDiff_one_characteristicVectorField h) hT hp
    hgv (isCompl_kerDistribution_span_characteristicVectorField (h.isContact p))
    (h.coe_linearizedReturn_apply hT hp)

/-- *Poincaré section comparison.* For any local scalar function {lean}`g` at {lean}`p` transverse
to the characteristic vector field ($`dg_p(R(p)) \ne 0`), the normal return derivative on
$`\ker dg_p` has the same characteristic polynomial as the linearized return map on $`\xi_p`. -/
theorem charpoly_normalReturnDerivative_eq
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0)
    {hK : LinearMap.range (returnDerivative (α.characteristicVectorField ω) g T p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} :
    (normalReturnDerivative (α.characteristicVectorField ω) g T p hK).charpoly =
      (h.linearizedReturn hT hp).charpoly := by
  have hX : (X - 1 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 1
  refine mul_left_cancel₀ hX ?_
  rw [← charpoly_mfderiv_flowOf_eq_X_sub_one_mul (contMDiff_one_characteristicVectorField h) hT hp
      hgv (h := hK),
    h.charpoly_mfderiv_flowOf_characteristicVectorField hT hp]

/-- Every eigenvalue (including $`1`) of the normal return derivative of any transverse section
is an eigenvalue of the linearized return map on $`\xi_p`, and conversely. -/
theorem hasEigenvalue_normalReturnDerivative_iff
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p)
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0)
    {hK : LinearMap.range (returnDerivative (α.characteristicVectorField ω) g T p) ≤
      LinearMap.ker (mvfderiv I g p : TangentSpace I p →ₗ[ℝ] ℝ)} (μ : ℝ) :
    (normalReturnDerivative (α.characteristicVectorField ω) g T p hK).HasEigenvalue μ ↔
      (h.linearizedReturn hT hp).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_normalReturnDerivative_eq hT hp hgv]

/-- Every nonzero eigenvalue (in particular $`\mu = 1`) of the return derivative
{name}`returnDerivative` on $`T_p M` of a transverse section is an eigenvalue of the linearized
return map on $`\xi_p`, and conversely. -/
theorem hasEigenvalue_returnDerivative_iff
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) (hg : ContMDiffAt I 𝓘(ℝ) 1 g p)
    (hgv : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0) {μ : ℝ} (hμ : μ ≠ 0) :
    (returnDerivative (α.characteristicVectorField ω) g T p).HasEigenvalue μ ↔
      (h.linearizedReturn hT hp).HasEigenvalue μ := by
  have hK := range_returnDerivative_le_ker (contMDiff_one_characteristicVectorField h) hT hp hg hgv
  rw [← h.hasEigenvalue_normalReturnDerivative_iff hT hp hgv (hK := hK) μ]
  exact (TauCeti.hasEigenvalue_normalReturnDerivative_iff (h := hK) hμ).symm

/-- The linearized return map at a return time {lean}`T` has no eigenvalue $`1` iff some local
transverse section through {lean}`p` has a return derivative without eigenvalue $`1` for the branch
at time {lean}`T`. The branch uses the specified return time, which need not be the least period. -/
theorem not_hasEigenvalue_one_linearizedReturn_iff_exists_not_hasEigenvalue_returnDerivative
    (hT : (T, p) ∈ flowDomain (α.characteristicVectorField ω))
    (hp : flowOf (α.characteristicVectorField ω) T p = p) :
    ¬(h.linearizedReturn hT hp).HasEigenvalue 1 ↔
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p ∧
        mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0 ∧
        ¬(returnDerivative (α.characteristicVectorField ω) g T p).HasEigenvalue 1 := by
  constructor
  · intro hnd
    obtain ⟨g, hg, hgv⟩ :=
      exists_contMDiffAt_mvfderiv_eq_one (characteristicVectorField_ne_zero (h.isContact p)) 1
    have hgv0 : mvfderiv I g p (α.characteristicVectorField ω p) ≠ 0 := hgv ▸ one_ne_zero
    exact ⟨g, hg, hgv0, mt (h.hasEigenvalue_returnDerivative_iff hT hp hg hgv0 one_ne_zero).1 hnd⟩
  · rintro ⟨g, hg, hgv, hnd⟩
    exact mt (h.hasEigenvalue_returnDerivative_iff hT hp hg hgv one_ne_zero).2 hnd

end SectionComparison

/-! ### The complete characteristic flow -/

section Complete

variable (hc : IsCompleteVectorField (α.characteristicVectorField ω))

/-- The global characteristic flow of a stable Hamiltonian structure whose characteristic vector
field is complete. -/
def characteristicFlow : Flow ℝ M :=
  globalFlow (α.characteristicVectorField ω) (contMDiff_one_characteristicVectorField h) hc

/-- Unfolds {name}`characteristicFlow` as {name}`TauCeti.globalFlow` of the characteristic vector
field. -/
theorem characteristicFlow_def :
    h.characteristicFlow hc =
      globalFlow (α.characteristicVectorField ω)
        (h.contMDiff_characteristicVectorField.of_le (by simp)) hc :=
  (rfl)

/-- The complete characteristic flow is the maximal flow of the characteristic vector field. -/
@[simp]
theorem characteristicFlow_apply (t : ℝ) (x : M) :
    h.characteristicFlow hc t x = flowOf (α.characteristicVectorField ω) t x := by
  rw [characteristicFlow, ← flowOf_eq_globalFlow]

/-- The time-{lean}`t` map of the complete characteristic flow is the local flow at time {lean}`t`.
-/
theorem characteristicFlow_eq_flowOf (t : ℝ) :
    (h.characteristicFlow hc t : M → M) = flowOf (α.characteristicVectorField ω) t :=
  funext (h.characteristicFlow_apply hc t)

/-- The characteristic flow has no rest points, since the characteristic vector field vanishes
nowhere. -/
theorem exists_characteristicFlow_ne (x : M) : ∃ t, h.characteristicFlow hc t x ≠ x := by
  by_contra! hfix
  exact characteristicVectorField_ne_zero (h.isContact x)
    ((forall_globalFlow_eq_self_iff (contMDiff_one_characteristicVectorField h) hc x).mp hfix)

/-- Every orbit of the characteristic flow is an integral curve of the characteristic vector
field. -/
theorem isMIntegralCurve_characteristicFlow (x : M) :
    IsMIntegralCurve (fun t ↦ h.characteristicFlow hc t x) (α.characteristicVectorField ω) :=
  isMIntegralCurve_globalFlow (contMDiff_one_characteristicVectorField h) hc x

/-- Every integral curve of the characteristic vector field is an orbit of the characteristic
flow. -/
theorem characteristicFlow_eq_of_isMIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) (t : ℝ) :
    h.characteristicFlow hc t (γ 0) = γ t :=
  globalFlow_eq_of_isMIntegralCurve _ hc hγ t

/-- The characteristic flow equals the time-{lean}`t` global flow diffeomorphism at every point. -/
theorem characteristicFlow_eq_globalFlowDiffeomorph (t : ℝ) (x : M) :
    h.characteristicFlow hc t x =
      globalFlowDiffeomorph hc le_top h.contMDiff_characteristicVectorField t x := by
  rw [h.characteristicFlow_def hc]
  exact (globalFlowDiffeomorph_apply hc le_top h.contMDiff_characteristicVectorField t x).symm

/-- The characteristic flow is jointly smooth in time and space. -/
theorem contMDiff_characteristicFlow_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I (⊤ : ℕ∞) (Function.uncurry (h.characteristicFlow hc)) := by
  rw [h.characteristicFlow_def hc]
  exact contMDiff_globalFlow_uncurry hc le_top h.contMDiff_characteristicVectorField

/-- The time-{lean}`t` map of the characteristic flow is smooth. -/
theorem contMDiff_characteristicFlow_apply (t : ℝ) :
    ContMDiff I I (⊤ : ℕ∞) (h.characteristicFlow hc t) := by
  rw [h.characteristicFlow_def hc]
  exact contMDiff_globalFlow_apply hc le_top h.contMDiff_characteristicVectorField t

/-- The differential of the characteristic flow preserves the characteristic vector field. -/
theorem mfderiv_characteristicFlow_apply_self (t : ℝ) (x : M) :
    mfderiv I I (h.characteristicFlow hc t) x (α.characteristicVectorField ω x) =
      α.characteristicVectorField ω (h.characteristicFlow hc t x) := by
  rw [h.characteristicFlow_def hc]
  exact mfderiv_globalFlow_apply_self _ hc t x

end Complete

/-- On a compact boundaryless manifold, the characteristic vector field of a stable Hamiltonian
structure is complete. -/
theorem isCompleteVectorField_characteristicVectorField [CompactSpace M] :
    IsCompleteVectorField (α.characteristicVectorField ω) :=
  isCompleteVectorField_of_compactSpace (contMDiff_one_characteristicVectorField h)

end IsStableHamiltonian

end Flow

/-! ### The action of characteristic integral curves -/

section Action

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

/-- *The action of a characteristic integral curve.* Since $`\alpha(R) = 1`, the line integral of
{lean}`α` along any integral curve {lean}`γ` of the characteristic vector field over $`a..b` equals
the elapsed time $`b - a`. -/
theorem IsStableHamiltonian.pathIntegral_of_isMIntegralCurve (h : α.IsStableHamiltonian ω)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) (a b : ℝ) :
    pathIntegral α.val γ a b = b - a := by
  rw [pathIntegral_def]
  have hint (t : ℝ) : α.val (γ t) (fun _ ↦ Manifold.curveVelocity I γ t) = 1 := by
    have hvel : Manifold.curveVelocity I γ t = α.characteristicVectorField ω (γ t) := by
      simpa only [Manifold.curveVelocityWithin_univ] using
        Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt (hγ t).hasMFDerivWithinAt
          uniqueDiffWithinAt_univ
    rw [hvel, ← Matrix.vec_single_eq_const, apply_characteristicVectorField (h.isContact _)]
  simp_rw [hint]
  exact (intervalIntegral.integral_const (1 : ℝ)).trans (by simp)

/-- The action $`\int_0^T \gamma^* \alpha` of a characteristic integral curve over $`0..T` is
{lean}`T`. -/
theorem IsStableHamiltonian.pathIntegral_zero_of_isMIntegralCurve (h : α.IsStableHamiltonian ω)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) (T : ℝ) :
    pathIntegral α.val γ 0 T = T := by
  rw [h.pathIntegral_of_isMIntegralCurve hγ, sub_zero]

end Action

end TauCeti.SmoothForm
