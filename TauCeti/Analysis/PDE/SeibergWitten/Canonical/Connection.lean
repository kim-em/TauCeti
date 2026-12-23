/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical connection on a field of canonical spinors

On a symplectic four-manifold with compatible almost complex structure $`J` and Kähler form
$`\omega`, Taubes writes a positive spinor of the canonical $`\mathrm{Spin}^c` structure as
$`\alpha u_0 + \beta`, where $`u_0` is a unit section of the canonical line, the range of
$`P_{\alpha} = (1 + C(i\omega) / 2) / 2` ({name}`TauCeti.SeibergWitten.cliffordProjection`). The
*canonical connection* $`A_0` is the connection on the determinant line for which the covariant
derivative of $`u_0` has no component along $`u_0`. Its Dirac operator on $`u_0` vanishes when
$`d\omega = 0`; the pointwise algebra behind this is in
{module}`TauCeti.Analysis.PDE.SeibergWitten.Canonical.Dirac`, with the derivatives taken as data.

This file supplies those derivatives for fields on a normed space, with the trivial connection on
$`W`. If $`\omega` is a field of two-vectors and $`u` a field of positive spinors with
$`P_{\alpha}(\omega y) u y = u y` near $`x`, then differentiating $`C(i\omega) u = 2 u` gives the
differentiated eigenvalue equation $`C(i\omega'(v)) u + C(i\omega) u'(v) = 2 u'(v)` at $`x`
({forward (full := TauCeti.SeibergWitten.cliffordRestriction_apply_add_cliffordRestriction_apply_of_hasFDerivAt)}`cliffordRestriction_apply_add_cliffordRestriction_apply_of_hasFDerivAt`),
the input of the pointwise projected-connection and Dirac identities. For a field $`\omega` of
self-dual two-vectors on the oriented four-space $`V`, such as the Kähler two-vectors of a varying
orthogonal complex structure, and a field $`u` with $`\|u x\| = 1`, if $`d\omega = 0` at $`x` then
$`\sum_k c(e_k) (\partial_{e_k} u - \langle u, \partial_{e_k} u\rangle u) = 0` at $`x`
({forward (full := TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt)}`sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt`).
When moreover $`u` has unit norm near $`x`, the left side is the Dirac operator of the canonical
connection applied to $`u`.

## Main results

* {forward}`TauCeti.SeibergWitten.cliffordRestriction_apply_add_cliffordRestriction_apply_of_hasFDerivAt`:
  the differentiated eigenvalue equation of a field of canonical spinors.
* {forward}`TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt`: Taubes's
  identity $`D_{A_0} u_0 = 0` for a field of canonical spinors on $`V`, from the derivatives of the
  fields.

## References

* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- *The differentiated eigenvalue equation*: if {lean}`ω` is a field of two-vectors and {lean}`u` a
field of positive spinors on a real normed space with $`P_{\alpha}(\omega y) u y = u y` near
{lean}`x`, so that $`C(i\omega) u = 2 u` near {lean}`x`, then their derivatives {lean}`ω'` and
{lean}`u'` at {lean}`x` satisfy $`C(i\omega'(v)) u + C(i\omega) u'(v) = 2 u'(v)`. -/
theorem cliffordRestriction_apply_add_cliffordRestriction_apply_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : E → ⋀[ℝ]^2 V} {ω' : E →L[ℝ] ⋀[ℝ]^2 V}
    {u : E → positiveHalfSpinors o ρ} {u' : E →L[ℝ] positiveHalfSpinors o ρ} {x : E}
    (hω : HasFDerivAt ω ω' x) (hu : HasFDerivAt u u' x)
    (hP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ (ω y) (u y) = u y) (v : E) :
    cliffordRestriction o ρ (ω' v) (u x) + cliffordRestriction o ρ (ω x) (u' v) =
      (2 : ℂ) • u' v := by
  -- The Clifford map, as a continuous real-linear map into real-linear endomorphisms of `W⁺`.
  let L : ⋀[ℝ]^2 V →L[ℝ] positiveHalfSpinors o ρ →L[ℝ] positiveHalfSpinors o ρ :=
    LinearMap.toContinuousLinearMap
      ((ContinuousLinearMap.restrictScalarsₗ ℂ (positiveHalfSpinors o ρ)
        (positiveHalfSpinors o ρ) ℝ ℝ) ∘ₗ cliffordRestriction o ρ)
  have hL (F : ⋀[ℝ]^2 V) (ψ : positiveHalfSpinors o ρ) : L F ψ = cliffordRestriction o ρ F ψ := by
    simp [L]
  have hd := ((L.hasFDerivAt.comp x hω).clm_apply hu).unique
    ((hu.const_smul (2 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hP] with y hy
      rw [Function.comp_apply, hL, (cliffordProjection_apply_eq_self_iff o ρ).1 hy, Pi.smul_apply,
        ← Complex.coe_smul, Complex.ofReal_ofNat]))
  have h := congrArg (fun T ↦ T v) hd
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, hL, smul_apply] at h
  rw [add_comm, h, ← Complex.coe_smul, Complex.ofReal_ofNat]

/-- *Taubes's identity $`D_{A_0} u_0 = 0` for a field of canonical spinors*: let {lean}`ω` be a
field of self-dual two-vectors on {lean}`V` near {lean}`x`, and {lean}`u` a field of spinors on the
canonical lines, $`P_{\alpha}(\omega y) u y = u y` near {lean}`x`, with {lean}`‖u x‖ = 1` and $`W^+`
of complex dimension two. If $`\sum_k v_k \wedge \partial_{v_k} \omega = 0` at {lean}`x`, then

$`\sum_k c(v_k) (\partial_{v_k} u - \langle u, \partial_{v_k} u\rangle u) = 0` at {lean}`x`.

For an orthonormal frame $`v_k = e_k` the hypothesis is $`d\omega = 0` at {lean}`x`. If moreover
$`\|u y\| = 1` near {lean}`x`, then $`\partial u - \langle u, \partial u\rangle u` is the covariant
derivative of {lean}`u` for the canonical connection, for the trivial connection on {lean}`W`, and
the left side is its Dirac operator applied to {lean}`u` at {lean}`x`. -/
theorem sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hkl : 2 + 2 = finrank ℝ V) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) {ω : V → ⋀[ℝ]^2 V}
    {ω' : V →L[ℝ] ⋀[ℝ]^2 V} {u : V → positiveHalfSpinors o ρ}
    {u' : V →L[ℝ] positiveHalfSpinors o ρ} {x : V} (hω : HasFDerivAt ω ω' x)
    (hu : HasFDerivAt u u' x) (hsd : ∀ᶠ y in 𝓝 x, o.hodgeStar hkl (ω y) = ω y)
    (hP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ (ω y) (u y) = u y) (hu₁ : ‖u x‖ = 1)
    {κ : Type*} {s : Finset κ} (v : κ → V)
    (hdω : ∑ k ∈ s, ExteriorAlgebra.wedgeLeft (v k) 2 (ω' (v k)) = 0) :
    ∑ k ∈ s, ρ (ι Q (v k)) ((u' (v k) - ⟪u x, u' (v k)⟫_ℂ • u x : positiveHalfSpinors o ρ) : W) =
      0 := by
  refine sum_ι_apply_sub_inner_smul_eq_zero hQ hkl hρ hW (mem_of_mem_nhds hsd)
    (mem_of_mem_nhds hP) hu₁ v (fun k _ ↦ ?_)
    (fun k _ ↦
      cliffordRestriction_apply_add_cliffordRestriction_apply_of_hasFDerivAt hω hu hP (v k))
    hdω
  -- The derivative of the field `ω` of self-dual two-vectors is self-dual.
  let S : Submodule ℝ (⋀[ℝ]^2 V) := LinearMap.ker ((o.hodgeStar hkl).toLinearMap - LinearMap.id)
  have hx : o.hodgeStar hkl (ω x) = ω x := mem_of_mem_nhds hsd
  have hmem := hω.apply_mem_of_eventually_sub_mem (Submodule.isClosed_of_finiteDimensional S) (by
    filter_upwards [hsd] with y hy
    simp [S, hy, hx]) (v k)
  simpa [S, sub_eq_zero] using hmem

end TauCeti.SeibergWitten
