/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RootsOfUnity.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Power
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Analysis.Complex.RootsOfUnity.Quotient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# The rotated disc as a complex manifold

The open disc {forward_lean}`TauCeti.rootsOfUnityBall m r` of radius $`r` about $`0` in
$`\mathbb{C}` is an open subset of $`\mathbb{C}`, so it is a complex manifold modelled on
$`\mathbb{C}`, with the charts of $`\mathbb{C}` restricted to it. The group
{forward_lean}`rootsOfUnity m ℂ` of $`m`-th roots of unity acts on it by the rotations
$`u \mapsto \zeta u`, which are restrictions of complex linear maps of $`\mathbb{C}`, hence
holomorphic.

These instances make the disc with its rotations a base to which the manifold and quotient
constructions for actions by $`C^n` maps apply, for instance families of complex tori over the disc
on which the rotations lift.

## Main declarations

* {forward}`TauCeti.rootsOfUnityBall.opens`: the disc as an open subset of $`\mathbb{C}`, whose
  subtype is the disc itself.
* {forward}`TauCeti.rootsOfUnityBall.instChartedSpace`,
  {forward}`TauCeti.rootsOfUnityBall.instIsManifold`: the disc is a $`C^n` manifold modelled on
  $`\mathbb{C}` for every $`n`; for $`n = \omega` it is a complex manifold.
* {forward}`TauCeti.rootsOfUnityBall.contMDiff_val`: the inclusion of the disc into $`\mathbb{C}` is
  holomorphic.
* {forward}`TauCeti.rootsOfUnityBall.coe_chartAt_symm`: the inverse of a chart of the disc is the
  identity of $`\mathbb{C}` on its target.
* {forward}`TauCeti.rootsOfUnityBall.instContMDiffConstSMul`: the rotations act on the disc by
  $`C^n` maps, that is, by biholomorphisms.
* {forward}`TauCeti.rootsOfUnityBall.exists_contMDiffAt_powMap_eq_and_exp_eq`: near a nonzero point,
  the power map $`u \mapsto u^m` between the discs has a $`C^n` local section together with a $`C^n`
  logarithm of it (holomorphic for $`n \ne 0`).
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {m : ℕ} [NeZero m] {r : ℝ} {n : ℕ∞ω}

namespace rootsOfUnityBall

variable (m r) in
/-- The disc of radius {lean}`r` as an open subset of $`\mathbb{C}`. Its carrier is
{lean}`Metric.ball 0 r`, the carrier of {lean}`rootsOfUnityBall m r`, so its subtype is
definitionally the subtype of {lean}`rootsOfUnityBall m r`; the instances below transfer the
open-subset manifold structure of $`\mathbb{C}` along this equality. -/
noncomputable def opens : TopologicalSpace.Opens ℂ :=
  ⟨rootsOfUnityBall m r, isOpen_rootsOfUnityBall⟩

/-- The disc of radius {lean}`r` is an open subset of $`\mathbb{C}`, so it inherits the charts of
$`\mathbb{C}`. -/
noncomputable instance instChartedSpace : ChartedSpace ℂ (rootsOfUnityBall m r) :=
  inferInstanceAs (ChartedSpace ℂ (opens m r))

/-- The disc of radius {lean}`r` is a $`C^n` manifold modelled on $`\mathbb{C}`; for $`n = \omega`
it is a complex manifold. -/
instance instIsManifold : IsManifold 𝓘(ℂ) n (rootsOfUnityBall m r) :=
  inferInstanceAs (IsManifold 𝓘(ℂ) n (opens m r))

/-- The rotations by the {lean}`m`-th roots of unity act on the disc of radius {lean}`r` by $`C^n`
maps; for $`n = \omega` they are biholomorphisms of the disc. -/
instance instContMDiffConstSMul : ContMDiffConstSMul 𝓘(ℂ) n (rootsOfUnity m ℂ)
    (rootsOfUnityBall m r) where
  contMDiff_const_smul ζ := by
    have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (Subtype.val ∘ fun u : opens m r ↦
        (⟨ζ • (u : ℂ), (rootsOfUnityBall m r).smul_mem ζ u.property⟩ : opens m r)) :=
      (contMDiff_iff_contDiff.2 (contDiff_const_smul ((ζ : ℂˣ) : ℂ))).comp contMDiff_subtypeVal
    exact fun u ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (h u)

/-- The inclusion of the disc of radius {lean}`r` into $`\mathbb{C}` is $`C^n`; it is holomorphic.
-/
theorem contMDiff_val : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n ((↑) : rootsOfUnityBall m r → ℂ) :=
  contMDiff_subtypeVal (U := opens m r)

/-- The charts of the disc are restrictions of the identity chart of $`\mathbb{C}`: the inverse of a
chart sends each point of its target to that point of the disc. -/
theorem coe_chartAt_symm (u : rootsOfUnityBall m r) {w : ℂ} (hw : w ∈ (chartAt ℂ u).target) :
    ((chartAt ℂ u).symm w : ℂ) = w := by
  -- The charts of the disc are by definition those of `opens m r`, which
  -- `TopologicalSpace.Opens.chartAt_eq` identifies with restrictions of the charts of `ℂ`; the
  -- chart of `ℂ` at `u` is the identity (`chartAt_self_eq`).
  have h : chartAt ℂ u = (chartAt ℂ (u : ℂ)).subtypeRestr (s := opens m r) ⟨u⟩ :=
    TopologicalSpace.Opens.chartAt_eq (x := (u : opens m r))
  rw [h] at hw ⊢
  exact (chartAt ℂ (u : ℂ)).subtypeRestr_symm_apply ⟨u⟩ hw

end rootsOfUnityBall

/-- The inclusion of the rotated disc into $`\mathbb{C}` is a local biholomorphism. -/
theorem isLocalDiffeomorph_coe_rootsOfUnityBall {n : ℕ∞ω} :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) n ((↑) : rootsOfUnityBall m r → ℂ) :=
  isLocalDiffeomorph_subtype_val (U := ⟨_, isOpen_rootsOfUnityBall⟩)

/-- The coordinate $`u \mapsto u^m` of the quotient of the rotated disc is holomorphic. -/
theorem contMDiff_coe_pow_rootsOfUnityBall {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n fun u : rootsOfUnityBall m r ↦ (u : ℂ) ^ m :=
  (contDiff_id.pow m).contMDiff.comp isLocalDiffeomorph_coe_rootsOfUnityBall.contMDiff

/-- The power map between the two discs is holomorphic for their open-subset atlases. -/
theorem rootsOfUnityBall.contMDiff_powMap {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (rootsOfUnityBall.powMap m r) := by
  apply (contMDiff_subtypeVal_ball_comp_iff _).1
  simpa only [Function.comp_def, rootsOfUnityBall.coe_powMap] using
    (contMDiff_coe_pow_rootsOfUnityBall (m := m) (r := r) (n := n))

/-- *The quotient coordinate is a local biholomorphism off the centre.* For $`1 \le n`, the map
$`u \mapsto u^m` from the rotated disc to $`\mathbb{C}` is a $`C^n` local diffeomorphism at every
point other than the centre. -/
theorem isLocalDiffeomorphAt_coe_pow_rootsOfUnityBall {n : ℕ∞ω} (hn : 1 ≤ n)
    {u : rootsOfUnityBall m r} (hu : (u : ℂ) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) n (fun u : rootsOfUnityBall m r ↦ (u : ℂ) ^ m) u :=
  IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ)) (P := ℂ) (isLocalDiffeomorph_coe_rootsOfUnityBall u)
    (isLocalDiffeomorphAt_pow hn (NeZero.ne m) hu)

/-- *Holomorphic local roots and their logarithms.* For $`0 \le r` and $`t_0 \ne 0` in the disc of
radius $`r^m`, there are maps $`w` to the disc of radius {lean}`r` and $`L` to $`\mathbb{C}`, both
$`C^n` at {lean}`t₀` (holomorphic for $`n \ne 0`), such that every $`t \ne 0` has $`w t^m = t` and
$`\exp(L(t)) = w(t)`. -/
theorem rootsOfUnityBall.exists_contMDiffAt_powMap_eq_and_exp_eq (hr : 0 ≤ r)
    {t₀ : Metric.ball (0 : ℂ) (r ^ m)} (ht₀ : (t₀ : ℂ) ≠ 0) :
    ∃ (w : Metric.ball (0 : ℂ) (r ^ m) → rootsOfUnityBall m r)
      (L : Metric.ball (0 : ℂ) (r ^ m) → ℂ),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n w t₀ ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n L t₀ ∧
        ∀ t : Metric.ball (0 : ℂ) (r ^ m), (t : ℂ) ≠ 0 →
          rootsOfUnityBall.powMap m r (w t) = t ∧ Complex.exp (L t) = w t := by
  set z₀ := rootsOfUnityBall.rootMap hr t₀
  have hz₀m : (z₀ : ℂ) ^ m = t₀ := by
    rw [← rootsOfUnityBall.coe_powMap, rootsOfUnityBall.powMap_rootMap]
  have hz₀ : (z₀ : ℂ) ≠ 0 := fun h ↦ ht₀ (by rw [← hz₀m, h, zero_pow (NeZero.ne m)])
  let L : Metric.ball (0 : ℂ) (r ^ m) → ℂ := fun t ↦
    Complex.log z₀ + (m : ℂ)⁻¹ * Complex.log (t / (z₀ : ℂ) ^ m)
  -- The branch is holomorphic at `t₀`, where `t / z₀ ^ m = 1` lies in the slit plane.
  have hlog : ContDiffAt ℂ n (fun t ↦ Complex.log (t / (z₀ : ℂ) ^ m)) t₀ := by
    have h := (Complex.contDiffAt_log (n := n) (x := (t₀ : ℂ) / (z₀ : ℂ) ^ m)
      (by rw [hz₀m, div_self ht₀]; exact Complex.one_mem_slitPlane)).comp (t₀ : ℂ)
      (contDiffAt_id.div_const ((z₀ : ℂ) ^ m))
    exact h
  have hL : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n L t₀ := by
    have h := ((contDiffAt_const (c := Complex.log z₀)).add
      ((contDiffAt_const (c := (m : ℂ)⁻¹)).mul hlog)).contMDiffAt.comp t₀
      (contMDiff_subtypeVal_ball (I := 𝓘(ℂ)) (n := n) (c := (0 : ℂ)) (r := r ^ m)).contMDiffAt
    exact h
  let w : Metric.ball (0 : ℂ) (r ^ m) → rootsOfUnityBall m r := fun t ↦
    ⟨Complex.exp (L t), exp_log_add_inv_mul_log_div_pow_mem_rootsOfUnityBall hz₀ t⟩
  have hexp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n (((↑) : rootsOfUnityBall m r → ℂ) ∘ w) t₀ :=
    Complex.contDiff_exp.contMDiff.contMDiffAt.comp t₀ hL
  refine ⟨w, L, ?_, hL, fun t ht ↦ ⟨?_, rfl⟩⟩
  · exact (TauCeti.ContMDiffAt.subtypeVal_comp_iff (rootsOfUnityBall.opens m r) w t₀).1 hexp
  · exact Subtype.ext (by
      rw [rootsOfUnityBall.coe_powMap]; exact Complex.exp_log_add_inv_mul_log_div_pow hz₀ ht)

end TauCeti
