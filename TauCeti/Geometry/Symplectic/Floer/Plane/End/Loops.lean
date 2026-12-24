/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
public import TauCeti.Topology.Homotopy.CylinderLoops
import scripts.DocRoles

set_option doc.verso true

/-!
# The loops of a map of the plane along the end of a PSS plane

Let $`v` be a continuous map of the plane $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}`, read on
the cylindrical end of a PSS plane $`p` through the end lift
{name}`TauCeti.Floer.PSSPlane.cylindricalEndLift`: its loop at height $`s` is
$`t \mapsto v(\varphi(\varepsilon s + it))`, $`t \in [0, 1]`, with $`\varepsilon` the sign of the
end ({forward}`TauCeti.Floer.PSSPlane.endLoops`). These are the loops of the map
$`(s, t) \mapsto v(\varphi(\varepsilon s + it))` of the cylinder
({forward}`TauCeti.Floer.PSSPlane.endLoops_eq_cylinderLoops`), so they are closed and the
convergence lemmas for the loops of a cylinder apply to them. As $`s \to -\infty` they shrink to the
constant loop at the pole $`v(0)` ({forward}`TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`).

The convergence of the loops is taken in the compact-open topology of $`C(I, M)`. Uniform
convergence along the whole end $`s \to \infty` after an inducing map $`e : M \to F` into a uniform
space, such as the Whitney embedding of a manifold, implies it
({forward}`TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`).

## Main definitions

* {forward}`TauCeti.Floer.PSSPlane.endLoops`: the loops of a map of the plane along the end of a PSS
  plane.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.endLoops_eq_cylinderLoops`: they are the loops of a map of the
  cylinder.
* {forward}`TauCeti.Floer.PSSPlane.tendsto_endLoops_atBot`: the loops of a plane shrink to its pole.
* {forward}`TauCeti.Floer.PSSPlane.tendsto_endLoops_atTop_of_tendstoUniformly`: uniform convergence
  of the loops after an inducing map into a uniform space is convergence in $`C(I, M)`.
-/

public section

noncomputable section

open ContinuousMap Filter Topology

namespace TauCeti.Floer.PSSPlane

variable {M : Type*} [TopologicalSpace M]

/-- The *loops of a map of the plane along the end of a PSS plane* {lean}`p`: for a continuous
$`v : \mathbb{R} \times \mathbb{R} \to M`, its loop at height $`s` is
$`t \mapsto v(\varphi(\varepsilon s + it))`, $`t \in [0, 1]`, for the end lift $`\varphi` of
{lean}`p` ({name}`TauCeti.Floer.PSSPlane.cylindricalEndLift`) and the sign $`\varepsilon` of its
end, read on the plane through {name}`Complex.equivRealProdCLM`. It runs along the circle of radius
$`\exp(2\pi s)` about the pole. -/
def endLoops (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) : C(ℝ, C(unitInterval, M)) :=
  cylinderLoops (fun q : ℝ × ℝ => v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * q.1) + ↑q.2 * Complex.I))))
    (hv.comp (Complex.equivRealProdCLM.continuous.comp
      ((p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop))))

/-- The loops of a map {lean}`v` of the plane along the end of a PSS plane are the loops of the map
$`(s, t) \mapsto v(\varphi(\varepsilon s + it))` of the cylinder. -/
theorem endLoops_eq_cylinderLoops (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) :
    p.endLoops v hv = cylinderLoops (fun q : ℝ × ℝ => v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * q.1) + ↑q.2 * Complex.I))))
      (hv.comp (Complex.equivRealProdCLM.continuous.comp
        ((p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)))) :=
  (rfl)

@[simp]
theorem endLoops_apply (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) (s : ℝ)
    (t : unitInterval) :
    p.endLoops v hv s t = v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I))) :=
  cylinderLoops_apply _ _ s t

/-- Every loop of a map of the plane along the end of a PSS plane is closed. -/
theorem endLoops_apply_zero_eq_apply_one (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v)
    (s : ℝ) :
    p.endLoops v hv s 0 = p.endLoops v hv s 1 :=
  cylinderLoops_apply_zero_eq_apply_one _ (fun s => by
    simpa using congrArg (fun z => v (Complex.equivRealProdCLM z))
      (p.periodic_cylindricalEndLift (p.endSign * s) 0).symm) s

/-- *The loops of a plane shrink to its pole.* As $`s \to -\infty`, the loops of a continuous map
{lean}`v` of the plane along the end of a PSS plane converge in $`C(I, M)` to the constant loop at
{lean}`v 0`. -/
theorem tendsto_endLoops_atBot (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) :
    Tendsto (p.endLoops v hv) atBot
      (𝓝 (Path.refl (v 0)).toContinuousMap) := by
  -- The circles of radius `exp (2πs)` converge uniformly to the pole as `s → -∞`.
  let L : ℝ → C(unitInterval, ℂ) := fun s =>
    ⟨fun t => p.cylindricalEndLift (↑(p.endSign * s) + ↑(t : ℝ) * Complex.I),
      (p.contDiff_cylindricalEndLift (n := 0)).continuous.comp (by fun_prop)⟩
  have hL : Tendsto L atBot (𝓝 (ContinuousMap.const unitInterval 0)) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    have hexp : Tendsto (fun s : ℝ => Real.exp (2 * Real.pi * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))
    filter_upwards [(tendsto_order.1 hexp).2 ε hε] with s hs t
    simpa [L, dist_zero_left, norm_cylindricalEndLift, ← mul_assoc] using hs
  let w : C(ℂ, M) := ⟨fun z => v (Complex.equivRealProdCLM z),
    hv.comp Complex.equivRealProdCLM.continuous⟩
  have hw : p.endLoops v hv = fun s => w.comp (L s) := by
    funext s
    ext t
    simp [w, L]
  have h0 : w.comp (ContinuousMap.const unitInterval 0) =
      (Path.refl (v 0)).toContinuousMap := by
    ext t
    simp [w, Prod.mk_zero_zero]
  rw [hw, ← h0]
  exact ((ContinuousMap.continuous_postcomp w).tendsto _).comp hL

/-- *Convergence of the loops of a plane through an inducing map.* If the loops of {lean}`v` along
the end of the PSS plane {lean}`p` converge along the whole end $`s \to \infty` to a curve
{lean}`x`, uniformly after an inducing map {lean}`e` into a uniform space, then they converge in
$`C(I, M)` to every loop {lean}`γ` that agrees with {lean}`x` on the unit interval. This is
{name}`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly` for the map
$`(s, t) \mapsto v(\varphi(\varepsilon s + it))` of the cylinder. -/
theorem tendsto_endLoops_atTop_of_tendstoUniformly {F : Type*} [UniformSpace F] {e : M → F}
    (he : IsInducing e) (p : PSSPlane) (v : ℝ × ℝ → M) (hv : Continuous v) {x : ℝ → M}
    {γ : C(unitInterval, M)}
    (hγ : ∀ t : unitInterval, γ t = x t)
    (hconv : TendstoUniformly (fun s (t : ℝ) => e (v (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * s) + ↑t * Complex.I))))) (e ∘ x) atTop) :
    Tendsto (p.endLoops v hv) atTop (𝓝 γ) :=
  tendsto_cylinderLoops_of_tendstoUniformly he _ hγ hconv

end TauCeti.Floer.PSSPlane
