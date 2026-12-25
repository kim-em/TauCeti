/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting an {name (full := MeasureTheory.Lp)}`Lp` element along an equality of measures

Equal measures give _equal_ (not merely isomorphic) {name (full := MeasureTheory.Lp)}`Lp` types, so
an element of $`\operatorname{Lp}(E, p, \mu)` can be moved to $`\operatorname{Lp}(E, p, \nu)` by
{name}`cast` whenever $`\mu = \nu`. The cast is the identity on representatives, which is what
{forward}`TauCeti.coeFn_cast_Lp` records.

This is the bookkeeping a statement needs when a space is _defined_ with one description of its
measure and _used_ with another, for example a basis of $`L^2(\gamma)` fed to
{name (scope := "TauCeti.MeasureTheory.Function.WeightL2Isometry")}`TauCeti.weightL2Isometry`, whose
domain is spelled $`L^2` of {name (full := MeasureTheory.volume)}`volume` with a density
({name}`MeasureTheory.Measure.withDensity`).

Bundling that cast as a linear isometric equivalence, {forward}`TauCeti.castLpₗᵢ`, is what lets an
equality of measures be _composed_ with other isometries — for instance to feed
{name (scope := "TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map")}`HilbertBasis.mapₗᵢ`, which
needs a genuine linear isometric equivalence ({name}`LinearIsometryEquiv`) and not a {name}`cast`.

## Main statements

* {forward}`TauCeti.coeFn_cast_Lp`: the cast does not move representatives.
* {forward}`TauCeti.castLpₗᵢ`: the cast as a linear isometric equivalence.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {p : ℝ≥0∞} {μ ν : Measure α}

/-- *Transporting an {name}`Lp` element along an equality of measures does not move its
representative.* The {name}`cast` is along the equality of types {lean}`↥(Lp E p μ) = ↥(Lp E p ν)`
induced by $`\mu = \nu`, so it acts as the identity on functions. -/
@[simp]
theorem coeFn_cast_Lp (h : μ = ν) (f : Lp E p μ) (x : α) :
    ((cast (congrArg (fun m : Measure α => (Lp E p m : Type _)) h) f : Lp E p ν) : α → E) x
      = (f : α → E) x := by
  subst h
  rfl

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]

/-- *Equal measures give isometrically identical {name}`Lp` spaces.* This is {name}`cast` along the
equality of types {lean}`↥(Lp E p μ) = ↥(Lp E p ν)`, packaged as a linear isometric equivalence so
that it can be composed with other isometries; {forward}`TauCeti.coeFn_castLpₗᵢ` records that it
still does not move representatives. -/
noncomputable def castLpₗᵢ (h : μ = ν) : Lp E p μ ≃ₗᵢ[𝕜] Lp E p ν :=
  h.rec (motive := fun m _ => Lp E p μ ≃ₗᵢ[𝕜] Lp E p m) (LinearIsometryEquiv.refl 𝕜 _)

/-- *The isometric cast is the transport {name}`cast`.* This is what lets a consumer rewrite the
transported vector itself, rather than only its representative, so no extensionality step is needed
to get at it. -/
@[simp]
theorem castLpₗᵢ_apply (h : μ = ν) (f : Lp E p μ) :
    castLpₗᵢ (𝕜 := 𝕜) h f = cast (congrArg (fun m : Measure α => (Lp E p m : Type _)) h) f := by
  subst h
  rfl

/-- *The isometric cast does not move representatives.* This is not itself a {tactic}`simp` lemma:
{name}`TauCeti.castLpₗᵢ_apply` followed by {name}`TauCeti.coeFn_cast_Lp` already reduces its
left-hand side, so {tactic}`simp` reaches the same normal form and marking it too would only
duplicate them. -/
theorem coeFn_castLpₗᵢ (h : μ = ν) (f : Lp E p μ) (x : α) :
    ((castLpₗᵢ (𝕜 := 𝕜) h f : Lp E p ν) : α → E) x = (f : α → E) x := by
  subst h
  rfl

/-- The inverse of the isometric cast is the cast along the reversed equality. -/
@[simp]
theorem castLpₗᵢ_symm (h : μ = ν) :
    (castLpₗᵢ (𝕜 := 𝕜) (E := E) (p := p) h).symm = castLpₗᵢ h.symm := by
  subst h
  rfl

end TauCeti
