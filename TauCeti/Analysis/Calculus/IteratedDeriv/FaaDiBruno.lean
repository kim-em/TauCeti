/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# The third derivative of a composition along a curve

Faà di Bruno's formula {name}`iteratedDeriv_vcomp_three` writes the third derivative of $`g \circ X`
at $`x` as four terms. After a continuous linear map $`L` that vanishes on the range of $`Dg(X(x))`,
the term with the third derivative of the curve drops out. What remains is the third derivative of
$`g` in the direction of the velocity $`X'(x)` and the second derivative of $`g` paired with the
velocity and the acceleration $`X''(x)`.

Along a line, the third derivative of $`s \mapsto g (x + s \cdot v)` at $`0` is $`D^3g(x) (v, v, v)`
({name}`ContDiffAt.deriv_deriv_deriv_comp_add_smul`). Reading a composition $`g \circ h` along a
line gives the third-order chain rule at a critical point $`h(x)` of $`g`, along a vector $`v` with
$`Dh(x)(v)` in the kernel of the Hessian of $`g`: the two terms of the chain rule other than
$`D^3g(h(x))(Dh(x)(v), Dh(x)(v), Dh(x)(v))` vanish there.

## Main results

* {forward}`TauCeti.iteratedDeriv_three_comp_of_apply_fderiv_eq_zero`: if $`L \circ Dg(X(x)) = 0`,
  then
  $`(L \circ g \circ X)'''(x) = L (D^3g (X', X', X')) + L (D^2g (X'', X')) + 2 L (D^2g (X', X''))`.
* {forward}`TauCeti.fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero`: if $`Dg(h(x)) = 0` and
  $`D^2g(h(x))(Dh(x)(v)) = 0`, then
  $`D^3(g \circ h)(x)(v, v, v) = D^3g(h(x))(Dh(x)(v), Dh(x)(v), Dh(x)(v))`.
-/

public section

namespace TauCeti

section NontriviallyNormedField

variable {𝕜 F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- *The third derivative of a composition along a curve, projected.* If {lean}`g` and the curve
{lean}`X` are $`C^3` and {lean}`L` vanishes on the range of $`Dg(X(x))`, then the third derivative
of {lean}`fun a ↦ L (g (X a))` at {lean}`x` is
$`L (D^3g (X', X', X')) + L (D^2g (X'', X')) + 2 L (D^2g (X', X''))`, with all derivatives of
{lean}`g` taken at {lean}`X x` and those of {lean}`X` at {lean}`x`. -/
theorem iteratedDeriv_three_comp_of_apply_fderiv_eq_zero {g : F → G} {L : G →L[𝕜] H}
    {X : 𝕜 → F} {x : 𝕜} (hg : ContDiffAt 𝕜 3 g (X x)) (hX : ContDiffAt 𝕜 3 X x)
    (hL : ∀ y, L (fderiv 𝕜 g (X x) y) = 0) :
    iteratedDeriv 3 (fun a ↦ L (g (X a))) x =
      L (fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) (X x) (deriv X x) (deriv X x) (deriv X x)) +
        L (fderiv 𝕜 (fderiv 𝕜 g) (X x) (iteratedDeriv 2 X x) (deriv X x)) +
        2 • L (fderiv 𝕜 (fderiv 𝕜 g) (X x) (deriv X x) (iteratedDeriv 2 X x)) := by
  -- Faà di Bruno's formula for `(L ∘ g) ∘ X`; `L ∘ Dg(X x) = 0` kills its last term.
  have hLg : fderiv 𝕜 (L ∘ g) (X x) = L.comp (fderiv 𝕜 g (X x)) :=
    (L.hasFDerivAt.comp (X x) (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h₃ := iteratedDeriv_vcomp_three (L.contDiff.contDiffAt.comp (X x) hg) hX
  rw [L.iteratedFDeriv_comp_left hg le_rfl, L.iteratedFDeriv_comp_left hg (i := 2) (by norm_num),
    hLg] at h₃
  simpa [Function.comp_def, hL, iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using h₃

end NontriviallyNormedField

section RCLike

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *The third-order chain rule along the kernel of the Hessian at a critical point.* Let {lean}`g`
be $`C^3` at {lean}`h x` and {lean}`h` be $`C^3` at {lean}`x`, with {lean}`h x` a critical point of
{lean}`g`. If $`Dh(x)(v)` lies in the kernel of the Hessian of {lean}`g` at {lean}`h x`, then
$`D^3(g \circ h)(x)(v, v, v) = D^3g(h(x))(Dh(x)(v), Dh(x)(v), Dh(x)(v))`. In general the third
derivative of $`g \circ h` along {lean}`v` has two more terms,
$`3 D^2g(h(x))(D^2h(x)(v, v), Dh(x)(v))` and $`Dg(h(x))(D^3h(x)(v, v, v))`; the hypotheses kill
both. -/
theorem fderiv_fderiv_fderiv_comp_apply_of_fderiv_eq_zero {g : F → G} {h : E → F} {x : E}
    (hg : ContDiffAt 𝕜 3 g (h x)) (hh : ContDiffAt 𝕜 3 h x) (hc : fderiv 𝕜 g (h x) = 0) {v : E}
    (hv : fderiv 𝕜 (fderiv 𝕜 g) (h x) (fderiv 𝕜 h x v) = 0) :
    fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 (g ∘ h))) x v v v =
      fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 g)) (h x) (fderiv 𝕜 h x v) (fderiv 𝕜 h x v)
        (fderiv 𝕜 h x v) := by
  have hdh : DifferentiableAt 𝕜 h x := hh.differentiableAt (by norm_num)
  -- Read the left side along the line `s ↦ x + s • v`, whose image under `h` is the curve `X`.
  have hline := ContDiffAt.iteratedDeriv_comp_add_smul (n := 3) (t := (0 : 𝕜)) (y := v)
    (by simpa using hg.comp x hh)
  rw [zero_smul, add_zero, iteratedFDeriv_three_apply] at hline
  rw [← hline]
  set X : 𝕜 → F := fun s ↦ h (x + s • v)
  have hX0 : X 0 = h x := by simp [X]
  have hX : ContDiffAt 𝕜 3 X 0 := by
    refine ContDiffAt.comp (g := h) (0 : 𝕜) ?_ (by fun_prop)
    simpa using hh
  have hX' : deriv X 0 = fderiv 𝕜 h x v := by
    have hline : HasDerivAt (fun s : 𝕜 ↦ x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add x
    have hh0 : HasFDerivAt h (fderiv 𝕜 h x) (x + (0 : 𝕜) • v) := by
      simpa using hdh.hasFDerivAt
    exact (hh0.comp_hasDerivAt (0 : 𝕜) hline).deriv
  have hsymm := hg.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_num)
  have h₃ := iteratedDeriv_three_comp_of_apply_fderiv_eq_zero (L := ContinuousLinearMap.id 𝕜 G)
    (g := g) (X := X) (x := 0) (by rwa [hX0]) hX (by simp [hX0, hc])
  -- The two middle terms vanish, since `Dh(x) v` is in the kernel of the symmetric Hessian.
  simp only [ContinuousLinearMap.coe_id', id_eq] at h₃
  rw [Function.comp_def, h₃, hX0, hX', hsymm (iteratedDeriv 2 X 0) (fderiv 𝕜 h x v)]
  simp [hv]

end RCLike

end TauCeti
