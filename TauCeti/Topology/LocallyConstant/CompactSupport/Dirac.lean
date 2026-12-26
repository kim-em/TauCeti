/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.Eval
public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirac functionals and test functions supported away from a point

For a point $`x` of a topological space $`X` and an $`R`-module $`M`, evaluation at $`x` is the
$`R`-linear map $`\delta_x : C_c^{\infty}(X, M) \to M`
({name}`LocallyConstant.compactlySupported.evalₗ`); for $`M = R` it is the Dirac distribution at
$`x`.

A locally constant function vanishing at $`x` vanishes on a neighbourhood of $`x`. So in a Hausdorff
space the kernel of $`\delta_x` is the space of test functions supported away from $`x`, the image
of extension by zero from the open set $`X \setminus \{x\}`
({forward}`LocallyConstant.compactlySupported.ker_evalₗ`); this is the open-closed exact sequence
for the closed set $`\{x\}`. In an l-space (Hausdorff, locally compact and totally disconnected),
$`\delta_x` is surjective. Dualising, the linear functionals on $`C_c^{\infty}(X, R)` that vanish on
every test function supported away from $`x`, the distributions supported at $`x`, are exactly the
multiples of $`\delta_x`
({forward}`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`).
This differs from the real case, where the derivatives of the Dirac distribution are supported at a
point as well; on the Schwartz–Bruhat space of a nonarchimedean local field it is the classification
of the distributions supported at $`0`.

## Main results

* {forward}`LocallyConstant.compactlySupported.ker_evalₗ`: in a Hausdorff space, $`\ker \delta_x` is
  the image of extension by zero from $`X \setminus \{x\}`.
* {forward}`LocallyConstant.compactlySupported.evalₗ_surjective`: in an l-space, $`\delta_x` is
  surjective.
* {forward}`LocallyConstant.compactlySupported.dualAnnihilator_range_extendByZero_compl_singleton`:
  in a Hausdorff space, the functionals on $`C_c^{\infty}(X, R)` vanishing on the test functions
  supported in $`X \setminus \{x\}` form the line $`R \cdot \delta_x`.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2, Proposition 2, p. 8.
* S. S. Kudla, _Tate's thesis_, in _An introduction to the Langlands program_, Birkhäuser, 2003,
  Chapter 6, §3, pp. 115–116.
-/

public section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R X M : Type*} [TopologicalSpace X]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- *The kernel of $`\delta_x`.* In a Hausdorff space, a test function vanishes at {lean}`x` exactly
when it is the extension by zero of a test function on $`X \setminus \{x\}`. -/
theorem ker_evalₗ [T2Space X] (x : X) :
    LinearMap.ker (evalₗ R M x) =
      LinearMap.range (extendByZero R M (isOpen_compl_singleton (x := x))) := by
  rw [← (exact_extendByZero_restrict (R := R) (M := M) isOpen_compl_singleton).linearMap_ker_eq]
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, evalₗ_apply]
  constructor
  · intro hf
    refine compactlySupported.ext fun z => ?_
    -- The closed set `({x}ᶜ)ᶜ` is the point `x`.
    obtain ⟨z, hz⟩ := z
    rw [compl_compl, mem_singleton_iff] at hz
    subst hz
    simpa using hf
  · intro hf
    simpa using congr_arg (fun g : compactlySupported R (({x}ᶜ)ᶜ : Set X) M =>
      g.val (⟨x, by simp⟩ : (({x}ᶜ)ᶜ : Set X))) hf

/-- In an l-space every value is taken at {lean}`x` by some test function: $`\delta_x` is
surjective. -/
theorem evalₗ_surjective [T2Space X] [WeaklyLocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (x : X) : Surjective (evalₗ R M x) := by
  intro m
  -- Extend the constant function `m` on the closed point `{x}`.
  obtain ⟨f, hf⟩ := restrict_surjective (R := R) (M := M) (isClosed_singleton (x := x))
    ⟨const _ m, mem_compactlySupported.2 (HasCompactSupport.of_compactSpace _)⟩
  refine ⟨f, ?_⟩
  simpa using congr_arg (fun g : compactlySupported R ({x} : Set X) M =>
    g.val (⟨x, rfl⟩ : ({x} : Set X))) hf

end Semiring

/-- *Distributions supported at a point.* In a Hausdorff space {lean}`X`, a linear functional on
$`C_c^{\infty}(X, R)` vanishing on every test function supported in $`X \setminus \{x\}` is a
multiple of the Dirac functional $`\delta_x`, and conversely. -/
theorem dualAnnihilator_range_extendByZero_compl_singleton [CommRing R] [T2Space X] (x : X) :
    (LinearMap.range (extendByZero R R (isOpen_compl_singleton (x := x)))).dualAnnihilator =
      R ∙ evalₗ R R x := by
  rw [← ker_evalₗ, dualAnnihilator_ker_evalₗ]

end LocallyConstant.compactlySupported
