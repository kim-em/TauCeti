/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of locally constant functions with compact support

For a topological space $`X`, a point $`x : X` and an $`R`-module $`M`, evaluation at $`x` is an
$`R`-linear map $`C_c^{\infty}(X, M) \to M`
({forward}`LocallyConstant.compactlySupported.evalₗ`). For $`M = R` it is the Dirac functional
$`\delta_x` on the test functions $`C_c^{\infty}(X, R)`.

A functional that vanishes on every test function vanishing at $`x` is a multiple of $`\delta_x`:
the annihilator of the kernel of $`\delta_x` is the line $`R \cdot \delta_x`
({forward}`LocallyConstant.compactlySupported.dualAnnihilator_ker_evalₗ`). This holds with no
hypothesis on $`X`. When some test function does not vanish at $`x`, the indicator of its support, a
compact clopen set, is a test function equal to $`1` at $`x`, so $`\delta_x` is surjective and its
kernel is a hyperplane; otherwise $`\delta_x = 0` and its kernel is everything. On an l-space, for
instance a nonarchimedean local field, the test functions vanishing at $`x` are those supported in
$`X \setminus \{x\}`, so this classifies the distributions supported at a point.

## Main definitions

* {forward}`LocallyConstant.compactlySupported.evalₗ`: evaluation at $`x` on $`C_c^{\infty}(X, M)`.

## Main results

* {forward}`LocallyConstant.compactlySupported.exists_evalₗ_eq_one`: if some test function does not
  vanish at $`x`, some test function equals $`1` at $`x`.
* {forward}`LocallyConstant.compactlySupported.dualAnnihilator_ker_evalₗ`: the functionals vanishing
  on the test functions vanishing at $`x` are the multiples of $`\delta_x`.

## References

* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, p. 113, case (i) of the distributions supported at $`0`.
-/

public section

open Function Set

namespace LocallyConstant.compactlySupported

variable {R X M : Type*} [TopologicalSpace X]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- *Evaluation at a point* {lean}`x`, as an {lean}`R`-linear map $`C_c^{\infty}(X, M) \to M`. For
$`M = R` it is the Dirac functional $`\delta_x` on the test functions $`C_c^{\infty}(X, R)`. -/
def evalₗ (x : X) : compactlySupported R X M →ₗ[R] M :=
  FunLike.evalLinearMap R (LocallyConstant X M) x ∘ₗ (compactlySupported R X M).subtype

@[simp]
theorem evalₗ_apply (x : X) (f : compactlySupported R X M) :
    evalₗ R M x f = (f : LocallyConstant X M) x :=
  (rfl)

/-- If some scalar test function does not vanish at {lean}`x`, then the indicator of its support, a
compact clopen set, is a test function equal to $`1` at {lean}`x`. -/
theorem exists_evalₗ_eq_one {x : X} {f : compactlySupported R X R} (hf : evalₗ R R x f ≠ 0) :
    ∃ g : compactlySupported R X R, evalₗ R R x g = 1 := by
  have hK := (f : LocallyConstant X R).isClopen_support
  have hx : x ∈ support (f : LocallyConstant X R) := by simpa [Function.mem_support] using hf
  exact ⟨⟨(const X 1).indicator hK, indicator_mem_compactlySupported _ hK
    (hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property))⟩, by
      simp [LocallyConstant.indicator_of_mem _ hK hx]⟩

end Semiring

section CommRing

variable [CommRing R]

/-- *Functionals supported at a point.* A functional on the test functions $`C_c^{\infty}(X, R)`
vanishes on every test function vanishing at {lean}`x` exactly when it is a multiple of the Dirac
functional $`\delta_x`. -/
theorem dualAnnihilator_ker_evalₗ (x : X) :
    (LinearMap.ker (evalₗ R R x)).dualAnnihilator = R ∙ evalₗ R R x := by
  by_cases h : ∃ f : compactlySupported R X R, evalₗ R R x f ≠ 0
  · -- `δ_x` is surjective, so the annihilator of its kernel is the range of its transpose.
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := exists_evalₗ_eq_one hf
    have hsurj : Surjective (evalₗ R R x) := fun r => ⟨r • g, by simp [hg]⟩
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _ hsurj,
      LinearMap.range_dualMap_dual_eq_span_singleton]
  · -- Every test function vanishes at `x`, so both sides are `0`.
    push Not at h
    have h0 : evalₗ R R x = 0 := LinearMap.ext h
    rw [h0, LinearMap.ker_zero, Submodule.dualAnnihilator_top, Submodule.span_zero_singleton]

end CommRing

end LocallyConstant.compactlySupported
