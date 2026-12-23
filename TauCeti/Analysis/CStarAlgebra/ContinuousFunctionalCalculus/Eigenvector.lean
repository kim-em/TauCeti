/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import TauCeti.Topology.Algebra.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuous functional calculus on eigenvectors

For a point $`\mu`, let $`g x = (f x - f \mu) / (x - \mu)` be the difference quotient of $`f` at
$`\mu`. The scalar identity $`f x = g x (x - \mu) + f \mu` (valid at $`x = \mu` as well, since
division by zero is zero) passes to the continuous functional calculus whenever $`g` is continuous
on the spectrum of $`a`:

$`\operatorname{cfc}(f, a) - f(\mu) = \operatorname{cfc}(g, a) \cdot (a - \mu)`.

The hypothesis holds for every $`f` when the spectrum of $`a` is finite
({name}`Set.Finite.continuousOn`), and for every $`f` continuous on the spectrum when $`\mu` lies
outside it.

Consequently $`\operatorname{cfc}(f, a)` acts as multiplication by $`f \mu` on every eigenvector of
$`a` for the eigenvalue $`\mu`, in any module over the algebra. This is the description of the
functional calculus through eigenvectors, which is exact in finite dimension: the main examples of
elements with finite spectrum are the bounded operators on a finite-dimensional normed space, whose
spectrum is finite over every field of scalars acting compatibly
({name (scope := "TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional")}`ContinuousLinearMap.finite_spectrum`).
There the eigenvector action identifies the continuous functional calculus with any spectral
construction acting by $`f \mu` on the eigenvectors for $`\mu`.

## Main results

* {forward}`TauCeti.cfc_sub_algebraMap_eq_mul`:
  $`\operatorname{cfc}(f, a) - f(\mu) = \operatorname{cfc}(g, a) \cdot (a - \mu)` for the difference
  quotient $`g` of $`f` at $`\mu`, whenever $`g` is continuous on the spectrum of $`a`.
* {forward}`TauCeti.cfc_smul_of_smul_eq_algebraMap_smul`: if $`a \cdot m = \mu \cdot m` and the
  difference quotient of $`f` at $`\mu` is continuous on the spectrum of $`a`, then
  $`\operatorname{cfc}(f, a) \cdot m = f(\mu) \cdot m`.
* {forward}`TauCeti.cfc_indicator_smul_of_smul_eq_algebraMap_smul`: the spectral projection
  $`\operatorname{cfc}(\mathbf{1}_s, a)` fixes every eigenvector of $`a` for an eigenvalue
  $`\mu \in s`, when the frontier of $`s` misses the spectrum of $`a`.
-/

public section

namespace TauCeti

variable {R A : Type*} {p : A → Prop} [Field R] [StarRing R] [MetricSpace R]
  [IsTopologicalRing R] [ContinuousStar R] [TopologicalSpace A] [Ring A] [StarRing A]
  [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- *Factoring out an eigenvalue.* For any point {lean}`μ`, if the difference quotient of {lean}`f`
at {lean}`μ` is continuous on the spectrum of {lean}`a`, then $`\operatorname{cfc}(f, a) - f(\mu)`
factors through $`a - \mu` via that difference quotient. The hypothesis holds for every {lean}`f`
when the spectrum is finite ({name}`Set.Finite.continuousOn`), and for {lean}`f` continuous on the
spectrum when {lean}`μ` lies outside it. -/
theorem cfc_sub_algebraMap_eq_mul (f : R → R) (a : A) (μ : R)
    (hg : ContinuousOn (fun x ↦ (f x - f μ) / (x - μ)) (spectrum R a) := by cfc_cont_tac)
    (ha : p a := by cfc_tac) :
    cfc f a - algebraMap R A (f μ) =
      cfc (fun x ↦ (f x - f μ) / (x - μ)) a * (a - algebraMap R A μ) := by
  have hf : f = fun x ↦ (f x - f μ) / (x - μ) * (x - μ) + f μ := by
    funext x
    rcases eq_or_ne x μ with rfl | hx
    · simp
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx), sub_add_cancel]
  -- Rewrite only the symbol `f` of `cfc f a`, not the constant `f μ`.
  nth_rw 1 [hf]
  rw [cfc_add .., cfc_const .., cfc_mul .., cfc_sub .., cfc_id' .., cfc_const ..,
    add_sub_cancel_right]

/-- *Eigenvector action.* If $`a \cdot m = \mu \cdot m` in a module over the algebra and the
difference quotient of {lean}`f` at {lean}`μ` is continuous on the spectrum of {lean}`a`, then
$`\operatorname{cfc}(f, a) \cdot m = f(\mu) \cdot m`. When the spectrum of {lean}`a` is finite, the
hypothesis holds for every scalar function {lean}`f` ({name}`Set.Finite.continuousOn`). -/
theorem cfc_smul_of_smul_eq_algebraMap_smul {M : Type*} [AddCommGroup M] [Module A M]
    (f : R → R) {a : A} {μ : R} {m : M} (hm : a • m = algebraMap R A μ • m)
    (hg : ContinuousOn (fun x ↦ (f x - f μ) / (x - μ)) (spectrum R a) := by cfc_cont_tac)
    (ha : p a := by cfc_tac) :
    cfc f a • m = algebraMap R A (f μ) • m := by
  rw [← sub_eq_zero, ← sub_smul, cfc_sub_algebraMap_eq_mul f a μ hg, mul_smul, sub_smul,
    hm, sub_self, smul_zero]

/-- *Spectral projections fix eigenvectors.* If $`a \cdot m = \mu \cdot m` in a module over the
algebra for some $`\mu \in s`, and the frontier of {lean}`s` misses the spectrum of {lean}`a`, then
the spectral projection {lean}`cfc (s.indicator 1) a` fixes {lean}`m`. -/
theorem cfc_indicator_smul_of_smul_eq_algebraMap_smul [ContinuousInv₀ R] {M : Type*}
    [AddCommGroup M] [Module A M] {s : Set R} {a : A} {μ : R} {m : M}
    (hm : a • m = algebraMap R A μ • m) (hμ : μ ∈ s) (hs : Disjoint (frontier s) (spectrum R a))
    (ha : p a := by cfc_tac) :
    cfc (s.indicator (1 : R → R)) a • m = m := by
  -- The difference quotient of the indicator at `μ` vanishes on `s` and is `-(x - μ)⁻¹` off `s`.
  have hg : (fun x ↦ (s.indicator (1 : R → R) x - s.indicator 1 μ) / (x - μ)) =
      sᶜ.indicator fun x ↦ -(x - μ)⁻¹ := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx, hμ, neg_div]
  have hcont : ContinuousOn (fun x ↦ (s.indicator (1 : R → R) x - s.indicator 1 μ) / (x - μ))
      (spectrum R a) := by
    rw [hg]
    refine ContinuousOn.continuousOn_indicator_of_disjoint_frontier ?_ (by rwa [frontier_compl])
    rw [interior_compl]
    refine ((continuousOn_inv₀.comp (continuousOn_id.sub continuousOn_const) ?_).neg)
    intro x hx h
    obtain rfl : x = μ := sub_eq_zero.1 h
    exact hx (subset_closure hμ)
  rw [cfc_smul_of_smul_eq_algebraMap_smul _ hm hcont ha, Set.indicator_of_mem hμ, Pi.one_apply,
    map_one, one_smul]

end TauCeti
