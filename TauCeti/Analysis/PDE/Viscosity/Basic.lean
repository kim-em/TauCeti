/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff
import TauCeti.Topology.Order.LocalExtr
import scripts.DocRoles

set_option doc.verso true

/-!
# Viscosity solutions of first-order equations

Let $`\Omega` be a subset of a real normed space $`V` and
$`F : V \to \mathbb{R} \to (V \to_{L[\mathbb{R}]} \mathbb{R}) \to \mathbb{R}`, where
$`V \to_{L[\mathbb{R}]} \mathbb{R}` is the space of continuous linear functionals. A function
$`u : V \to \mathbb{R}` is a _viscosity subsolution_ of $`F(x, u, Du) = 0` in $`\Omega` if
$`F(x_0, u(x_0), D\varphi(x_0)) \le 0` whenever $`\varphi` is $`C^1` at $`x_0 \in \Omega` and
$`u - \varphi` has a local maximum at $`x_0`; it is a _viscosity supersolution_ if
$`0 \le F(x_0, u(x_0), D\varphi(x_0))` whenever $`u - \varphi` has a local minimum at $`x_0`, and a
_viscosity solution_ if it is both. No regularity of $`u`, $`F` or $`\Omega` is part of the
predicates.

The predicates only involve $`u` near the points of $`\Omega` and one point of $`\Omega` at a time,
so they restrict to subsets, glue over unions and depend only on the germs of $`u` at the points of
$`\Omega`. Replacing $`u` by $`-u` and $`F` by $`(x, r, P) \mapsto -F(x, -r, -P)` exchanges sub- and
supersolutions.

On a finite-dimensional space the predicates are pointwise conditions on the Fréchet super- and
subdifferentials (Crandall–Evans–Lions): $`u` is a subsolution exactly when $`F(x, u(x), p) \le 0`
for every $`x \in \Omega` and $`p \in D^+u(x)`. One direction tests with a $`C^1` function that
touches $`u` strictly from above ({name}`TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff`);
the other uses that $`D\varphi(x_0) \in D^+u(x_0)` whenever $`\varphi` is differentiable at $`x_0`
and $`u - \varphi` has a local maximum at $`x_0`. Consequently the test functions may be enlarged to
all functions differentiable at $`x_0`, or restricted to $`C^1` functions on $`V` that touch $`u` at
$`x_0` ($`\varphi x_0 = u x_0`) with a strict local maximum of $`u - \varphi`, without changing the
predicates. Every class of test functions between these two, such as $`C^1` functions on $`V` with a
local maximum, or functions $`C^1` at $`x_0` with a strict local maximum or with
$`\varphi x_0 = u x_0`, therefore gives the same predicates as well.

## Main definitions

* {forward}`TauCeti.IsViscositySubsolution` F Ω u, {forward}`TauCeti.IsViscositySupersolution` F Ω u
  and {forward}`TauCeti.IsViscositySolution` F Ω u: viscosity sub-, super- and solutions of
  $`F(x, u, Du) = 0` in $`\Omega`.

## Main statements

* {forward}`TauCeti.IsViscositySubsolution.mono`, {forward}`TauCeti.isViscositySubsolution_iUnion`
  and {forward}`TauCeti.IsViscositySubsolution.congr`, with their supersolution and solution
  counterparts: monotonicity and locality in $`\Omega`;
* {forward}`TauCeti.isViscositySupersolution_neg_iff`,
  {forward}`TauCeti.isViscositySubsolution_neg_iff` and
  {forward}`TauCeti.isViscositySolution_neg_iff`: sign duality;
* {forward}`TauCeti.isViscositySubsolution_iff_forall_mem_frechetSuperdifferential` and
  {forward}`TauCeti.isViscositySupersolution_iff_forall_mem_frechetSubdifferential`: the
  differential form (Crandall–Evans–Lions, Theorem 1.1);
* {forward}`TauCeti.isViscositySubsolution_iff_forall_differentiableAt` and
  {forward}`TauCeti.isViscositySubsolution_iff_forall_contDiff`, with their supersolution
  counterparts: the largest and the smallest of the equivalent classes of test functions.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit [69b65dd][PDEAtlas-69b65dd],
Apache-2.0): the files Basic.lean and Duality.lean in
[PDE/Hyperbolic/HamiltonJacobi/Viscosity](https://github.com/lean-dojo/PDEAtlas/tree/69b65dd/PDE/Hyperbolic/HamiltonJacobi/Viscosity).

## References

* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Theorem 1.1.
* L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS, 2010, §10.1.

[PDEAtlas-69b65dd]: https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *Viscosity subsolution* of $`F(x, u, Du) = 0` in {lean}`Ω`: whenever a test function $`\varphi`
of class $`C^1` at $`x_0 \in \Omega` touches {lean}`u` from above at $`x_0`, in the sense that
$`u - \varphi` has a local maximum at $`x_0`, then $`F(x_0, u(x_0), D\varphi(x_0)) \le 0`. No
regularity of {lean}`u` is part of the predicate. -/
structure IsViscositySubsolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    Prop where
  /-- The viscosity inequality $`F(x_0, u(x_0), D\varphi(x_0)) \le 0` for a test function {lean}`φ`
  of class $`C^1` at {lean}`x₀` touching {lean}`u` from above at {lean}`x₀`. -/
  le_zero ⦃x₀ : V⦄ (hx₀ : x₀ ∈ Ω) ⦃φ : V → ℝ⦄ (hφ : ContDiffAt ℝ 1 φ x₀)
    (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀) : F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0

/-- *Viscosity supersolution* of $`F(x, u, Du) = 0` in {lean}`Ω`: whenever a test function
$`\varphi` of class $`C^1` at $`x_0 \in \Omega` touches {lean}`u` from below at $`x_0`, in the sense
that $`u - \varphi` has a local minimum at $`x_0`, then $`0 \le F(x_0, u(x_0), D\varphi(x_0))`. No
regularity of {lean}`u` is part of the predicate. -/
structure IsViscositySupersolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    Prop where
  /-- The viscosity inequality $`0 \le F(x_0, u(x_0), D\varphi(x_0))` for a test function {lean}`φ`
  of class $`C^1` at {lean}`x₀` touching {lean}`u` from below at {lean}`x₀`. -/
  zero_le ⦃x₀ : V⦄ (hx₀ : x₀ ∈ Ω) ⦃φ : V → ℝ⦄ (hφ : ContDiffAt ℝ 1 φ x₀)
    (hmin : IsLocalMin (fun x ↦ u x - φ x) x₀) : 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀)

/-- *Viscosity solution* of $`F(x, u, Du) = 0` in {lean}`Ω`: both a viscosity subsolution and a
viscosity supersolution. -/
structure IsViscositySolution (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) : Prop
    extends IsViscositySubsolution F Ω u, IsViscositySupersolution F Ω u

variable {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω Ω' : Set V} {u v : V → ℝ}

/-! ### Monotonicity and locality in $`\Omega` -/

namespace IsViscositySubsolution

/-- A viscosity subsolution in {lean}`Ω` is a viscosity subsolution in every subset of {lean}`Ω`. -/
theorem mono (h : IsViscositySubsolution F Ω u) (hΩ' : Ω' ⊆ Ω) :
    IsViscositySubsolution F Ω' u :=
  ⟨fun _ hx₀ _ hφ hmax ↦ h.le_zero (hΩ' hx₀) hφ hmax⟩

/-- Being a viscosity subsolution in {lean}`Ω` only depends on the germs of {lean}`u` at the points
of {lean}`Ω`. -/
theorem congr (h : IsViscositySubsolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySubsolution F Ω v := by
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  rw [← (huv x₀ hx₀).eq_of_nhds]
  exact h.le_zero hx₀ hφ (hmax.congr ((huv x₀ hx₀).symm.sub EventuallyEq.rfl))

end IsViscositySubsolution

namespace IsViscositySupersolution

/-- A viscosity supersolution in {lean}`Ω` is a viscosity supersolution in every subset of
{lean}`Ω`. -/
theorem mono (h : IsViscositySupersolution F Ω u) (hΩ' : Ω' ⊆ Ω) :
    IsViscositySupersolution F Ω' u :=
  ⟨fun _ hx₀ _ hφ hmin ↦ h.zero_le (hΩ' hx₀) hφ hmin⟩

/-- Being a viscosity supersolution in {lean}`Ω` only depends on the germs of {lean}`u` at the
points of {lean}`Ω`. -/
theorem congr (h : IsViscositySupersolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySupersolution F Ω v := by
  refine ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩
  rw [← (huv x₀ hx₀).eq_of_nhds]
  exact h.zero_le hx₀ hφ (hmin.congr ((huv x₀ hx₀).symm.sub EventuallyEq.rfl))

end IsViscositySupersolution

namespace IsViscositySolution

/-- A viscosity solution in {lean}`Ω` is a viscosity solution in every subset of {lean}`Ω`. -/
theorem mono (h : IsViscositySolution F Ω u) (hΩ' : Ω' ⊆ Ω) : IsViscositySolution F Ω' u :=
  ⟨h.toIsViscositySubsolution.mono hΩ', h.toIsViscositySupersolution.mono hΩ'⟩

/-- Being a viscosity solution in {lean}`Ω` only depends on the germs of {lean}`u` at the points of
{lean}`Ω`. -/
theorem congr (h : IsViscositySolution F Ω u) (huv : ∀ x ∈ Ω, u =ᶠ[𝓝 x] v) :
    IsViscositySolution F Ω v :=
  ⟨h.toIsViscositySubsolution.congr huv, h.toIsViscositySupersolution.congr huv⟩

end IsViscositySolution

/-- *Locality*: {lean}`u` is a viscosity subsolution in a union of sets exactly when it is one in
each of them. -/
theorem isViscositySubsolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySubsolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySubsolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦ ⟨fun _ hx₀ _ hφ hmax ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
    exact (h i).le_zero hi hφ hmax⟩⟩

/-- *Locality*: {lean}`u` is a viscosity supersolution in a union of sets exactly when it is one in
each of them. -/
theorem isViscositySupersolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySupersolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySupersolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦ ⟨fun _ hx₀ _ hφ hmin ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
    exact (h i).zero_le hi hφ hmin⟩⟩

/-- *Locality*: {lean}`u` is a viscosity solution in a union of sets exactly when it is one in each
of them. -/
theorem isViscositySolution_iUnion {ι : Sort*} {s : ι → Set V} :
    IsViscositySolution F (⋃ i, s i) u ↔ ∀ i, IsViscositySolution F (s i) u :=
  ⟨fun h i ↦ h.mono (subset_iUnion s i), fun h ↦
    ⟨isViscositySubsolution_iUnion.2 fun i ↦ (h i).toIsViscositySubsolution,
      isViscositySupersolution_iUnion.2 fun i ↦ (h i).toIsViscositySupersolution⟩⟩

/-! ### Sign duality -/

/-- *Sign duality*: $`-u` is a viscosity supersolution of $`-F(x, -r, -P) = 0` in {lean}`Ω` exactly
when {lean}`u` is a viscosity subsolution of $`F = 0` in {lean}`Ω`. The test functions correspond
through $`\varphi \mapsto -\varphi`. -/
theorem isViscositySupersolution_neg_iff :
    IsViscositySupersolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySubsolution F Ω u := by
  refine ⟨fun h ↦ ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmin ↦ ?_⟩⟩
  · have := h.zero_le hx₀ hφ.neg (hmax.neg.congr (.of_forall fun x ↦ by ring))
    simp only [fderiv_fun_neg, neg_neg] at this
    linarith
  · have := h.le_zero hx₀ hφ.neg (hmin.neg.congr (.of_forall fun x ↦ by ring))
    rw [fderiv_fun_neg] at this
    simp only [neg_neg]
    linarith

/-- *Sign duality*: $`-u` is a viscosity subsolution of $`-F(x, -r, -P) = 0` in {lean}`Ω` exactly
when {lean}`u` is a viscosity supersolution of $`F = 0` in {lean}`Ω`. -/
theorem isViscositySubsolution_neg_iff :
    IsViscositySubsolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySupersolution F Ω u := by
  simpa using (isViscositySupersolution_neg_iff (F := fun x r P ↦ -F x (-r) (-P)) (Ω := Ω)
    (u := fun x ↦ -u x)).symm

/-- *Sign duality*: $`-u` is a viscosity solution of $`-F(x, -r, -P) = 0` in {lean}`Ω` exactly when
{lean}`u` is a viscosity solution of $`F = 0` in {lean}`Ω`. -/
theorem isViscositySolution_neg_iff :
    IsViscositySolution (fun x r P ↦ -F x (-r) (-P)) Ω (fun x ↦ -u x) ↔
      IsViscositySolution F Ω u :=
  ⟨fun h ↦ ⟨isViscositySupersolution_neg_iff.1 h.toIsViscositySupersolution,
      isViscositySubsolution_neg_iff.1 h.toIsViscositySubsolution⟩,
    fun h ↦ ⟨isViscositySubsolution_neg_iff.2 h.toIsViscositySupersolution,
      isViscositySupersolution_neg_iff.2 h.toIsViscositySubsolution⟩⟩

/-! ### The differential form and the classes of test functions -/

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- *Differential form of a viscosity subsolution* (Crandall–Evans–Lions, Theorem 1.1): on a
finite-dimensional space, {lean}`u` is a viscosity subsolution of $`F = 0` in {lean}`Ω` exactly when
$`F(x, u(x), p) \le 0` for every $`x \in \Omega` and every $`p` in the Fréchet superdifferential
$`D^+u(x)`. -/
theorem isViscositySubsolution_iff_forall_mem_frechetSuperdifferential
    (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, ∀ p ∈ frechetSuperdifferential u x, F x (u x) p ≤ 0 := by
  refine ⟨fun h x hx p hp ↦ ?_, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmax ↦ h x₀ hx₀ _
    (hmax.mem_frechetSuperdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt)⟩⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSuperdifferential_iff_exists_contDiff.1 hp
  exact h.le_zero hx hφ.contDiffAt (isLocalMax_sub_of_eventually_lt hφu hlt)

/-- *Differential form of a viscosity supersolution* (Crandall–Evans–Lions, Theorem 1.1): on a
finite-dimensional space, {lean}`u` is a viscosity supersolution of $`F = 0` in {lean}`Ω` exactly
when $`0 \le F(x, u(x), p)` for every $`x \in \Omega` and every $`p` in the Fréchet subdifferential
$`D^-u(x)`. -/
theorem isViscositySupersolution_iff_forall_mem_frechetSubdifferential
    (F : V → ℝ → (V →L[ℝ] ℝ) → ℝ) (Ω : Set V) (u : V → ℝ) :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, ∀ p ∈ frechetSubdifferential u x, 0 ≤ F x (u x) p := by
  refine ⟨fun h x hx p hp ↦ ?_, fun h ↦ ⟨fun x₀ hx₀ φ hφ hmin ↦ h x₀ hx₀ _
    (hmin.mem_frechetSubdifferential (hφ.differentiableAt one_ne_zero).hasFDerivAt)⟩⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSubdifferential_iff_exists_contDiff.1 hp
  exact h.zero_le hx hφ.contDiffAt (isLocalMin_sub_of_eventually_lt hφu hlt)

/-- *Test functions differentiable at the point*: on a finite-dimensional space, {lean}`u` is a
viscosity subsolution of $`F = 0` in {lean}`Ω` exactly when $`F(x_0, u(x_0), D\varphi(x_0)) \le 0`
for every $`x_0 \in \Omega` and every $`\varphi` that is differentiable at $`x_0` with a local
maximum of $`u - \varphi` at $`x_0`. -/
theorem isViscositySubsolution_iff_forall_differentiableAt :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, DifferentiableAt ℝ φ x₀ →
        IsLocalMax (fun x ↦ u x - φ x) x₀ → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 :=
  ⟨fun h _ hx₀ _ hφ hmax ↦
    (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).1 h _ hx₀ _
      (hmax.mem_frechetSuperdifferential hφ.hasFDerivAt),
    fun h ↦ ⟨fun _ hx₀ _ hφ hmax ↦ h hx₀ (hφ.differentiableAt one_ne_zero) hmax⟩⟩

/-- *Test functions differentiable at the point*: on a finite-dimensional space, {lean}`u` is a
viscosity supersolution of $`F = 0` in {lean}`Ω` exactly when $`0 \le F(x_0, u(x_0), D\varphi(x_0))`
for every $`x_0 \in \Omega` and every $`\varphi` that is differentiable at $`x_0` with a local
minimum of $`u - \varphi` at $`x_0`. -/
theorem isViscositySupersolution_iff_forall_differentiableAt :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, DifferentiableAt ℝ φ x₀ →
        IsLocalMin (fun x ↦ u x - φ x) x₀ → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) :=
  ⟨fun h _ hx₀ _ hφ hmin ↦
    (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).1 h _ hx₀ _
      (hmin.mem_frechetSubdifferential hφ.hasFDerivAt),
    fun h ↦ ⟨fun _ hx₀ _ hφ hmin ↦ h hx₀ (hφ.differentiableAt one_ne_zero) hmin⟩⟩

/-- *$`C^1` test functions with strict contact*: on a finite-dimensional space, {lean}`u` is a
viscosity subsolution of $`F = 0` in {lean}`Ω` exactly when $`F(x_0, u(x_0), D\varphi(x_0)) \le 0`
for every $`x_0 \in \Omega` and every $`\varphi` of class $`C^1` on {lean}`V` with
$`\varphi x_0 = u x_0` and $`u x < \varphi x` for $`x \ne x_0` near $`x_0`, that is, such that
$`u - \varphi` has a strict local maximum at $`x_0` with value $`0`. -/
theorem isViscositySubsolution_iff_forall_contDiff :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ 1 φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, u x < φ x) → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦
    h.le_zero hx₀ hφ.contDiffAt (isLocalMax_sub_of_eventually_lt hφu hlt), fun h ↦
    (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).2 fun x hx p hp ↦ ?_⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSuperdifferential_iff_exists_contDiff.1 hp
  exact h hx hφ hφu hlt

/-- *$`C^1` test functions with strict contact*: on a finite-dimensional space, {lean}`u` is a
viscosity supersolution of $`F = 0` in {lean}`Ω` exactly when $`0 \le F(x_0, u(x_0), D\varphi(x_0))`
for every $`x_0 \in \Omega` and every $`\varphi` of class $`C^1` on {lean}`V` with
$`\varphi x_0 = u x_0` and $`\varphi x < u x` for $`x \ne x_0` near $`x_0`, that is, such that
$`u - \varphi` has a strict local minimum at $`x_0` with value $`0`. -/
theorem isViscositySupersolution_iff_forall_contDiff :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ 1 φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, φ x < u x) → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦
    h.zero_le hx₀ hφ.contDiffAt (isLocalMin_sub_of_eventually_lt hφu hlt), fun h ↦
    (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).2 fun x hx p hp ↦ ?_⟩
  obtain ⟨φ, hφ, rfl, hφu, hlt⟩ := mem_frechetSubdifferential_iff_exists_contDiff.1 hp
  exact h hx hφ hφu hlt

end FiniteDimensional

end TauCeti
