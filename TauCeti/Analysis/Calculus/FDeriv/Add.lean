/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Algebra.Module.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentiability of sums and of linear families of functions

If each summand $`f i : E \to F` ($`i \in s`) is uniformly approximable on $`K \subseteq E` to
arbitrary accuracy by functions $`\mathbb{k}`-differentiable on $`\Omega \subseteq E`, then the
finite sum $`\sum_{i \in s} f(i)` is likewise uniformly approximable on $`K` by functions
$`\mathbb{k}`-differentiable on $`\Omega`
({forward}`TauCeti.exists_differentiableOn_norm_sum_sub_lt`).

For a linear family of functions $`P`, an $`R`-linear map from $`\Lambda` to $`E \to F`, moving the
parameter from $`p` to $`p + s \cdot q` subtracts $`s \cdot P q` from $`g - P(p)`
({forward}`LinearMap.sub_map_add_smul`), and so subtracts $`s \cdot d(P q)_x` from the differential
of $`g - P(p)` at $`x` ({forward}`LinearMap.fderiv_sub_map_add_smul`).

The derivative of a point $`u + \mu \cdot (u' - u)` of the segment between two differentiable maps
is the corresponding point of the segment between their derivatives
({forward}`TauCeti.fderiv_add_smul_sub_apply`).

The derivative of the composition $`y \mapsto f (c - y)` with a point reflection is $`-f'(c - y)`
({forward}`TauCeti.fderiv_comp_const_sub`).

Subtracting a constant does not change the derivative, as an equality of functions
({forward}`TauCeti.fderiv_sub_const_fun`).

The determinant of $`1 - Dg_y` is $`(-1)^{\dim E}` times the Jacobian determinant at $`y` of the
displacement $`z \mapsto g z - z`, whose zeros are the fixed points of $`g`
({forward}`TauCeti.det_one_sub_fderiv_eq_neg_one_pow_mul`).

If $`f(x + a) = f(x) + b` for every $`x`, then the derivative of $`f` is invariant under the
translation by $`a` ({forward}`TauCeti.fderiv_add_eq_of_forall_add_eq_add`).

The affine map $`z \mapsto w + A (z - c)` given by a continuous linear map $`A` has derivative $`A`
everywhere ({forward}`ContinuousLinearMap.hasFDerivAt_const_add_comp_sub`).
-/

public section

namespace TauCeti

/-- If each function $`f i : E \to F` ($`i \in s`) is uniformly approximable on {lean}`K` by
functions {lean}`𝕜`-differentiable on {lean}`Ω`, then the finite sum {lean}`∑ i ∈ s, f i` is
uniformly approximable on {lean}`K` by a function {lean}`𝕜`-differentiable on {lean}`Ω`. -/
theorem exists_differentiableOn_norm_sum_sub_lt {𝕜 E F ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {Ω K : Set E} (s : Finset ι) {f : ι → E → F} {ε : ℝ} (hε : 0 < ε)
    (happrox : ∀ i ∈ s, ∀ δ > 0, ∃ g : E → F, DifferentiableOn 𝕜 g Ω ∧
      ∀ z ∈ K, ‖f i z - g z‖ < δ) :
    ∃ g : E → F, DifferentiableOn 𝕜 g Ω ∧ ∀ z ∈ K, ‖(∑ i ∈ s, f i z) - g z‖ < ε := by
  classical
  have hpos : 0 < (s.card : ℝ) + 1 := Nat.cast_add_one_pos s.card
  have hδ : 0 < ε / ((s.card : ℝ) + 1) := div_pos hε hpos
  have hall : ∀ i : ι, ∃ g : E → F, DifferentiableOn 𝕜 g Ω ∧
      (i ∈ s → ∀ z ∈ K, ‖f i z - g z‖ < ε / ((s.card : ℝ) + 1)) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨g, hg, hb⟩ := happrox i hi _ hδ
      exact ⟨g, hg, fun _ => hb⟩
    · exact ⟨0, differentiableOn_const 0, fun h => False.elim (hi h)⟩
  choose g hg hbound using hall
  refine ⟨fun z => ∑ i ∈ s, g i z, DifferentiableOn.fun_sum fun i _ => hg i, fun z hz => ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (norm_sum_le s _) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => (hbound i hi z hz).le) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_left_comm]
  exact mul_lt_of_lt_one_right hε ((div_lt_one hpos).mpr (lt_add_one (s.card : ℝ)))

/-- The derivative at {lean}`z` of a point $`u + \mu \cdot (u' - u)` of the segment between two maps
differentiable at {lean}`z`. -/
theorem fderiv_add_smul_sub_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u u' : E → F} {z : E} (hu : DifferentiableAt 𝕜 u z) (hu' : DifferentiableAt 𝕜 u' z) (μ : 𝕜)
    (v : E) :
    fderiv 𝕜 (u + μ • (u' - u)) z v = fderiv 𝕜 u z v + μ • (fderiv 𝕜 u' z v - fderiv 𝕜 u z v) := by
  rw [(hu.hasFDerivAt.add ((hu'.hasFDerivAt.sub hu.hasFDerivAt).const_smul μ)).fderiv]
  simp

/-- The derivative of $`y \mapsto f (c - y)`, the composition with the point reflection
$`y \mapsto c - y`, is $`-f'(c - y)`; no differentiability hypothesis is needed. -/
theorem fderiv_comp_const_sub {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (c y : E) : fderiv 𝕜 (fun y ↦ f (c - y)) y = -fderiv 𝕜 f (c - y) := by
  have h := (ContinuousLinearEquiv.neg 𝕜 (M := E)).comp_right_fderiv (f := (f <| c + ·)) (x := y)
  ext v
  simpa [Function.comp_def, sub_eq_add_neg, fderiv_comp_add_left] using congr($h v)

/-- Subtracting a constant does not change the derivative: the function form of
{name}`fderiv_sub_const`, as
{name (scope := "Mathlib.Analysis.Calculus.Deriv.Add")}`deriv_sub_const_fun` is for
{name (scope := "Mathlib.Analysis.Calculus.Deriv.Basic")}`deriv`. -/
@[simp]
theorem fderiv_sub_const_fun {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (c : F) : fderiv 𝕜 (f · - c) = fderiv 𝕜 f :=
  funext fun _ ↦ fderiv_sub_const c

/-- The determinant of $`1 - Dg_y` is $`(-1)^{\dim E}` times the Jacobian determinant at {lean}`y`
of the displacement $`z \mapsto g z - z`. -/
theorem det_one_sub_fderiv_eq_neg_one_pow_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : E → E} {y : E} (hg : DifferentiableAt 𝕜 g y) :
    (1 - fderiv 𝕜 g y).det =
      (-1) ^ Module.finrank 𝕜 E * LinearMap.det (fderiv 𝕜 (fun z ↦ g z - z) y : E →ₗ[𝕜] E) := by
  rw [fderiv_fun_sub hg differentiableAt_fun_id, fderiv_fun_id, ← LinearMap.det_smul,
    ContinuousLinearMap.det]
  congr 1
  ext z
  simp

/-- If translating the argument of {lean}`f` by {lean}`a` translates its value by {lean}`b`, then
the derivative of {lean}`f` is invariant under the translation by {lean}`a`; no differentiability
hypothesis is needed. -/
theorem fderiv_add_eq_of_forall_add_eq_add {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {a : E} {b : F} (hf : ∀ x, f (x + a) = f x + b) (x : E) :
    fderiv 𝕜 f (x + a) = fderiv 𝕜 f x := by
  have h := congrArg (fun F ↦ fderiv 𝕜 F x) (funext hf : (fun y ↦ f (y + a)) = _)
  simpa only [fderiv_comp_add_right, fderiv_add_const] using h

end TauCeti

namespace ContinuousLinearMap

/-- The affine map $`z \mapsto w + A (z - c)` has derivative {lean}`A` everywhere. -/
theorem hasFDerivAt_const_add_comp_sub {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (w : F) (c x : E) : HasFDerivAt (fun z ↦ w + A (z - c)) A x :=
  (hasFDerivAt_const_add_iff w).2 ((hasFDerivAt_comp_sub c).2 A.hasFDerivAt)

end ContinuousLinearMap

namespace LinearMap

/-- Moving the parameter of a linear family of functions {lean}`P` from {lean}`p` to
$`p + s \cdot q` subtracts {lean}`s • P q` from {lean}`g - P p`. -/
theorem sub_map_add_smul {R Λ E F : Type*} [Semiring R] [AddCommMonoid Λ] [Module R Λ]
    [AddCommGroup F] [Module R F] (P : Λ →ₗ[R] E → F) (g : E → F) (p q : Λ) (s : R) :
    (fun y ↦ g y - P (p + s • q) y) = (fun y ↦ g y - P p y) - s • P q := by
  ext y
  simp [sub_add_eq_sub_sub]

/-- Moving the parameter of a linear family of functions {lean}`P` from {lean}`p` to
$`p + s \cdot q` subtracts $`s \cdot d(P q)_x` from the differential at {lean}`x` of
{lean}`g - P p`. -/
theorem fderiv_sub_map_add_smul {𝕜 Λ E F : Type*} [NontriviallyNormedField 𝕜] [AddCommMonoid Λ]
    [Module 𝕜 Λ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (P : Λ →ₗ[𝕜] E → F) {g : E → F} {p q : Λ} {x : E}
    (hg : DifferentiableAt 𝕜 (fun y ↦ g y - P p y) x) (hq : DifferentiableAt 𝕜 (P q) x) (s : 𝕜) :
    fderiv 𝕜 (fun y ↦ g y - P (p + s • q) y) x =
      fderiv 𝕜 (fun y ↦ g y - P p y) x - s • fderiv 𝕜 (P q) x := by
  rw [P.sub_map_add_smul g p q s, fderiv_sub hg (hq.const_smul s), fderiv_const_smul hq]

end LinearMap
