/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated derivatives of iterated derivatives

The $`i`-th iterated derivative of the $`m`-th iterated derivative of a function has the same norm
as its $`(i + m)`-th iterated derivative. This extends Mathlib's {name}`norm_iteratedFDeriv_fderiv`,
the case $`m = 1`, and lets bounds on all iterated derivatives of a function transfer to its
iterated derivative fields. The first iterated derivative, uncurried, is the Fréchet derivative
({forward}`TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one`, with the function-level form
{forward}`TauCeti.fderiv_eq_continuousMultilinearCurryFin1_comp`), the $`(n + 1)`-st iterated
derivative is the $`n`-th iterated derivative of the Fréchet derivative, curried on the right
({forward}`TauCeti.iteratedFDeriv_succ_eq_comp_right'`), while evaluating the third iterated
derivative on three directions gives the three-times curried Fréchet derivative
({forward}`TauCeti.iteratedFDeriv_three_apply`). Differentiating an iterated derivative evaluated on
fixed directions gives the next iterated derivative
({forward}`TauCeti.fderiv_iteratedFDeriv_apply`); such an evaluated iterated derivative is
continuous for a $`C^n` map ({forward}`ContDiff.continuous_iteratedFDeriv_apply`) and compactly
supported for a compactly supported map ({forward}`HasCompactSupport.iteratedFDeriv_apply`). The
file also supplies the two-variable currying isometry used to identify continuous multilinear second
derivatives with curried bilinear maps, with the left currying of the one- and two-variable inverse
curryings ({forward}`TauCeti.curryLeft_continuousMultilinearCurryFin1_symm`,
{forward}`TauCeti.curryLeft_continuousMultilinearCurryFin2_symm`), and the corresponding exact
comparisons of norms ({forward}`TauCeti.norm_fderiv_fderiv`) and of differences of second
derivatives, the latter of which transfers Hölder bounds between the two forms of the second
derivative ({forward}`TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two`). The same holds
for the second iterated derivative of the $`k`-th iterated derivative and the $`(k + 2)`-th iterated
derivative ({forward}`TauCeti.holderOnWith_iteratedFDeriv_two_iteratedFDeriv_iff`). Where a function
$`\zeta` equals one on a neighbourhood of a point, every iterated derivative of $`\zeta \cdot u`
there is that of $`u` ({forward}`Filter.EventuallyEq.iteratedFDeriv_mul_eq`), so Hölder bounds for
the iterated derivatives of $`\zeta \cdot u` pass to $`u` where $`\zeta` is one nearby
({forward}`TauCeti.holderOnWith_iteratedFDeriv_inter_of_mul_of_subset_interior`), and at a point of
which $`s` is a neighbourhood every iterated derivative of $`\mathbf{1}_s g` is that of $`g`
({forward}`TauCeti.iteratedFDeriv_indicator_of_mem_nhds`). If $`f(y) = 0` whenever $`b(y)` lies
outside a closed set, for a continuous $`b`, then so does every iterated derivative of $`f`
({forward}`Continuous.iteratedFDeriv_eq_zero_of_forall_notMem`). If a translate $`g (\cdot + c)`
agrees near $`x` with $`T \circ f` for a continuous linear equivalence $`T`, the iterated
derivatives of $`g` at $`x + c` are those of $`f` at $`x` followed by $`T`, without
differentiability assumptions
({forward}`ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually`). Hölder bounds for iterated
derivatives agree for maps equal on an open set
({forward}`HolderOnWith.iteratedFDeriv_congr_of_isOpen`). Bounded derivatives up to a finite order
have a common bound ({forward}`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_exists`, and
for derivatives of positive order
{forward}`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_forall_one_le`), and such a common bound
is nonnegative and bounds the function itself
({forward}`TauCeti.nonneg_and_norm_le_of_norm_iteratedFDeriv_le`). At a point where a function has
norm at most $`C` and its derivatives of orders $`1` to $`n` are at most $`B`, all its derivatives
of order at most $`n` are at most $`\max(B, C)`
({forward}`TauCeti.norm_iteratedFDeriv_le_max_of_norm_le`). Adding a constant to a function does not
change its iterated derivatives of positive order
({forward}`TauCeti.iteratedFDeriv_succ_add_const`), nor, at any order, the distance between the
iterated derivatives of two functions shifted by the same constant
({forward}`TauCeti.dist_iteratedFDeriv_add_const`). The iterated derivatives of a scalar multiple
are the scalar multiples of the iterated derivatives, without differentiability assumptions
({forward}`TauCeti.iteratedFDeriv_fun_const_smul_apply`). The iterated derivatives of a constant
$`c` have norm at most $`\|c\|` ({forward}`TauCeti.norm_iteratedFDeriv_const_le`), and those of
positive order of the identity have norm at most one
({forward}`TauCeti.norm_iteratedFDeriv_id_le_one`), as have those of right translations
({forward}`TauCeti.norm_iteratedFDeriv_addRight_le`). The iterated derivatives of positive order of
a continuous linear map $`L` are constant ({forward}`ContinuousLinearMap.iteratedFDeriv_succ_eq`),
so adding $`L` to a differentiable function adds them to its derivatives of positive order
({forward}`ContinuousLinearMap.iteratedFDeriv_succ_add_apply`) and does not change their Hölder
constants ({forward}`ContinuousLinearMap.holderOnWith_iteratedFDeriv_succ_add_left_iff`). For $`f`
of class $`C^n` and $`m < n`, the derivative of $`D^m f` is $`D^{m + 1} f`, curried on the left
({forward}`ContDiff.hasFDerivAt_iteratedFDeriv`). The derivative of $`(D^j g) \circ f` is the
bilinear expression $`(D^{j+1} g \circ f) \circ Df` ({forward}`TauCeti.fderiv_iteratedFDeriv_comp`),
and the derivatives of $`(D^0 g) \circ f` have the same norms as those of $`g \circ f`
({forward}`TauCeti.norm_iteratedFDeriv_iteratedFDeriv_zero_comp`). Along a filter, the zeroth
derivative of $`f` is $`O(\rho)` exactly when $`f` is
({forward}`TauCeti.isBigO_iteratedFDeriv_zero_iff`), and where $`Df` agrees locally with a map $`g`
whose $`n`-th derivative is $`O(\rho)`, the $`(n + 1)`-th derivative of $`f` is $`O(\rho)`
({forward}`TauCeti.isBigO_iteratedFDeriv_succ_of_eventuallyEq`); for power bounds the order goes up
by one ({forward}`TauCeti.isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq`). Derivatives within
$`s \cap u`, for an open set $`u` on which $`s` agrees with a subset $`t`, are derivatives within
$`t` at points of $`u` ({forward}`TauCeti.iteratedFDerivWithin_inter_open_of_subset`).
-/

public section

open scoped NNReal Topology

namespace TauCeti

/-- A Hölder bound for an iterated derivative only depends on the function on the open set
where the bound is imposed. -/
theorem _root_.HolderOnWith.iteratedFDeriv_congr_of_isOpen
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {s : Set E} {K α : ℝ≥0} {k : ℕ}
    (hf : HolderOnWith K α (iteratedFDeriv 𝕜 k f) s) (hs : IsOpen s) (hfg : Set.EqOn f g s) :
    HolderOnWith K α (iteratedFDeriv 𝕜 k g) s :=
  hf.congr fun x hx ↦ by
    have h : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hs.mem_nhds hx) fun _ hy ↦ hfg hy
    exact (h.iteratedFDeriv 𝕜 k).eq_of_nhds

section CurryFin2

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The currying linear isometry from continuous multilinear maps on {lean}`Fin 2` to
continuous bilinear maps in curried form. -/
noncomputable def continuousMultilinearCurryFin2 :
    (E [×2]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E →L[𝕜] F :=
  (continuousMultilinearCurryRightEquiv' 𝕜 1 E F).trans
    (continuousMultilinearCurryFin1 𝕜 E (E →L[𝕜] F))

/-- The currying isometry evaluates a multilinear map on its two arguments in order. -/
@[simp]
theorem continuousMultilinearCurryFin2_apply (f : E [×2]→L[𝕜] F) (x y : E) :
    continuousMultilinearCurryFin2 𝕜 E F f x y = f ![x, y] := by
  simp [continuousMultilinearCurryFin2]

/-- The inverse currying isometry evaluates its arguments in their original order. -/
@[simp]
theorem continuousMultilinearCurryFin2_symm_apply
    (g : E →L[𝕜] E →L[𝕜] F) (m : Fin 2 → E) :
    (continuousMultilinearCurryFin2 𝕜 E F).symm g m = g (m 0) (m 1) := by
  simp [continuousMultilinearCurryFin2, Fin.init]

variable {𝕜 E F} in
/-- Left currying the $`1`-multilinear map of a continuous linear map {lean}`L` gives back
{lean}`L`, with its values read as $`0`-multilinear maps. -/
theorem curryLeft_continuousMultilinearCurryFin1_symm (L : E →L[𝕜] F) :
    ((continuousMultilinearCurryFin1 𝕜 E F).symm L).curryLeft =
      (continuousMultilinearCurryFin0 𝕜 E F).symm.toLinearIsometry.toContinuousLinearMap.comp L :=
  ContinuousLinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun w ↦ by simp

variable {𝕜 E F} in
/-- Left currying the $`2`-multilinear map of a curried bilinear map {lean}`B` gives back {lean}`B`,
with its values read as $`1`-multilinear maps. -/
theorem curryLeft_continuousMultilinearCurryFin2_symm (B : E →L[𝕜] E →L[𝕜] F) :
    ((continuousMultilinearCurryFin2 𝕜 E F).symm B).curryLeft =
      (continuousMultilinearCurryFin1 𝕜 E F).symm.toLinearIsometry.toContinuousLinearMap.comp B :=
  ContinuousLinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun w ↦ by simp

end CurryFin2

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The first iterated derivative, uncurried, is the Fréchet derivative. -/
@[simp]
theorem continuousMultilinearCurryFin1_iteratedFDeriv_one (f : E → F) (x : E) :
    continuousMultilinearCurryFin1 𝕜 E F (iteratedFDeriv 𝕜 1 f x) = fderiv 𝕜 f x := by
  ext v
  simp [iteratedFDeriv_one_apply]

/-- The Fréchet derivative is the first iterated derivative, curried, including at points where
these derivatives are junk-valued. -/
theorem fderiv_eq_continuousMultilinearCurryFin1_comp (f : E → F) :
    fderiv 𝕜 f = continuousMultilinearCurryFin1 𝕜 E F ∘ iteratedFDeriv 𝕜 1 f :=
  funext fun x ↦ (continuousMultilinearCurryFin1_iteratedFDeriv_one f x).symm

/-- The $`(n + 1)`-st iterated derivative of {lean}`f` is the {lean}`n`-th iterated derivative of
$`Df` with its last variable joined to the others: the function-level form of Mathlib's pointwise
{name}`iteratedFDeriv_succ_eq_comp_right`, including at points where these derivatives are
junk-valued. -/
theorem iteratedFDeriv_succ_eq_comp_right' (f : E → F) {n : ℕ} :
    iteratedFDeriv 𝕜 (n + 1) f = (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm ∘
      iteratedFDeriv 𝕜 n (fderiv 𝕜 f) :=
  funext fun _ ↦ iteratedFDeriv_succ_eq_comp_right

/-- Currying the second iterated derivative gives the Fréchet derivative of the first
Fréchet derivative, including at points where these derivatives are junk-valued. -/
theorem continuousMultilinearCurryFin2_iteratedFDeriv_two (f : E → F) (x : E) :
    continuousMultilinearCurryFin2 𝕜 E F (iteratedFDeriv 𝕜 2 f x) =
      fderiv 𝕜 (fderiv 𝕜 f) x := by
  ext v w
  simp only [continuousMultilinearCurryFin2_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Evaluating the third iterated derivative on three directions gives the three-times curried
Fréchet derivative, including at points where these derivatives are junk-valued. -/
theorem iteratedFDeriv_three_apply (f : E → F) (x : E) (m : Fin 3 → E) :
    iteratedFDeriv 𝕜 3 f x m = fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) x (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
  rfl

/-- The curried second derivative and the multilinear second derivative have exactly the same
norm, without differentiability assumptions. -/
theorem norm_fderiv_fderiv (f : E → F) (x : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ = ‖iteratedFDeriv 𝕜 2 f x‖ := by
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]

/-- Differences of curried second derivatives and multilinear second derivatives have
exactly the same norm, without differentiability assumptions. -/
theorem norm_fderiv_fderiv_sub (f : E → F) (x y : E) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) x - fderiv 𝕜 (fderiv 𝕜 f) y‖ =
      ‖iteratedFDeriv 𝕜 2 f x - iteratedFDeriv 𝕜 2 f y‖ := by
  rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    ← continuousMultilinearCurryFin2_iteratedFDeriv_two f y, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map]

/-- The curried second Fréchet derivative is {lean}`r`-Hölder with constant {lean}`C` on a set
exactly when the second iterated derivative is, without differentiability assumptions: the two
differ by the currying isometry. -/
theorem holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two {C r : ℝ≥0} {s : Set E} (f : E → F) :
    HolderOnWith C r (fderiv 𝕜 (fderiv 𝕜 f)) s ↔ HolderOnWith C r (iteratedFDeriv 𝕜 2 f) s := by
  simp only [HolderOnWith, ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
    LinearIsometryEquiv.edist_map]

/-- Differences of the second iterated derivative of the {lean}`k`-th iterated derivative of
{lean}`f` have the same norm as differences of the $`(k + 2)`-th iterated derivative of {lean}`f`,
without differentiability assumptions: the two differ by a pair of currying isometries. -/
theorem norm_iteratedFDeriv_two_iteratedFDeriv_sub (f : E → F) (k : ℕ) (x y : E) :
    ‖iteratedFDeriv 𝕜 2 (iteratedFDeriv 𝕜 k f) x - iteratedFDeriv 𝕜 2 (iteratedFDeriv 𝕜 k f) y‖ =
      ‖iteratedFDeriv 𝕜 (k + 2) f x - iteratedFDeriv 𝕜 (k + 2) f y‖ := by
  -- The spaces are given explicitly: unifying them against the instances carried by the currying
  -- isometries otherwise fails.
  set e₁ : (E [×k + 1]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E [×k]→L[𝕜] F :=
    continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => E) F
  set e₂ : (E [×k + 2]→L[𝕜] F) ≃ₗᵢ[𝕜] E →L[𝕜] E [×k + 1]→L[𝕜] F :=
    continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 2) => E) F
  have h₁ : fderiv 𝕜 (iteratedFDeriv 𝕜 k f) = e₁ ∘ iteratedFDeriv 𝕜 (k + 1) f := by
    funext z
    simp [iteratedFDeriv_succ_eq_comp_left, e₁]
  have h₂ (z : E) :
      fderiv 𝕜 (iteratedFDeriv 𝕜 (k + 1) f) z = e₂ (iteratedFDeriv 𝕜 (k + 2) f z) := by
    simp [iteratedFDeriv_succ_eq_comp_left (n := k + 1), e₂]
  have h₃ (z : E) : fderiv 𝕜 (e₁ ∘ iteratedFDeriv 𝕜 (k + 1) f) z =
      e₁.toLinearIsometry.toContinuousLinearMap.comp (fderiv 𝕜 (iteratedFDeriv 𝕜 (k + 1) f) z) :=
    LinearIsometryEquiv.comp_fderiv (𝕜 := 𝕜) (E := E [×k + 1]→L[𝕜] F)
      (F := E →L[𝕜] E [×k]→L[𝕜] F) (G := E) (iso := e₁) (f := iteratedFDeriv 𝕜 (k + 1) f) (x := z)
  rw [← norm_fderiv_fderiv_sub, h₁, h₃, h₃, h₂, h₂, ← ContinuousLinearMap.comp_sub,
    ← LinearIsometryEquiv.map_sub]
  refine (ContinuousLinearMap.opNorm_ext _
    (e₂ (iteratedFDeriv 𝕜 (k + 2) f x - iteratedFDeriv 𝕜 (k + 2) f y)) fun v =>
      e₁.norm_map _).trans ?_
  exact e₂.norm_map _

/-- The second iterated derivative of the {lean}`k`-th iterated derivative of {lean}`f` is
{lean}`r`-Hölder with constant {lean}`C` on a set exactly when the $`(k + 2)`-th iterated derivative
of {lean}`f` is. -/
theorem holderOnWith_iteratedFDeriv_two_iteratedFDeriv_iff {C r : ℝ≥0} {s : Set E} (f : E → F)
    (k : ℕ) :
    HolderOnWith C r (iteratedFDeriv 𝕜 2 (iteratedFDeriv 𝕜 k f)) s ↔
      HolderOnWith C r (iteratedFDeriv 𝕜 (k + 2) f) s := by
  simp only [HolderOnWith, edist_dist, dist_eq_norm, norm_iteratedFDeriv_two_iteratedFDeriv_sub]

/-- The {lean}`i`-th iterated derivative of the {lean}`m`-th iterated derivative of {lean}`f` has
the same norm as the $`(i + m)`-th iterated derivative of {lean}`f`. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (i m : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 i (iteratedFDeriv 𝕜 m f) x‖ = ‖iteratedFDeriv 𝕜 (i + m) f x‖ := by
  induction m generalizing i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      Nat.add_zero]
  | succ m ih =>
    -- Peel off the first derivative: `D^(m+1) f = e ∘ D (D^m f)` for a currying isometry `e`.
    have h : iteratedFDeriv 𝕜 (m + 1) f =
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm ∘
          fderiv 𝕜 (iteratedFDeriv 𝕜 m f) :=
      iteratedFDeriv_succ_eq_comp_left
    -- The spaces are given explicitly: unifying them against the instances carried by `e`
    -- otherwise fails.
    have he := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := 𝕜) (E := E)
      (F := E →L[𝕜] E [×m]→L[𝕜] F) (G := E [×m + 1]→L[𝕜] F)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm
      (fderiv 𝕜 (iteratedFDeriv 𝕜 m f)) x i
    rw [← h] at he
    rw [he, norm_iteratedFDeriv_fderiv, ih, Nat.add_right_comm, Nat.add_assoc]

/-- Where the {lean}`n`-th iterated derivative of {lean}`f` is differentiable, the derivative in the
direction {lean}`v` of that iterated derivative evaluated on fixed directions {lean}`m` is the next
iterated derivative evaluated on {lean}`v` followed by {lean}`m`. -/
theorem fderiv_iteratedFDeriv_apply {f : E → F} {n : ℕ} {x : E}
    (hf : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 n f) x) (m : Fin n → E) (v : E) :
    fderiv 𝕜 (fun y ↦ iteratedFDeriv 𝕜 n f y m) x v =
      iteratedFDeriv 𝕜 (n + 1) f x (Fin.cons v m) := by
  rw [fderiv_continuousMultilinear_apply_const_apply hf, iteratedFDeriv_succ_apply_left]
  simp

/-- For a $`C^n` map {lean}`f` and $`m \le n`, the {lean}`m`-th iterated derivative evaluated on
fixed directions {lean}`v` is continuous. -/
theorem _root_.ContDiff.continuous_iteratedFDeriv_apply {n : WithTop ℕ∞} {m : ℕ} {f : E → F}
    (hm : m ≤ n) (hf : ContDiff 𝕜 n f) (v : Fin m → E) :
    Continuous fun x ↦ iteratedFDeriv 𝕜 m f x v :=
  (continuous_eval_const v).comp (hf.continuous_iteratedFDeriv hm)

/-- The iterated derivative of a compactly supported function, evaluated on fixed directions
{lean}`v`, is compactly supported. -/
protected theorem _root_.HasCompactSupport.iteratedFDeriv_apply {f : E → F}
    (hf : HasCompactSupport f) {n : ℕ} (v : Fin n → E) :
    HasCompactSupport fun x ↦ iteratedFDeriv 𝕜 n f x v :=
  (hf.iteratedFDeriv (𝕜 := 𝕜) n).mono fun x hx h0 ↦ hx (by simp [h0])

/-- Adding a constant to a function does not change its iterated derivatives of positive order. No
differentiability is needed, since the derivative of $`f + c` is that of {lean}`f` everywhere. -/
theorem iteratedFDeriv_succ_add_const (f : E → F) (c : F) (n : ℕ) :
    iteratedFDeriv 𝕜 (n + 1) (fun x ↦ f x + c) = iteratedFDeriv 𝕜 (n + 1) f := by
  funext x
  simp only [iteratedFDeriv_succ_eq_comp_right, fderiv_add_const]

/-- Adding the same constant to two functions leaves the distance between their iterated
derivatives unchanged, at every order: at order zero the constants cancel, and at positive order
they do not change the derivatives ({name}`TauCeti.iteratedFDeriv_succ_add_const`). -/
theorem dist_iteratedFDeriv_add_const (n : ℕ) (f g : E → F) (c : F) (x : E) :
    dist (iteratedFDeriv 𝕜 n (fun y ↦ f y + c) x) (iteratedFDeriv 𝕜 n (fun y ↦ g y + c) x) =
      dist (iteratedFDeriv 𝕜 n f x) (iteratedFDeriv 𝕜 n g x) := by
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map,
      dist_add_right]
  · rw [iteratedFDeriv_succ_add_const, iteratedFDeriv_succ_add_const]

/-- Multiplying a function by a scalar multiplies every iterated derivative by that scalar.
Unlike Mathlib's {name}`iteratedFDeriv_const_smul_apply'`, no differentiability is needed. -/
theorem iteratedFDeriv_fun_const_smul_apply (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun y ↦ a • f y) x = a • iteratedFDeriv 𝕜 i f x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : F ≃L[𝕜] F)
      |>.iteratedFDeriv_comp_left (f := f) (x := x) (i := i)
    ext v
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h

/-- Negating a function does not change the norms of its iterated derivatives. -/
@[simp]
theorem norm_iteratedFDeriv_fun_neg (f : E → F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ -f y) x‖ = ‖iteratedFDeriv 𝕜 n f x‖ := by
  rw [← Pi.neg_def, iteratedFDeriv_neg_apply, norm_neg]

/-- The iterated derivatives of a constant function {lean}`c` have norm at most $`\|c\|`. -/
theorem norm_iteratedFDeriv_const_le (n : ℕ) (c : F) (x : E) :
    ‖iteratedFDeriv 𝕜 n (fun _ : E ↦ c) x‖ ≤ ‖c‖ := by
  rcases n with _ | n
  · simp
  · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- The iterated derivatives of positive order of the identity have norm at most one. -/
theorem norm_iteratedFDeriv_id_le_one {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv 𝕜 n (id : E → E) x‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hD : fderiv 𝕜 (id : E → E) = fun _ ↦ ContinuousLinearMap.id 𝕜 E := funext fun _ ↦ fderiv_id
  rw [← norm_iteratedFDeriv_fderiv, hD]
  rcases n with _ | n
  · simpa using ContinuousLinearMap.norm_id_le
  · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

/-- Right translation {lean}`Equiv.addRight a` has iterated derivatives of every positive order of
norm at most one. -/
theorem norm_iteratedFDeriv_addRight_le (a : E) {n : ℕ} (hn : 1 ≤ n) (x : E) :
    ‖iteratedFDeriv 𝕜 n (Equiv.addRight a) x‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfn : (Equiv.addRight a : E → E) = fun y ↦ (id : E → E) y + a := rfl
  rw [hfn, iteratedFDeriv_succ_add_const]
  exact norm_iteratedFDeriv_id_le_one (by omega) x

/-- The iterated derivatives of positive order of a continuous linear map are constant. -/
theorem _root_.ContinuousLinearMap.iteratedFDeriv_succ_eq (L : E →L[𝕜] F) (n : ℕ) (x y : E) :
    iteratedFDeriv 𝕜 (n + 1) L x = iteratedFDeriv 𝕜 (n + 1) L y := by
  have hL : fderiv 𝕜 L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    Function.comp_apply, hL]
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  · rw [iteratedFDeriv_succ_const, Pi.zero_apply, Pi.zero_apply]

/-- Where {lean}`f` is differentiable near {lean}`x`, the iterated derivatives of positive order of
$`y \mapsto L y + f y`, for a continuous linear map {lean}`L`, are those of {lean}`L` plus those of
{lean}`f`. No higher differentiability of {lean}`f` is needed, since $`D(L + f) = L + Df` near
{lean}`x` and {lean}`L` is constant. -/
theorem _root_.ContinuousLinearMap.iteratedFDeriv_succ_add_apply (L : E →L[𝕜] F) {f : E → F}
    {x : E} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) (n : ℕ) :
    iteratedFDeriv 𝕜 (n + 1) (fun y ↦ L y + f y) x =
      iteratedFDeriv 𝕜 (n + 1) L x + iteratedFDeriv 𝕜 (n + 1) f x := by
  have hD : fderiv 𝕜 (fun y ↦ L y + f y) =ᶠ[𝓝 x] fun y ↦ fderiv 𝕜 f y + L :=
    hf.mono fun y hy ↦ by rw [fderiv_fun_add L.differentiableAt hy, L.fderiv, add_comm]
  have hL : fderiv 𝕜 L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    (hD.iteratedFDeriv 𝕜 n).eq_of_nhds, hL]
  rcases n with _ | n
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, map_add, add_comm]
  · rw [iteratedFDeriv_succ_add_const, iteratedFDeriv_succ_const, Pi.zero_apply,
      LinearIsometryEquiv.map_zero, zero_add]

/-- Adding a continuous linear map {lean}`L` to a function {lean}`f` that is differentiable near
every point of {lean}`s` does not change the Hölder constants on {lean}`s` of its derivatives of
positive order. -/
theorem _root_.ContinuousLinearMap.holderOnWith_iteratedFDeriv_succ_add_left_iff {n : ℕ}
    (L : E →L[𝕜] F) {f : E → F} {C r : ℝ≥0} {s : Set E}
    (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y) :
    HolderOnWith C r (iteratedFDeriv 𝕜 (n + 1) (fun y ↦ L y + f y)) s ↔
      HolderOnWith C r (iteratedFDeriv 𝕜 (n + 1) f) s := by
  unfold HolderOnWith
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [L.iteratedFDeriv_succ_add_apply (hf x hx), L.iteratedFDeriv_succ_add_apply (hf y hy),
    L.iteratedFDeriv_succ_eq n y x, edist_add_left]

/-- Bounded derivatives up to order {lean}`N` have a common bound. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_exists {f : E → F} {N : ℕ}
    (hbd : ∀ n ≤ N, ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ G, ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ G := by
  choose C hC using fun n ↦ (em (n ≤ N)).elim (fun hn ↦ (hbd n hn).imp fun _ h _ ↦ h)
    fun hn ↦ ⟨0, fun h ↦ absurd h hn⟩
  exact ⟨∑ n ∈ Finset.range (N + 1), max (C n) 0, fun n hn x ↦ (hC n hn x).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (by omega))))⟩

/-- Bounded derivatives of orders $`1` to $`N + 1` have a common bound. These are the derivatives of
order at most {lean}`N` of $`Df`. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_forall_one_le {f : E → F} {N : ℕ}
    (hbd : ∀ n, 1 ≤ n → n ≤ N + 1 → ∃ C, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ C) :
    ∃ L, ∀ n, 1 ≤ n → n ≤ N + 1 → ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ L := by
  obtain ⟨L, hL⟩ := exists_forall_norm_iteratedFDeriv_le_of_forall_exists (𝕜 := 𝕜)
    (f := fderiv 𝕜 f) (N := N) fun n hn ↦ by
      simpa only [norm_iteratedFDeriv_fderiv] using hbd (n + 1) (by omega) (by omega)
  refine ⟨L, fun n h₁ h₂ x ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  simpa only [norm_iteratedFDeriv_fderiv] using hL n (by omega) x

/-- A bound {lean}`G` on the derivatives of {lean}`f` of order at most {lean}`N` is nonnegative and
bounds {lean}`f`. -/
theorem nonneg_and_norm_le_of_norm_iteratedFDeriv_le {f : E → F} {N : ℕ} {G : ℝ}
    (hfG : ∀ n ≤ N, ∀ x, ‖iteratedFDeriv 𝕜 n f x‖ ≤ G) :
    0 ≤ G ∧ ∀ x, ‖f x‖ ≤ G :=
  have hf (x : E) : ‖f x‖ ≤ G := by simpa using hfG 0 (Nat.zero_le _) x
  ⟨(norm_nonneg _).trans (hf 0), hf⟩

/-- If {lean}`‖f x‖ ≤ C` and the derivatives of {lean}`f` of orders $`1` to {lean}`n` at {lean}`x`
are at most {lean}`B`, then every derivative of order at most {lean}`n` at {lean}`x` is at most
{lean}`max B C`. -/
theorem norm_iteratedFDeriv_le_max_of_norm_le {f : E → F} {x : E} {B C : ℝ} {n : ℕ}
    (h₀ : ‖f x‖ ≤ C) (hB : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv 𝕜 j f x‖ ≤ B) {j : ℕ}
    (hj : j ≤ n) : ‖iteratedFDeriv 𝕜 j f x‖ ≤ max B C := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h₀.trans (le_max_right _ _)
  · exact (hB j (Nat.one_le_iff_ne_zero.2 hj0) hj).trans (le_max_left _ _)

/-- The chain rule for $`(D^j g) \circ f` at {lean}`y`, where $`D^j g` is differentiable at
{lean}`f y` and {lean}`f` at {lean}`y`: the derivative is the bilinear expression
$`(D^{j+1} g \circ f) \circ Df`, read through the currying of the first variable. -/
theorem fderiv_iteratedFDeriv_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → F} {g : F → G} {j : ℕ} {y : E} (hg : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 j g) (f y))
    (hf : DifferentiableAt 𝕜 f y) :
    fderiv 𝕜 (fun z ↦ iteratedFDeriv 𝕜 j g (f z)) y =
      (ContinuousLinearMap.compL 𝕜 E F (ContinuousMultilinearMap 𝕜 (fun _ : Fin j ↦ F) G)).comp
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (j + 1) ↦ F)
          G).toContinuousLinearEquiv.toContinuousLinearMap
        (iteratedFDeriv 𝕜 (j + 1) g (f y)) (fderiv 𝕜 f y) := by
  rw [fderiv_fun_comp y hg hf]
  simp [iteratedFDeriv_succ_eq_comp_left]

/-- The derivatives of $`(D^0 g) \circ f` have the same norms as those of $`g \circ f`: $`D^0 g` is
{lean}`g` read through the isometry {lean}`G ≃ (Fin 0 → F) → G`. -/
@[simp]
theorem norm_iteratedFDeriv_iteratedFDeriv_zero_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (g : F → G) (f : E → F) (i : ℕ) (x : E) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ iteratedFDeriv 𝕜 0 g (f y)) x‖ =
      ‖iteratedFDeriv 𝕜 i (fun y ↦ g (f y)) x‖ := by
  have heq : (fun y ↦ iteratedFDeriv 𝕜 0 g (f y)) =
      (continuousMultilinearCurryFin0 𝕜 F G).symm ∘ fun y ↦ g (f y) := by
    funext y
    simp [iteratedFDeriv_zero_eq_comp]
  rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]

open Asymptotics in
/-- The zeroth derivative of {lean}`f` is $`O(\rho)` along a filter exactly when {lean}`f` is. -/
@[simp]
theorem isBigO_iteratedFDeriv_zero_iff {l : Filter E} {f : E → F} {R : Type*} [Norm R]
    {ρ : E → R} : iteratedFDeriv 𝕜 0 f =O[l] ρ ↔ f =O[l] ρ := by
  rw [← isBigO_norm_left, ← isBigO_norm_left (f' := f)]
  simp only [norm_iteratedFDeriv_zero]

open Asymptotics in
/-- If {lean}`fderiv 𝕜 f` agrees near every point of a set of the filter {lean}`l` with a map
{lean}`g` whose {lean}`n`-th derivative is $`O(\rho)` along {lean}`l`, then the $`(n + 1)`-th
derivative of {lean}`f` is $`O(\rho)` along {lean}`l`: the two derivatives have the same norm. -/
theorem isBigO_iteratedFDeriv_succ_of_eventuallyEq {l : Filter E} {f : E → F}
    {g : E → E →L[𝕜] F} {ρ : E → ℝ} {n : ℕ} (hf : ∀ᶠ x in l, fderiv 𝕜 f =ᶠ[𝓝 x] g)
    (hg : iteratedFDeriv 𝕜 n g =O[l] ρ) : iteratedFDeriv 𝕜 (n + 1) f =O[l] ρ := by
  refine IsBigO.of_norm_left (hg.norm_left.congr' ?_ Filter.EventuallyEq.rfl)
  filter_upwards [hf] with x hx
  rw [← (hx.iteratedFDeriv 𝕜 n).eq_of_nhds, norm_iteratedFDeriv_fderiv]

open Asymptotics in
/-- *The inductive step of power bounds on derivatives.* If {lean}`fderiv 𝕜 f` agrees near every
point of a set of {lean}`l` with a map {lean}`g` whose {lean}`n`-th derivative is
$`O(\|x\|^{a - n})` along {lean}`l`, then the $`(n + 1)`-th derivative of {lean}`f` is
$`O(\|x\|^{b - (n + 1)})` along {lean}`l`, for $`b = a + 1`. -/
theorem isBigO_iteratedFDeriv_succ_rpow_of_eventuallyEq {l : Filter E} {f : E → F}
    {g : E → E →L[𝕜] F} {a b : ℝ} {n : ℕ} (hf : ∀ᶠ x in l, fderiv 𝕜 f =ᶠ[𝓝 x] g)
    (hg : iteratedFDeriv 𝕜 n g =O[l] fun x ↦ ‖x‖ ^ (a - n)) (hab : a + 1 = b) :
    iteratedFDeriv 𝕜 (n + 1) f =O[l] fun x ↦ ‖x‖ ^ (b - (n + 1 : ℕ)) := by
  rw [show b - (n + 1 : ℕ) = a - n by push_cast; linarith]
  exact isBigO_iteratedFDeriv_succ_of_eventuallyEq hf hg

/-- Where a function {lean}`ζ` equals one on a neighbourhood of {lean}`x`, every iterated derivative
of $`\zeta \cdot u` at {lean}`x` is that of {lean}`u`. -/
theorem _root_.Filter.EventuallyEq.iteratedFDeriv_mul_eq {𝕜 F A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedRing A] [NormedSpace 𝕜 A] {k : ℕ}
    {ζ u : F → A} {x : F} (hζ : ζ =ᶠ[𝓝 x] 1) :
    iteratedFDeriv 𝕜 k (ζ * u) x = iteratedFDeriv 𝕜 k u x := by
  have hev : ζ * u =ᶠ[𝓝 x] u := by
    filter_upwards [hζ] with y hy
    simp only [Pi.mul_apply, hy, Pi.one_apply, one_mul]
  exact (hev.iteratedFDeriv 𝕜 k).eq_of_nhds

/-- Where a function {lean}`ζ` equals one on a neighbourhood of every point of {lean}`K`, Hölder
continuity of an iterated derivative of $`\zeta \cdot u` on {lean}`t` gives that of {lean}`u` on
$`K \cap t`, with the same constant. -/
theorem holderOnWith_iteratedFDeriv_inter_of_mul_of_subset_interior {𝕜 F A : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedRing A]
    [NormedSpace 𝕜 A] {k : ℕ} {ζ u : F → A} {K t : Set F} {C r : ℝ≥0}
    (h : HolderOnWith C r (iteratedFDeriv 𝕜 k (ζ * u)) t) (hK : K ⊆ interior (ζ ⁻¹' {1})) :
    HolderOnWith C r (iteratedFDeriv 𝕜 k u) (K ∩ t) := by
  have heq {x : F} (hx : x ∈ K) : iteratedFDeriv 𝕜 k (ζ * u) x = iteratedFDeriv 𝕜 k u x :=
    Filter.EventuallyEq.iteratedFDeriv_mul_eq (by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hK hx)] with y hy
      simpa using hy)
  intro x hx y hy
  rw [← heq hx.1, ← heq hy.1]
  exact h x hx.2 y hy.2

/-- For a function of class $`C^n` and $`m < n`, the derivative of $`D^m f` at {lean}`x` is
$`D^{m + 1} f x`, curried on the left. -/
theorem _root_.ContDiff.hasFDerivAt_iteratedFDeriv {n : WithTop ℕ∞} {f : E → F} {m : ℕ}
    (hm : m < n) (hf : ContDiff 𝕜 n f) (x : E) :
    HasFDerivAt (iteratedFDeriv 𝕜 m f) (iteratedFDeriv 𝕜 (m + 1) f x).curryLeft x :=
  hf.ftaylorSeries.fderiv m hm x

/-- At a point of which {lean}`s` is a neighbourhood, every iterated derivative of
{lean}`s.indicator g` is that of {lean}`g`. -/
theorem iteratedFDeriv_indicator_of_mem_nhds {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {g : E → F} {x : E} (hs : s ∈ 𝓝 x) (k : ℕ) :
    iteratedFDeriv 𝕜 k (s.indicator g) x = iteratedFDeriv 𝕜 k g x :=
  (Filter.EventuallyEq.iteratedFDeriv 𝕜 (Filter.eventually_of_mem hs
    fun _ hy ↦ Set.indicator_of_mem hy g) k).eq_of_nhds

/-- *Derivatives vanish outside a closed range of a coordinate.* If {lean}`f y = 0` whenever
{lean}`b y` lies outside a closed set {lean}`T`, for a continuous {lean}`b`, then every iterated
derivative of {lean}`f` vanishes at such {lean}`y`: {lean}`f` vanishes on the open neighbourhood
$`b^{-1} T^c` of {lean}`y`. -/
theorem _root_.Continuous.iteratedFDeriv_eq_zero_of_forall_notMem {𝕜 E F Y : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace Y] {b : E → Y} (hb : Continuous b) {T : Set Y}
    (hT : IsClosed T) {f : E → F} (hf : ∀ y, b y ∉ T → f y = 0) (j : ℕ) {y : E} (hy : b y ∉ T) :
    iteratedFDeriv 𝕜 j f y = 0 := by
  have h : f =ᶠ[𝓝 y] 0 :=
    Filter.mem_of_superset ((hT.isOpen_compl.preimage hb).mem_nhds hy) fun y' hy' ↦ hf y' hy'
  rw [(h.iteratedFDeriv 𝕜 j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- If a translate $`g (\cdot + c)` agrees near {lean}`x` with $`T \circ f` for a continuous linear
equivalence {lean}`T`, the iterated derivatives of {lean}`g` at $`x + c` are those of {lean}`f` at
{lean}`x` followed by {lean}`T`. No differentiability of {lean}`f` or {lean}`g` is needed. -/
theorem _root_.ContinuousLinearEquiv.iteratedFDeriv_add_eq_of_eventually {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (T : F ≃L[𝕜] G) {f : E → F}
    {g : E → G} {x c : E} (h : ∀ᶠ y in 𝓝 x, g (y + c) = T (f y)) (n : ℕ) :
    iteratedFDeriv 𝕜 n g (x + c) =
      (T : F →L[𝕜] G).compContinuousMultilinearMap (iteratedFDeriv 𝕜 n f x) := by
  have h' : (fun y ↦ g (y + c)) =ᶠ[𝓝 x] T ∘ f := h
  rw [← iteratedFDeriv_comp_add_right, (h'.iteratedFDeriv 𝕜 n).eq_of_nhds,
    T.iteratedFDeriv_comp_left]

/-- If $`t \subseteq s` and {lean}`s` agrees with {lean}`t` on an open set {lean}`u`, then
derivatives within $`s \cap u` at a point of {lean}`u` are derivatives within {lean}`t`. -/
theorem iteratedFDerivWithin_inter_open_of_subset
    {f : E → F} {s t u : Set E} {x : E} (hts : t ⊆ s) (hst : s ∩ u ⊆ t) (hu : IsOpen u)
    (hx : x ∈ u) (n : ℕ) :
    iteratedFDerivWithin 𝕜 n f (s ∩ u) x = iteratedFDerivWithin 𝕜 n f t x := by
  have h : s ∩ u = t ∩ u :=
    Set.Subset.antisymm (fun w hw ↦ ⟨hst hw, hw.2⟩) fun w hw ↦ ⟨hts hw.1, hw.2⟩
  rw [h, iteratedFDerivWithin_inter_open hu hx]

end TauCeti
