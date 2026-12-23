/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of iterated derivatives within a set

At a point $`x` with $`s \in \mathcal{N} x`, the $`k`-th iterated derivative within $`s` of a
function that is $`C^n` with $`k < n` has an ordinary derivative at $`x`, namely the $`(k+1)`-th
iterated derivative within $`s`. This upgrades Mathlib's
{name}`ContDiffWithinAt.differentiableWithinAt_iteratedDerivWithin` to a {name}`HasDerivAt`
statement with an explicit derivative. For a function smooth on an open set $`s`, iterated
derivatives within a smaller uniquely differentiable set agree with those within $`s`, and the same
holds for a function smooth on any uniquely differentiable set.

For a normed $`\mathbb{k}`-algebra $`\mathbb{k}'` and a $`C^n` function $`f : \mathbb{k}' \to E` on
a set $`s` with unique $`\mathbb{k}'`-derivatives (possibly with boundary, such as a closed vertical
strip in $`\mathbb{C}`), this file also computes the $`\mathbb{k}`-derivatives along affine lines
$`t \mapsto z_0 + t \cdot d` mapped into $`s`, and shows that a continuous $`\mathbb{k}`-linear map
vanishing on $`f (z_0 + t \cdot d)` for $`t \in I` vanishes on every
$`d^k \cdot \operatorname{iteratedDerivWithin}(k, f, s, z_0 + x \cdot d)` ($`k \le n`, $`x \in I`).

## Main declarations

* {forward}`ContDiffWithinAt.hasDerivAt_iteratedDerivWithin`: the pointwise statement.
* {forward}`ContDiffOn.hasDerivAt_iteratedDerivWithin`: the same, from smoothness on all of $`s`.
* {forward}`ContDiffOn.iteratedDerivWithin_eq_of_isOpen`: for a function smooth on an open set $`s`,
  the iterated derivatives within any uniquely differentiable set $`t` agree with those within $`s`
  on $`s \cap t`.
* {forward}`ContDiffOn.iteratedDerivWithin_eq_of_subset`: for a function smooth on a uniquely
  differentiable set $`t`, the iterated derivatives within a uniquely differentiable subset
  $`s \subseteq t` agree with those within $`t` on $`s`.
* {forward}`ContDiffOn.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul`: one-step
  $`\mathbb{k}`-derivative of
  $`t \mapsto d^k \cdot \operatorname{iteratedDerivWithin}(k, f, s, z_0 + t \cdot d)` along a line
  inside $`s`.
* {forward}`ContDiffOn.iteratedDerivWithin_comp_add_smul` and
  {forward}`ContDiffOn.iteratedDeriv_comp_add_smul`: $`k`-th $`\mathbb{k}`-iterated derivative of
  $`t \mapsto f (z_0 + t \cdot d)` along a line inside $`s`.
* {forward}`ContDiffOn.map_pow_smul_iteratedDerivWithin_eq_zero`: vanishing of a continuous
  $`\mathbb{k}`-linear map on $`f` along a line propagates to all
  $`d^k \cdot \operatorname{iteratedDerivWithin}(k, f, s)` ($`k \le n`).
* {forward}`Filter.EventuallyEq.iteratedDerivWithin_eq_zero`: the iterated derivatives within any
  set of a function vanishing near $`x` vanish at $`x`;
  {forward}`TauCeti.iteratedDerivWithin_eq_zero_of_lt` and
  {forward}`TauCeti.derivWithin_eq_zero_of_lt` specialise it to real functions vanishing to the
  right of some $`M`.
* {forward}`TauCeti.contDiffOnSubmodule`: the functions $`E \to F` of class $`C^n` on $`s`, as a
  submodule, with {forward}`TauCeti.mem_contDiffOnSubmodule`.
* {forward}`TauCeti.iteratedDerivWithinₗ`: on a set $`s` with unique derivatives, the $`k`-th
  derivative within $`s` at $`t \in s`, $`f \mapsto \operatorname{iteratedDerivWithin}(k, f, s, t)`,
  as a linear functional on {forward}`TauCeti.contDiffOnSubmodule` for $`k \le n`, with
  {forward}`TauCeti.iteratedDerivWithinₗ_apply`; linear algebra then applies to boundary data such
  as the values of $`f'` and $`f''` at the end points of an interval.

For the plain fundamental-theorem identity on a compact interval use Mathlib's
{name (scope := "Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff")}`intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc`
together with {name}`iteratedDerivWithin_one`.
-/

public section

open Set
open scoped ContDiff Topology

section Interior

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {s : Set 𝕜} {x : 𝕜} {n : ℕ∞ω} {k : ℕ}

/-- If {lean}`g` is $`C^n` within {lean}`s` at a point {lean}`x` with {lean}`s ∈ 𝓝 x`, then for
$`k < n` the {lean}`k`-th iterated derivative within {lean}`s` has derivative at {lean}`x` equal to
the $`(k+1)`-th iterated derivative within {lean}`s`. -/
theorem ContDiffWithinAt.hasDerivAt_iteratedDerivWithin (hg : ContDiffWithinAt 𝕜 n g s x)
    (hk : k < n) (hx : s ∈ 𝓝 x) :
    HasDerivAt (iteratedDerivWithin k g s) (iteratedDerivWithin (k + 1) g s x) x := by
  -- Near `x` the set `s` agrees with its interior, which is open and so uniquely differentiable.
  have hu : interior s ∈ 𝓝 x := interior_mem_nhds.2 hx
  have hev (j : ℕ) : iteratedDerivWithin j g s =ᶠ[𝓝 x] iteratedDerivWithin j g (interior s) := by
    have hset : s =ᶠ[𝓝 x] interior s := by
      filter_upwards [hu] with y hy
      exact ⟨fun _ => hy, fun _ => interior_subset hy⟩
    filter_upwards [iteratedFDerivWithin_eventually_congr_set (𝕜 := 𝕜) (f := g) hset j] with y hy
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, hy]
  have h : HasDerivAt (iteratedDerivWithin k g (interior s))
      (iteratedDerivWithin (k + 1) g (interior s) x) x := by
    rw [iteratedDerivWithin_succ]
    exact ((hg.mono interior_subset).differentiableWithinAt_iteratedDerivWithin hk
      (by
        rw [insert_eq_of_mem (mem_of_mem_nhds hu)]
        exact isOpen_interior.uniqueDiffOn)
      ).hasDerivWithinAt.hasDerivAt hu
  rw [(hev (k + 1)).eq_of_nhds]
  exact h.congr_of_eventuallyEq (hev k)

/-- If {lean}`g` is $`C^n` on {lean}`s` and {lean}`s ∈ 𝓝 x`, then for $`k < n` the {lean}`k`-th
iterated derivative within {lean}`s` has derivative at {lean}`x` equal to the $`(k+1)`-th iterated
derivative within {lean}`s`. -/
theorem ContDiffOn.hasDerivAt_iteratedDerivWithin (hg : ContDiffOn 𝕜 n g s) (hk : k < n)
    (hx : s ∈ 𝓝 x) :
    HasDerivAt (iteratedDerivWithin k g s) (iteratedDerivWithin (k + 1) g s x) x :=
  (hg x (mem_of_mem_nhds hx)).hasDerivAt_iteratedDerivWithin hk hx

/-- If {lean}`g` is $`C^n` on an open set {lean}`s` and $`k \le n`, then at a point $`x \in s` the
{lean}`k`-th iterated derivative within any uniquely differentiable set $`t \ni x` agrees with that
within {lean}`s`: both are the ordinary {lean}`k`-th derivative at {lean}`x`. -/
theorem ContDiffOn.iteratedDerivWithin_eq_of_isOpen (hg : ContDiffOn 𝕜 n g s) (hk : k ≤ n)
    (hs : IsOpen s) {t : Set 𝕜} (ht : UniqueDiffOn 𝕜 t) (hxs : x ∈ s) (hxt : x ∈ t) :
    iteratedDerivWithin k g t x = iteratedDerivWithin k g s x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv ht ((hg.contDiffAt (hs.mem_nhds hxs)).of_le hk) hxt,
    iteratedDerivWithin_of_isOpen hs hxs]

end Interior

section Subset

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {s t : Set 𝕜} {x : 𝕜} {n : ℕ∞ω} {k : ℕ}

/-- If {lean}`g` is $`C^n` on a uniquely differentiable set {lean}`t` and $`k \le n`, then at a
point {lean}`x` of a uniquely differentiable subset $`s \subseteq t` the {lean}`k`-th iterated
derivatives within {lean}`s` and within {lean}`t` agree. This is the one-variable form of Mathlib's
{name}`iteratedFDerivWithin_subset`. -/
theorem ContDiffOn.iteratedDerivWithin_eq_of_subset (hg : ContDiffOn 𝕜 n g t) (hk : k ≤ n)
    (hst : s ⊆ t) (hs : UniqueDiffOn 𝕜 s) (ht : UniqueDiffOn 𝕜 t) (hx : x ∈ s) :
    iteratedDerivWithin k g s x = iteratedDerivWithin k g t x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hst hs ht (hg.of_le hk) hx]

end Subset

section NormedAlgebra

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Along an affine line $`t \mapsto z_0 + t \cdot d` mapping {lean}`I : Set 𝕜` into a uniquely
{lean}`𝕜'`-differentiable set {lean}`s : Set 𝕜'`, differentiating
$`t \mapsto d^k \cdot \operatorname{iteratedDerivWithin}(k, f, s, z_0 + t \cdot d)` within {lean}`I`
yields {lean}`d ^ (k + 1) • iteratedDerivWithin (k + 1) f s (z₀ + x • d)` for any $`k < n`. -/
theorem ContDiffOn.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul {f : 𝕜' → E}
    {s : Set 𝕜'} {I : Set 𝕜} {z₀ d : 𝕜'} {n : ℕ∞ω} {k : ℕ} {x : 𝕜}
    (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s) (hk : (k : ℕ∞ω) < n)
    (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) (hx : x ∈ I) :
    HasDerivWithinAt (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d))
      (d ^ (k + 1) • iteratedDerivWithin (k + 1) f s (z₀ + x • d)) I x := by
  have h1 : HasDerivWithinAt (iteratedDerivWithin k f s)
      (iteratedDerivWithin (k + 1) f s (z₀ + x • d)) s (z₀ + x • d) := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin hk hs (z₀ + x • d) (hmaps hx)).hasDerivWithinAt
  have hline : HasDerivWithinAt (fun t : 𝕜 => z₀ + t • d) d I x := by
    simpa only [one_smul] using (((hasDerivAt_id' x).smul_const d).const_add z₀).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun t : 𝕜 => iteratedDerivWithin k f s (z₀ + t • d))
      (d • iteratedDerivWithin (k + 1) f s (z₀ + x • d)) I x := by
    simpa only [Function.comp_def] using h1.scomp x hline hmaps
  have hsmul : HasDerivWithinAt (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d))
      (d ^ k • (d • iteratedDerivWithin (k + 1) f s (z₀ + x • d))) I x :=
    ContinuousLinearMap.lsmul 𝕜' 𝕜' (E := E) (d ^ k) |>.restrictScalars 𝕜
      |>.hasFDerivAt.comp_hasDerivWithinAt x hcomp
  simpa only [smul_smul, ← pow_succ] using hsmul

/-- Formula for the {lean}`k`-th iterated derivative within {lean}`I` of
$`t \mapsto f (z_0 + t \cdot d)` along a line mapped into a uniquely {lean}`𝕜'`-differentiable set
{lean}`s`. -/
theorem ContDiffOn.iteratedDerivWithin_comp_add_smul {f : 𝕜' → E} {s : Set 𝕜'} {I : Set 𝕜}
    {z₀ d : 𝕜'} {n : ℕ∞ω} (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s)
    (hI : UniqueDiffOn 𝕜 I) (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) :
    ∀ {k : ℕ}, (k : ℕ∞ω) ≤ n → ∀ {x : 𝕜}, x ∈ I →
      iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I x =
        d ^ k • iteratedDerivWithin k f s (z₀ + x • d)
  | 0, _, _, _ => by simp
  | k + 1, hk, x, hx => by
    have hk_lt : (k : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    have ih : EqOn (iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I)
        (fun t : 𝕜 => d ^ k • iteratedDerivWithin k f s (z₀ + t • d)) I :=
      fun _ ht => hf.iteratedDerivWithin_comp_add_smul hs hI hmaps hk_lt.le ht
    rw [iteratedDerivWithin_succ]
    exact ((hf.hasDerivWithinAt_pow_smul_iteratedDerivWithin_add_smul hs hk_lt hmaps
      hx).congr ih (ih hx)).derivWithin (hI x hx)

/-- Formula for the {lean}`k`-th ordinary iterated derivative of $`t \mapsto f (z_0 + t \cdot d)`
along a line contained in a uniquely {lean}`𝕜'`-differentiable set {lean}`s`. -/
theorem ContDiffOn.iteratedDeriv_comp_add_smul {f : 𝕜' → E} {s : Set 𝕜'} {z₀ d : 𝕜'} {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s) (hmem : ∀ t : 𝕜, z₀ + t • d ∈ s)
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ n) (x : 𝕜) :
    iteratedDeriv k (fun t : 𝕜 => f (z₀ + t • d)) x =
      d ^ k • iteratedDerivWithin k f s (z₀ + x • d) := by
  rw [← iteratedDerivWithin_univ]
  exact hf.iteratedDerivWithin_comp_add_smul hs uniqueDiffOn_univ (fun t _ => hmem t) hk
    (mem_univ x)

/-- If a continuous {lean}`𝕜`-linear map {lean}`L : E →L[𝕜] F` vanishes on $`f (z_0 + t \cdot d)`
for all $`t \in I`, where {lean}`I` has unique {lean}`𝕜`-derivatives and maps into a uniquely
{lean}`𝕜'`-differentiable set {lean}`s` on which {lean}`f` is $`C^n`, then {lean}`L` vanishes on
every {lean}`d ^ k • iteratedDerivWithin k f s (z₀ + x • d)` for $`k \le n` and $`x \in I`. -/
theorem ContDiffOn.map_pow_smul_iteratedDerivWithin_eq_zero {f : 𝕜' → E} {s : Set 𝕜'} {I : Set 𝕜}
    {z₀ d : 𝕜'} {n : ℕ∞ω} (hf : ContDiffOn 𝕜' n f s) (hs : UniqueDiffOn 𝕜' s)
    (hI : UniqueDiffOn 𝕜 I) (hmaps : MapsTo (fun t : 𝕜 => z₀ + t • d) I s) (L : E →L[𝕜] F)
    (hzero : ∀ x ∈ I, L (f (z₀ + x • d)) = 0) :
    ∀ {k : ℕ}, (k : ℕ∞ω) ≤ n → ∀ {x : 𝕜}, x ∈ I →
      L (d ^ k • iteratedDerivWithin k f s (z₀ + x • d)) = 0
  | k, hk, x, hx => by
    have hfline : ContDiffOn 𝕜 n (fun t : 𝕜 => f (z₀ + t • d)) I :=
      (hf.restrict_scalars 𝕜).comp (by fun_prop) hmaps
    rw [← hf.iteratedDerivWithin_comp_add_smul hs hI hmaps hk hx]
    have hcomm : L (iteratedDerivWithin k (fun t : 𝕜 => f (z₀ + t • d)) I x) =
        iteratedDerivWithin k (fun t : 𝕜 => L (f (z₀ + t • d))) I x := by
      simpa only [iteratedDerivWithin_eq_iteratedFDerivWithin,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        Function.comp_def] using
        congrArg (fun M => M fun _ => (1 : 𝕜))
          (L.iteratedFDerivWithin_comp_left (hfline x hx) hI hx hk).symm
    rw [hcomm, iteratedDerivWithin_congr (fun t ht => hzero t ht) hx,
      iteratedDerivWithin_fun_const_zero]

end NormedAlgebra

section EventuallyZero

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {g : 𝕜 → E} {x : 𝕜}

/-- Every iterated derivative, within any set, of a function vanishing near {lean}`x` vanishes at
{lean}`x`. -/
theorem Filter.EventuallyEq.iteratedDerivWithin_eq_zero (h : g =ᶠ[𝓝 x] 0) (n : ℕ) (s : Set 𝕜) :
    iteratedDerivWithin n g s x = 0 := by
  rw [Filter.EventuallyEq.iteratedDerivWithin_eq (nhdsWithin_le_nhds h) h.self_of_nhds,
    iteratedDerivWithin_const_zero]

end EventuallyZero

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {M w : ℝ}

/-- An iterated derivative within any set of a function vanishing to the right of {lean}`M` vanishes
to the right of {lean}`M`. -/
theorem iteratedDerivWithin_eq_zero_of_lt (hgM : ∀ w, M < w → g w = 0) (n : ℕ) (s : Set ℝ)
    (hw : M < w) : iteratedDerivWithin n g s w = 0 :=
  Filter.EventuallyEq.iteratedDerivWithin_eq_zero
    ((eventually_gt_nhds hw).mono fun x hx ↦ hgM x hx) n s

/-- The derivative within any set of a function vanishing to the right of {lean}`M` vanishes to the
right of {lean}`M`. -/
theorem derivWithin_eq_zero_of_lt (hgM : ∀ w, M < w → g w = 0) (s : Set ℝ) (hw : M < w) :
    derivWithin g s w = 0 := by
  simpa using iteratedDerivWithin_eq_zero_of_lt hgM 1 s hw

end TauCeti

/-! ### Iterated derivatives within a set as linear functionals -/

namespace TauCeti

noncomputable section LinearFunctional

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The functions $`E \to F` of class $`C^n` on the set {lean}`s`, as a submodule. -/
def contDiffOnSubmodule (n : WithTop ℕ∞) (s : Set E) : Submodule 𝕜 (E → F) where
  carrier := {f | ContDiffOn 𝕜 n f s}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := contDiffOn_const
  smul_mem' c _ h := h.const_smul c

variable {𝕜 F}

/-- Membership in {name}`contDiffOnSubmodule` is smoothness on the set. -/
@[simp]
theorem mem_contDiffOnSubmodule {n : WithTop ℕ∞} {s : Set E} {f : E → F} :
    f ∈ contDiffOnSubmodule 𝕜 F n s ↔ ContDiffOn 𝕜 n f s :=
  (Iff.rfl)

/-- The {lean}`k`-th derivative within {lean}`s` at $`t \in s`, as a linear functional on the
functions of class $`C^n` on {lean}`s`, for $`k \le n` and {lean}`s` with unique derivatives. -/
def iteratedDerivWithinₗ {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) : contDiffOnSubmodule 𝕜 F n s →ₗ[𝕜] F where
  toFun f := iteratedDerivWithin k f s t
  map_add' f g := iteratedDerivWithin_add ht hs
    ((mem_contDiffOnSubmodule.1 f.property t ht).of_le hk)
    ((mem_contDiffOnSubmodule.1 g.property t ht).of_le hk)
  map_smul' c _ := iteratedDerivWithin_const_smul_field c _

/-- The value of {name}`iteratedDerivWithinₗ` at {lean}`f` is
$`\operatorname{iteratedDerivWithin}(k, f, s, t)`. -/
@[simp]
theorem iteratedDerivWithinₗ_apply {n : WithTop ℕ∞} {s : Set 𝕜} (hs : UniqueDiffOn 𝕜 s) {k : ℕ}
    (hk : k ≤ n) {t : 𝕜} (ht : t ∈ s) (f : contDiffOnSubmodule 𝕜 F n s) :
    iteratedDerivWithinₗ hs hk ht f = iteratedDerivWithin k (f : 𝕜 → F) s t :=
  (rfl)

end LinearFunctional

end TauCeti
