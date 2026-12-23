/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Analysis.Complex.PartialDslope
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Dividing an entire function by a polynomial in one variable

Let $`P \in \mathbb{C}[X]` be monic of degree $`p`, let $`f : (\iota \to \mathbb{C}) \to E` be
entire and $`i : \iota`. Dividing $`f` by $`z_i - \zeta` ({name}`TauCeti.partialDslope`)
successively at the roots $`\zeta` of $`P`, counted with multiplicity, writes

  $`f z = f_0 z + P(z_i) \cdot f_1 z`

with the quotient $`f_1`, given by {forward}`TauCeti.partialDivByMonic` applied to $`i`, $`f`
and $`P`, and the remainder $`f_0`, given by {forward}`TauCeti.partialModByMonic` applied to $`i`,
$`f` and $`P`, entire, and $`f_0` a polynomial of degree less than $`p` in $`z_i`, in the sense
that $`\partial_i^p f_0 = 0`. This is Euclidean division by a monic polynomial (Mathlib's
{name}`Polynomial.divByMonic` and {name}`Polynomial.modByMonic`) for entire
functions of the $`i`-th variable, and as there the quotient and remainder are unique. Moreover:

* if the roots of $`P` lie in the closed disc of radius $`r`, $`5 r \le R` and $`\|f\| \le M` on the
  closed polydisc of radius $`R`, then $`\|f_0\| \le 3^p M` and $`\|f_1\| \le (3 / R)^p M` there;
* the partial derivatives $`\partial_j` with $`j \ne i` commute with $`f \mapsto f_0` and
  $`f \mapsto f_1`, so $`f_0` and $`f_1` are polynomials of degree at most $`e` in $`z_j` whenever
  $`f` is;
* $`f_0 = 0`, that is $`P(z_i)` divides $`f`, if and only if $`\partial_i^\kappa f` vanishes on the
  hyperplane $`z_i = \zeta` for every root $`\zeta` of $`P` and every $`\kappa` less than its
  multiplicity. Pointwise, $`f_0` vanishes at $`z` as soon as these derivatives vanish at the points
  $`z` with $`z_i` replaced by a root $`\zeta`, since $`f_0` and $`f_1` only see $`f` on lines
  parallel to the $`i`-th axis.

Applied in each coordinate in turn to the polynomials $`\prod_{\zeta \in E_i} (X - \zeta)^S_0`, this
division proves Schwarz's lemma for Cartesian products $`E_1 \times \cdots \times E_n`
({name (scope := "TauCeti.NumberTheory.Transcendental.Baker.Schwarz")}`TauCeti.Baker.norm_le_pow_mul_of_mDeriv_eq_zero`),
which bounds an entire function vanishing to order $`S_0` on such a grid. That lemma is the
extrapolation step of the transcendence method of Schneider, Lang and Baker.

## Main definitions and results

* {forward}`TauCeti.partialDivByMonic` of $`i`, $`f` and $`P`, {forward}`TauCeti.partialModByMonic`
  of $`i`, $`f` and $`P`: the quotient and the remainder of $`f` by $`P(z_i)`.
* {forward}`TauCeti.partialModByMonic_add_smul_partialDivByMonic`:
  $`f_0 z + P(z_i) \cdot f_1 z = f z`.
* {forward}`TauCeti.iterate_partialDeriv_partialModByMonic_eq_zero`: $`\partial_i^p f_0 = 0`.
* {forward}`TauCeti.eq_partialDivByMonic`, {forward}`TauCeti.eq_partialModByMonic`: uniqueness.
* {forward}`TauCeti.partialDivByMonic_add`, {forward}`TauCeti.partialDivByMonic_const_smul` and
  their remainder counterparts: both are linear on entire functions.
* {forward}`TauCeti.norm_partialDivByMonic_le`, {forward}`TauCeti.norm_partialModByMonic_le`: the
  bounds $`\|f_1\| \le (2 / (R - r))^p M` and
  $`\|f_0\| \le (\sum_{j < p} (2 (R + r) / (R - r))^j) M` for $`r < R`, and their consequences
  {forward}`TauCeti.norm_partialDivByMonic_le_of_five_mul_le` and
  {forward}`TauCeti.norm_partialModByMonic_le_of_five_mul_le` for $`5 r \le R`.
* {forward}`TauCeti.iterate_partialDeriv_partialDivByMonic_of_ne`,
  {forward}`TauCeti.iterate_partialDeriv_partialModByMonic_of_ne`: $`\partial_j^m` commutes with
  both for $`j \ne i`.
* {forward}`TauCeti.partialModByMonic_eq_zero_iff`: the divisibility criterion.
* {forward}`TauCeti.partialDivByMonic_comp_update`,
  {forward}`TauCeti.partialModByMonic_comp_update`: freezing the variables other than $`z_i`
  commutes with the quotient and the remainder.
* {forward}`TauCeti.partialModByMonic_apply_eq_zero`: the pointwise divisibility criterion.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §4.3, Lemma 4.8 and its proof (pp. 123–126).
-/

public section

open Function Metric Polynomial

namespace TauCeti

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The quotient of $`f : (\iota \to \mathbb{C}) \to E` by $`P(z_i)`, for a monic
$`P \in \mathbb{C}[X]`: the iterated divided difference of {lean}`f` in the {lean}`i`-th variable at
the roots of {lean}`P`, counted with multiplicity. For entire {lean}`f` it is the unique entire
$`f_1` with $`f z = f_0 z + P(z_i) \cdot f_1 z` for an entire $`f_0` of degree less than
{lean}`natDegree P` in $`z_i` ({forward}`TauCeti.eq_partialDivByMonic`). -/
noncomputable def partialDivByMonic (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) : (ι → ℂ) → E :=
  P.roots.toList.foldl (fun g ζ ↦ partialDslope i g ζ) f

/-- The remainder of $`f : (\iota \to \mathbb{C}) \to E` modulo $`P(z_i)`, for a monic
$`P \in \mathbb{C}[X]`: $`f(z) - P(z_i) \cdot \operatorname{partialDivByMonic}(i, f, P, z)`. For
entire {lean}`f` it is a polynomial of degree less than {lean}`natDegree P` in $`z_i`
({forward}`TauCeti.iterate_partialDeriv_partialModByMonic_eq_zero`). -/
noncomputable def partialModByMonic (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) : (ι → ℂ) → E :=
  fun z ↦ f z - P.eval (z i) • partialDivByMonic i f P z

theorem partialModByMonic_apply (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) (z : ι → ℂ) :
    partialModByMonic i f P z = f z - P.eval (z i) • partialDivByMonic i f P z := (rfl)

/-- *Division with remainder.* $`f z = f_0 z + P(z_i) \cdot f_1 z`. -/
theorem partialModByMonic_add_smul_partialDivByMonic (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X])
    (z : ι → ℂ) : partialModByMonic i f P z + P.eval (z i) • partialDivByMonic i f P z = f z := by
  rw [partialModByMonic_apply, sub_add_cancel]

@[simp]
theorem partialDivByMonic_one (i : ι) (f : (ι → ℂ) → E) : partialDivByMonic i f 1 = f := by
  simp [partialDivByMonic]

@[simp]
theorem partialModByMonic_one (i : ι) (f : (ι → ℂ) → E) : partialModByMonic i f 1 = 0 := by
  ext z
  simp [partialModByMonic_apply]

@[simp]
theorem partialDivByMonic_zero_fun (i : ι) (P : ℂ[X]) :
    partialDivByMonic i (0 : (ι → ℂ) → E) P = 0 := by
  unfold partialDivByMonic
  induction P.roots.toList with
  | nil => rfl
  | cons ζ l ih => rw [List.foldl_cons, partialDslope_zero_fun, ih]

@[simp]
theorem partialModByMonic_zero_fun (i : ι) (P : ℂ[X]) :
    partialModByMonic i (0 : (ι → ℂ) → E) P = 0 := by
  ext z
  simp [partialModByMonic_apply]

/-- Dividing by the linear polynomial $`X - \zeta` is taking the divided difference at {lean}`ζ`. -/
@[simp]
theorem partialDivByMonic_X_sub_C (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) :
    partialDivByMonic i f (X - C ζ) = partialDslope i f ζ := by
  simp [partialDivByMonic, roots_X_sub_C]

/-- The remainder modulo $`z_i - \zeta` is {lean}`f` with its {lean}`i`-th variable replaced by
{lean}`ζ`. -/
@[simp]
theorem partialModByMonic_X_sub_C (i : ι) (f : (ι → ℂ) → E) (ζ : ℂ) :
    partialModByMonic i f (X - C ζ) = fun z ↦ f (update z i ζ) := by
  ext z
  rw [partialModByMonic_apply, partialDivByMonic_X_sub_C, eval_sub, eval_X, eval_C,
    sub_smul_partialDslope, sub_sub_cancel]

/-! ### Division along a list of nodes -/

section List

/-- The iterated divided difference of {lean}`f` in the {lean}`i`-th variable along a list of nodes.
-/
private noncomputable def listQuot (i : ι) (f : (ι → ℂ) → E) (l : List ℂ) : (ι → ℂ) → E :=
  l.foldl (fun g ζ ↦ partialDslope i g ζ) f

/-- The remainder of {lean}`f` modulo the product of $`z_i - \zeta` over a list of nodes. -/
private noncomputable def listRem (i : ι) (f : (ι → ℂ) → E) (l : List ℂ) : (ι → ℂ) → E :=
  fun z ↦ f z - ((l.map fun ζ ↦ X - C ζ).prod).eval (z i) • listQuot i f l z

/-- The quotient by $`P(z_i)` is the iterated divided difference along the roots of {lean}`P`,
listed with multiplicity. -/
private theorem partialDivByMonic_eq_listQuot (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) :
    partialDivByMonic i f P = listQuot i f P.roots.toList := rfl

variable {i : ι} {f : (ι → ℂ) → E}

/-- Newton's recursion for the remainder: dividing first by $`z_i - \zeta`,
$`f_0 = f(\operatorname{update}(z, i, \zeta)) + (z_i - \zeta) \cdot (\text{remainder of the divided difference})`.
-/
private theorem listRem_cons (ζ : ℂ) (l : List ℂ) :
    listRem i f (ζ :: l) = fun z ↦
      f (update z i ζ) + (z i - ζ) • listRem i (partialDslope i f ζ) l z := by
  ext z
  simp only [listRem, listQuot, List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X,
    eval_C, List.foldl_cons, mul_smul]
  rw [smul_sub, ← add_sub_assoc, add_sub_smul_partialDslope]

/-- Over the roots of a monic polynomial, listed with multiplicity, the product of $`X - \zeta` is
the polynomial. -/
private theorem prod_map_roots_toList {P : ℂ[X]} (hP : P.Monic) :
    (P.roots.toList.map fun ζ ↦ X - C ζ).prod = P := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree

private theorem partialModByMonic_eq_listRem {P : ℂ[X]} (hP : P.Monic) :
    partialModByMonic i f P = listRem i f P.roots.toList := by
  ext z
  rw [partialModByMonic_apply, listRem, prod_map_roots_toList hP, partialDivByMonic_eq_listQuot]

/-- Division along $`\zeta :: l` is division by $`z_i - \zeta` followed by division along {lean}`l`.
-/
private theorem listQuot_cons (ζ : ℂ) (l : List ℂ) :
    listQuot i f (ζ :: l) = listQuot i (partialDslope i f ζ) l := (rfl)

/-- Division along {lean}`l` in the {lean}`i`-th variable only sees {lean}`f` on lines parallel to
the {lean}`i`-th axis. -/
private theorem listQuot_comp_update (z : ι → ℂ) (l : List ℂ) (w : ι → ℂ) :
    listQuot i (fun w ↦ f (update z i (w i))) l w = listQuot i f l (update z i (w i)) := by
  induction l generalizing f with
  | nil => rfl
  | cons ζ l ih =>
    have h : partialDslope i (fun w ↦ f (update z i (w i))) ζ =
        fun w ↦ partialDslope i f ζ (update z i (w i)) :=
      funext (partialDslope_comp_update i f ζ z)
    rw [listQuot_cons, listQuot_cons, h, ih]

section Entire

variable [Finite ι] [CompleteSpace E]

private theorem differentiable_listQuot (hf : Differentiable ℂ f) (l : List ℂ) :
    Differentiable ℂ (listQuot i f l) := by
  induction l generalizing f with
  | nil => exact hf
  | cons ζ _ ih => exact ih (differentiable_partialDslope hf i ζ)

private theorem differentiable_listRem (hf : Differentiable ℂ f) (l : List ℂ) :
    Differentiable ℂ (listRem i f l) := by
  have := Fintype.ofFinite ι
  have hq := differentiable_listQuot (i := i) hf l
  unfold listRem
  fun_prop

/-- The remainder along {lean}`l` has degree less than the length of {lean}`l` in $`z_i`. -/
private theorem iterate_partialDeriv_listRem (hf : Differentiable ℂ f) (l : List ℂ) :
    (partialDeriv i)^[l.length] (listRem i f l) = 0 := by
  have := Fintype.ofFinite ι
  induction l generalizing f with
  | nil =>
    ext z
    simp [listRem, listQuot]
  | cons ζ l ih =>
    have hg := differentiable_partialDslope hf i ζ
    have hh := differentiable_listRem (i := i) hg l
    have hsplit : listRem i f (ζ :: l) = (fun z ↦ f (update z i ζ)) +
        fun z ↦ (z i - ζ) • listRem i (partialDslope i f ζ) l z := by
      rw [listRem_cons]
      -- The sum of two functions is their pointwise sum.
      rfl
    have hconst : (partialDeriv i)^[l.length + 1] (fun z ↦ f (update z i ζ)) = 0 := by
      rw [iterate_succ_apply, partialDeriv_comp_update_self hf]
      exact iterate_fixed (partialDeriv_zero_fun i) _
    have hzero : (partialDeriv i)^[l.length + 1] (listRem i (partialDslope i f ζ) l) = 0 := by
      rw [iterate_succ_apply', ih hg, partialDeriv_zero_fun]
    rw [List.length_cons, hsplit,
      iterate_partialDeriv_add (differentiable_comp_update_const hf i ζ) (by fun_prop),
      hconst, iterate_partialDeriv_sub_smul_self hh, ih hg, hzero]
    ext z
    simp

/-- For {lean}`g` entire, $`(z_i - \zeta_0) \cdot g` vanishes along $`z_i = \zeta` to the order
counted by $`\zeta_0 :: l` if and only if {lean}`g` vanishes there to the order counted by
{lean}`l`. -/
private theorem vanish_sub_smul_iff {g : (ι → ℂ) → E} (hg : Differentiable ℂ g) (ζ₀ : ℂ)
    (l : List ℂ) :
    (∀ ζ, ∀ κ < (ζ₀ :: l).count ζ, ∀ z,
      (partialDeriv i)^[κ] (fun w ↦ (w i - ζ₀) • g w) (update z i ζ) = 0) ↔
    ∀ ζ, ∀ κ < l.count ζ, ∀ z, (partialDeriv i)^[κ] g (update z i ζ) = 0 := by
  constructor
  · intro h ζ κ hκ z
    by_cases hζ : ζ = ζ₀
    · subst hζ
      have := h ζ (κ + 1) (by rw [List.count_cons_self]; omega) z
      rw [iterate_partialDeriv_sub_smul_self hg] at this
      simpa [Nat.cast_add_one_ne_zero] using this
    · have hc : (ζ₀ :: l).count ζ = l.count ζ := List.count_cons_of_ne (Ne.symm hζ)
      have hne : ζ - ζ₀ ≠ 0 := sub_ne_zero.2 hζ
      induction κ with
      | zero => simpa [hne] using h ζ 0 (hc ▸ hκ) z
      | succ κ ihκ =>
        have := h ζ (κ + 1) (hc ▸ hκ) z
        rw [iterate_partialDeriv_sub_smul_self hg] at this
        simpa [ihκ (by omega), hne] using this
  · intro h ζ κ hκ z
    by_cases hζ : ζ = ζ₀
    · subst hζ
      rw [List.count_cons_self] at hκ
      cases κ with
      | zero => simp
      | succ κ =>
        rw [iterate_partialDeriv_sub_smul_self hg]
        simp [h ζ κ (by omega) z]
    · rw [List.count_cons_of_ne (Ne.symm hζ)] at hκ
      cases κ with
      | zero => simpa using Or.inr (h ζ 0 hκ z)
      | succ κ =>
        rw [iterate_partialDeriv_sub_smul_self hg]
        simp [h ζ κ (by omega) z, h ζ (κ + 1) hκ z]

/-- A multiple of the product of $`z_i - \zeta` over {lean}`l` vanishes along each $`z_i = \zeta` to
the order counted by {lean}`l`. -/
private theorem vanish_prod_smul {g : (ι → ℂ) → E} (hg : Differentiable ℂ g) (l : List ℂ) :
    ∀ ζ, ∀ κ < l.count ζ, ∀ z, (partialDeriv i)^[κ]
      (fun w ↦ ((l.map fun ζ ↦ X - C ζ).prod).eval (w i) • g w) (update z i ζ) = 0 := by
  have := Fintype.ofFinite ι
  induction l with
  | nil => simp
  | cons ζ₀ l ih =>
    have hG : Differentiable ℂ fun w ↦ ((l.map fun ζ ↦ X - C ζ).prod).eval (w i) • g w := by
      fun_prop
    simpa only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C, mul_smul]
      using (vanish_sub_smul_iff hG ζ₀ l).2 ih

/-- The remainder along {lean}`l` vanishes exactly when {lean}`f` vanishes along each $`z_i = \zeta`
to the order counted by {lean}`l`. -/
private theorem listRem_eq_zero_iff (hf : Differentiable ℂ f) (l : List ℂ) :
    listRem i f l = 0 ↔ ∀ ζ, ∀ κ < l.count ζ, ∀ z, (partialDeriv i)^[κ] f (update z i ζ) = 0 := by
  constructor
  · intro h
    have hfq : f = fun w ↦ ((l.map fun ζ ↦ X - C ζ).prod).eval (w i) • listQuot i f l w := by
      ext w
      simpa [listRem, sub_eq_zero] using congrFun h w
    rw [hfq]
    exact vanish_prod_smul (differentiable_listQuot hf l) l
  · induction l generalizing f with
    | nil => intro _; ext z; simp [listRem, listQuot]
    | cons ζ₀ l ih =>
      intro h
      have hζ₀ (z : ι → ℂ) : f (update z i ζ₀) = 0 := by
        simpa using h ζ₀ 0 (by simp) z
      have hg := differentiable_partialDslope hf i ζ₀
      have hfg : f = fun w ↦ (w i - ζ₀) • partialDslope i f ζ₀ w := by
        ext w
        rw [← add_sub_smul_partialDslope i f ζ₀ w, hζ₀, zero_add]
      rw [hfg] at h
      rw [listRem_cons, ih hg ((vanish_sub_smul_iff hg ζ₀ l).1 h)]
      ext z
      simp [hζ₀]

/-- Uniqueness of division along {lean}`l`. -/
private theorem eq_listQuot {f₀ g : (ι → ℂ) → E} (hf₀ : Differentiable ℂ f₀)
    (hg : Differentiable ℂ g) (l : List ℂ) (hdeg : (partialDeriv i)^[l.length] f₀ = 0)
    (h : ∀ z, f z = f₀ z + ((l.map fun ζ ↦ X - C ζ).prod).eval (z i) • g z) :
    g = listQuot i f l := by
  have := Fintype.ofFinite ι
  induction l generalizing f f₀ with
  | nil =>
    ext z
    simp only [List.length_nil, iterate_zero, id_eq] at hdeg
    simp [listQuot, h z, hdeg]
  | cons ζ l ih =>
    set G : (ι → ℂ) → E := fun z ↦ ((l.map fun ζ ↦ X - C ζ).prod).eval (z i) • g z with hGdef
    have hG : Differentiable ℂ G := by fun_prop
    have hf : f = fun z ↦ f₀ z + (z i - ζ) • G z := by
      ext z
      simp [h z, hGdef, mul_smul]
    have hfd : Differentiable ℂ f := by rw [hf]; fun_prop
    have hdiv : partialDslope i f ζ = fun z ↦ partialDslope i f₀ ζ z + G z := by
      refine (eq_partialDslope hfd
        ((differentiable_partialDslope hf₀ i ζ).continuous.add hG.continuous) fun z ↦ ?_).symm
      rw [hf]
      simp only [update_self, sub_self, zero_smul, add_zero, Pi.add_apply, smul_add]
      rw [← add_assoc, add_sub_smul_partialDslope]
    exact ih (f := partialDslope i f ζ) (differentiable_partialDslope hf₀ i ζ)
      (iterate_partialDeriv_partialDslope_eq_zero hf₀ hdeg ζ) fun z ↦ by rw [hdiv]

/-- $`\partial_j^m` commutes with division along {lean}`l` in the variable $`z_i`, for $`j \ne i`.
-/
private theorem iterate_partialDeriv_listQuot_of_ne (hf : Differentiable ℂ f) {j : ι}
    (hji : j ≠ i) (l : List ℂ) (m : ℕ) :
    (partialDeriv j)^[m] (listQuot i f l) = listQuot i ((partialDeriv j)^[m] f) l := by
  induction l generalizing f with
  | nil => rfl
  | cons ζ l ih =>
    exact (ih (differentiable_partialDslope hf i ζ)).trans
      (congrArg (listQuot i · l) (iterate_partialDeriv_partialDslope_of_ne hf hji ζ m))

/-- Division along {lean}`l` is additive on entire functions. -/
private theorem listQuot_add {g : (ι → ℂ) → E} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (l : List ℂ) :
    listQuot i (f + g) l = listQuot i f l + listQuot i g l := by
  have := Fintype.ofFinite ι
  have hfr := differentiable_listRem (i := i) hf l
  have hgr := differentiable_listRem (i := i) hg l
  refine (eq_listQuot (hfr.add hgr)
    ((differentiable_listQuot hf l).add (differentiable_listQuot hg l)) l ?_ fun z ↦ ?_).symm
  · rw [iterate_partialDeriv_add hfr hgr, iterate_partialDeriv_listRem hf,
      iterate_partialDeriv_listRem hg, add_zero]
  · simp only [listRem, Pi.add_apply, smul_add]
    abel

/-- Division along {lean}`l` commutes with scalar multiplication by a constant. -/
private theorem listQuot_const_smul (hf : Differentiable ℂ f) (c : ℂ) (l : List ℂ) :
    listQuot i (c • f) l = c • listQuot i f l := by
  have := Fintype.ofFinite ι
  have hr := differentiable_listRem (i := i) hf l
  refine (eq_listQuot (hr.const_smul c) ((differentiable_listQuot hf l).const_smul c) l ?_
    fun z ↦ ?_).symm
  · rw [iterate_partialDeriv_const_smul, iterate_partialDeriv_listRem hf, smul_zero]
  · simp only [listRem, Pi.smul_apply, smul_sub]
    rw [smul_smul, smul_smul, mul_comm c, sub_add_cancel]

end Entire

/-- The bound $`(2 / (R - r))^{\operatorname{length}(l)} M` for the quotient along {lean}`l`. -/
private theorem norm_listQuot_le [Fintype ι] [CompleteSpace E] {r R M : ℝ}
    (hf : Differentiable ℂ f) {l : List ℂ} (hl : ∀ ζ ∈ l, ‖ζ‖ ≤ r) (hrR : r < R)
    (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) {z : ι → ℂ} (hz : ‖z‖ ≤ R) :
    ‖listQuot i f l z‖ ≤ (2 / (R - r)) ^ l.length * M := by
  induction l generalizing f M with
  | nil => simpa [listQuot] using hM z hz
  | cons ζ l ih =>
    have := ih (differentiable_partialDslope hf i ζ)
      (fun ζ' h ↦ hl ζ' (List.mem_cons_of_mem _ h))
      (fun w hw ↦ norm_partialDslope_le hf (hl ζ List.mem_cons_self) hrR hM hw)
    calc ‖listQuot i f (ζ :: l) z‖ ≤ (2 / (R - r)) ^ l.length * (2 * M / (R - r)) := this
      _ = (2 / (R - r)) ^ (ζ :: l).length * M := by
        rw [List.length_cons, pow_succ]
        ring

/-- The bound $`\left(\sum_{j < \operatorname{length}(l)} (2 (R + r) / (R - r))^j\right) M` for the
remainder along {lean}`l`. -/
private theorem norm_listRem_le [Fintype ι] [CompleteSpace E] {r R M : ℝ}
    (hf : Differentiable ℂ f) {l : List ℂ} (hl : ∀ ζ ∈ l, ‖ζ‖ ≤ r) (hrR : r < R)
    (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) {z : ι → ℂ} (hz : ‖z‖ ≤ R) :
    ‖listRem i f l z‖ ≤ (∑ j ∈ Finset.range l.length, (2 * (R + r) / (R - r)) ^ j) * M := by
  induction l generalizing f M with
  | nil => simp [listRem, listQuot]
  | cons ζ l ih =>
    have hζ := hl ζ List.mem_cons_self
    have hRr : R - r ≠ 0 := (sub_pos.2 hrR).ne'
    have h₁ := ih (differentiable_partialDslope hf i ζ)
      (fun ζ' h ↦ hl ζ' (List.mem_cons_of_mem _ h))
      (fun w hw ↦ norm_partialDslope_le hf hζ hrR hM hw)
    have h₂ := norm_apply_update_le (i := i) (hζ.trans hrR.le) hM hz
    have h₃ : ‖z i - ζ‖ ≤ R + r :=
      (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm z i).trans hz) hζ)
    set a := 2 * (R + r) / (R - r)
    set S := ∑ j ∈ Finset.range l.length, a ^ j
    have hS : ∑ j ∈ Finset.range (ζ :: l).length, a ^ j = 1 + a * S := by
      rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ', pow_zero]
      ring
    rw [listRem_cons, hS]
    calc ‖f (update z i ζ) + (z i - ζ) • listRem i (partialDslope i f ζ) l z‖
        ≤ M + (R + r) * (S * (2 * M / (R - r))) := by
          refine (norm_add_le _ _).trans (add_le_add h₂ ?_)
          rw [norm_smul]
          exact mul_le_mul h₃ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₃)
      _ = (1 + a * S) * M := by
        simp only [a]
        field_simp

end List

/-! ### The quotient and the remainder -/

/-- The quotient by $`P(z_i)` only sees {lean}`f` on lines parallel to the {lean}`i`-th axis:
freezing the other variables at those of {lean}`z` commutes with it. -/
theorem partialDivByMonic_comp_update (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) (z w : ι → ℂ) :
    partialDivByMonic i (fun w ↦ f (update z i (w i))) P w =
      partialDivByMonic i f P (update z i (w i)) := by
  simp only [partialDivByMonic_eq_listQuot]
  exact listQuot_comp_update z _ w

/-- The remainder modulo $`P(z_i)` only sees {lean}`f` on lines parallel to the {lean}`i`-th axis:
freezing the other variables at those of {lean}`z` commutes with it. -/
theorem partialModByMonic_comp_update (i : ι) (f : (ι → ℂ) → E) (P : ℂ[X]) (z w : ι → ℂ) :
    partialModByMonic i (fun w ↦ f (update z i (w i))) P w =
      partialModByMonic i f P (update z i (w i)) := by
  rw [partialModByMonic_apply, partialModByMonic_apply, partialDivByMonic_comp_update, update_self]

section Entire

variable [Finite ι] [CompleteSpace E] {i : ι} {f : (ι → ℂ) → E} {P : ℂ[X]}

/-- The quotient of an entire function by $`P(z_i)` is entire. -/
theorem differentiable_partialDivByMonic (hf : Differentiable ℂ f) (i : ι) (P : ℂ[X]) :
    Differentiable ℂ (partialDivByMonic i f P) := by
  rw [partialDivByMonic_eq_listQuot]
  exact differentiable_listQuot hf _

/-- The remainder of an entire function modulo $`P(z_i)` is entire. -/
theorem differentiable_partialModByMonic (hf : Differentiable ℂ f) (i : ι) (P : ℂ[X]) :
    Differentiable ℂ (partialModByMonic i f P) := by
  have := Fintype.ofFinite ι
  have hq := differentiable_partialDivByMonic hf i P
  unfold partialModByMonic
  fun_prop

/-- *The remainder has degree less than {lean}`natDegree P` in $`z_i`:* $`\partial_i^p f_0 = 0`. -/
theorem iterate_partialDeriv_partialModByMonic_eq_zero (hP : P.Monic) (hf : Differentiable ℂ f) :
    (partialDeriv i)^[P.natDegree] (partialModByMonic i f P) = 0 := by
  rw [partialModByMonic_eq_listRem hP, ← IsAlgClosed.card_roots_eq_natDegree,
    ← Multiset.length_toList]
  exact iterate_partialDeriv_listRem hf _

/-- *Uniqueness of the quotient.* If $`f z = f_0 z + P(z_i) \cdot g z` with {lean}`f₀` and {lean}`g`
entire and $`\partial_i^p f_0 = 0`, then {lean}`g` is the quotient of {lean}`f` by $`P(z_i)`. -/
theorem eq_partialDivByMonic {f₀ g : (ι → ℂ) → E} (hP : P.Monic) (hf₀ : Differentiable ℂ f₀)
    (hg : Differentiable ℂ g) (hdeg : (partialDeriv i)^[P.natDegree] f₀ = 0)
    (h : ∀ z, f z = f₀ z + P.eval (z i) • g z) : g = partialDivByMonic i f P := by
  rw [partialDivByMonic_eq_listQuot]
  refine eq_listQuot hf₀ hg P.roots.toList ?_ ?_
  · rwa [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  · rwa [prod_map_roots_toList hP]

/-- *Uniqueness of the remainder.* If $`f z = f_0 z + P(z_i) \cdot g z` with {lean}`f₀` and
{lean}`g` entire and $`\partial_i^p f_0 = 0`, then {lean}`f₀` is the remainder of {lean}`f` modulo
$`P(z_i)`.
-/
theorem eq_partialModByMonic {f₀ g : (ι → ℂ) → E} (hP : P.Monic) (hf₀ : Differentiable ℂ f₀)
    (hg : Differentiable ℂ g) (hdeg : (partialDeriv i)^[P.natDegree] f₀ = 0)
    (h : ∀ z, f z = f₀ z + P.eval (z i) • g z) : f₀ = partialModByMonic i f P := by
  ext z
  rw [partialModByMonic_apply, ← eq_partialDivByMonic hP hf₀ hg hdeg h, h z, add_sub_cancel_right]

/-- The quotient by $`P(z_i)` is additive on entire functions. -/
theorem partialDivByMonic_add {g : (ι → ℂ) → E} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (i : ι) (P : ℂ[X]) :
    partialDivByMonic i (f + g) P = partialDivByMonic i f P + partialDivByMonic i g P := by
  simp only [partialDivByMonic_eq_listQuot]
  exact listQuot_add hf hg _

/-- The remainder modulo $`P(z_i)` is additive on entire functions. -/
theorem partialModByMonic_add {g : (ι → ℂ) → E} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (i : ι) (P : ℂ[X]) :
    partialModByMonic i (f + g) P = partialModByMonic i f P + partialModByMonic i g P := by
  ext z
  simp only [partialModByMonic_apply, partialDivByMonic_add hf hg, Pi.add_apply, smul_add]
  abel

/-- The quotient of an entire function by $`P(z_i)` commutes with scalar multiplication by a
constant. -/
theorem partialDivByMonic_const_smul (hf : Differentiable ℂ f) (c : ℂ) (i : ι) (P : ℂ[X]) :
    partialDivByMonic i (c • f) P = c • partialDivByMonic i f P := by
  simp only [partialDivByMonic_eq_listQuot]
  exact listQuot_const_smul hf c _

/-- The remainder of an entire function modulo $`P(z_i)` commutes with scalar multiplication by a
constant. -/
theorem partialModByMonic_const_smul (hf : Differentiable ℂ f) (c : ℂ) (i : ι) (P : ℂ[X]) :
    partialModByMonic i (c • f) P = c • partialModByMonic i f P := by
  ext z
  simp only [partialModByMonic_apply, partialDivByMonic_const_smul hf, Pi.smul_apply, smul_sub]
  rw [smul_comm c (P.eval (z i))]

/-- The iterated partial derivatives $`\partial_j^m` in another variable $`j \ne i` commute with the
quotient by $`P(z_i)`. In particular, if {lean}`f` is a polynomial of degree at most $`e` in $`z_j`,
in the sense that $`\partial_j^{e+1} f = 0`, then so is the quotient. -/
theorem iterate_partialDeriv_partialDivByMonic_of_ne (hf : Differentiable ℂ f) {j : ι}
    (hji : j ≠ i) (P : ℂ[X]) (m : ℕ) :
    (partialDeriv j)^[m] (partialDivByMonic i f P) =
      partialDivByMonic i ((partialDeriv j)^[m] f) P := by
  simp only [partialDivByMonic_eq_listQuot]
  exact iterate_partialDeriv_listQuot_of_ne hf hji _ m

/-- The iterated partial derivatives $`\partial_j^m` in another variable $`j \ne i` commute with the
remainder modulo $`P(z_i)`. In particular, if {lean}`f` is a polynomial of degree at most $`e` in
$`z_j`, in the sense that $`\partial_j^{e+1} f = 0`, then so is the remainder. -/
theorem iterate_partialDeriv_partialModByMonic_of_ne (hf : Differentiable ℂ f) {j : ι}
    (hji : j ≠ i) (P : ℂ[X]) (m : ℕ) :
    (partialDeriv j)^[m] (partialModByMonic i f P) =
      partialModByMonic i ((partialDeriv j)^[m] f) P := by
  have := Fintype.ofFinite ι
  have hq := differentiable_partialDivByMonic hf i P
  have hsplit : partialModByMonic i f P =
      f + fun z ↦ (fun s ↦ -P.eval s) (z i) • partialDivByMonic i f P z := by
    ext z
    simp [partialModByMonic_apply, sub_eq_add_neg]
  rw [hsplit, iterate_partialDeriv_add hf (by fun_prop),
    iterate_partialDeriv_fun_smul_of_ne (c := fun s ↦ -P.eval s) (by fun_prop) hq hji,
    iterate_partialDeriv_partialDivByMonic_of_ne hf hji]
  ext z
  simp [partialModByMonic_apply, sub_eq_add_neg]

/-- *Divisibility criterion.* For monic {lean}`P`, $`P(z_i)` divides the entire function {lean}`f`,
that is the remainder vanishes, if and only if $`\partial_i^\kappa f` vanishes on the hyperplane
$`z_i = \zeta` for every $`\zeta` and every $`\kappa` less than the multiplicity of $`\zeta` as a
root of {lean}`P`. -/
theorem partialModByMonic_eq_zero_iff (hP : P.Monic) (hf : Differentiable ℂ f) :
    partialModByMonic i f P = 0 ↔
      ∀ ζ, ∀ κ < rootMultiplicity ζ P, ∀ z, (partialDeriv i)^[κ] f (update z i ζ) = 0 := by
  simp_rw [partialModByMonic_eq_listRem hP, listRem_eq_zero_iff hf, ← count_roots,
    ← Multiset.coe_count, Multiset.coe_toList]

/-- *Pointwise divisibility criterion.* For monic {lean}`P`, the remainder of the entire function
{lean}`f` modulo $`P(z_i)` vanishes at {lean}`z` if $`\partial_i^\kappa f` vanishes at {lean}`z`
with its {lean}`i`-th coordinate replaced by $`\zeta`, for every $`\zeta` and every $`\kappa` less
than the multiplicity of $`\zeta` as a root of {lean}`P`. -/
theorem partialModByMonic_apply_eq_zero (hP : P.Monic) (hf : Differentiable ℂ f) {z : ι → ℂ}
    (h : ∀ ζ, ∀ κ < rootMultiplicity ζ P, (partialDeriv i)^[κ] f (update z i ζ) = 0) :
    partialModByMonic i f P z = 0 := by
  -- `g` is `f` on the line through `z` parallel to the `i`-th axis, extended to be constant in the
  -- other variables; the global criterion applies to it.
  let g : (ι → ℂ) → E := fun w ↦ f (update z i (w i))
  have := Fintype.ofFinite ι
  have hg : Differentiable ℂ g :=
    (differentiable_comp_update hf z i).comp (differentiable_apply i)
  have hg0 : partialModByMonic i g P = 0 := by
    refine (partialModByMonic_eq_zero_iff hP hg).2 fun ζ κ hκ w ↦ ?_
    have h₁ := congrFun (iteratedDeriv_comp_update hg i w κ) ζ
    have h₂ := congrFun (iteratedDeriv_comp_update hf i z κ) ζ
    simp only [g, update_self] at h₁
    rw [← h₁, h₂]
    exact h ζ κ hκ
  rw [← update_eq_self i z, ← partialModByMonic_comp_update, hg0, Pi.zero_apply]

end Entire

/-! ### Size on polydiscs -/

section Bounds

variable [Fintype ι] [CompleteSpace E] {i : ι} {f : (ι → ℂ) → E} {P : ℂ[X]} {r R M : ℝ}
  {z : ι → ℂ}

/-- *Size of the quotient.* If {lean}`f` is entire, the roots of {lean}`P` lie in the closed disc of
radius $`r < R` and $`\|f\| \le M` on the closed polydisc of radius {lean}`R`, then the quotient of
{lean}`f` by $`P(z_i)` is bounded by $`(2 / (R - r))^p M` there, where
$`p = \operatorname{natDegree}(P)`. -/
theorem norm_partialDivByMonic_le (hf : Differentiable ℂ f) (hroots : ∀ ζ ∈ P.roots, ‖ζ‖ ≤ r)
    (hrR : r < R) (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) (hz : ‖z‖ ≤ R) :
    ‖partialDivByMonic i f P z‖ ≤ (2 / (R - r)) ^ P.natDegree * M := by
  rw [partialDivByMonic_eq_listQuot, ← IsAlgClosed.card_roots_eq_natDegree,
    ← Multiset.length_toList]
  exact norm_listQuot_le hf (fun ζ hζ ↦ hroots ζ (Multiset.mem_toList.1 hζ)) hrR hM hz

/-- *Size of the remainder.* If {lean}`P` is monic, {lean}`f` is entire, the roots of {lean}`P` lie
in the closed disc of radius $`r < R` and $`\|f\| \le M` on the closed polydisc of radius {lean}`R`,
then the remainder of {lean}`f` modulo $`P(z_i)` is bounded by
$`(\sum_{j < p} (2 (R + r) / (R - r))^j) M` there, where $`p = \operatorname{natDegree}(P)`. -/
theorem norm_partialModByMonic_le (hP : P.Monic) (hf : Differentiable ℂ f)
    (hroots : ∀ ζ ∈ P.roots, ‖ζ‖ ≤ r) (hrR : r < R) (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M)
    (hz : ‖z‖ ≤ R) :
    ‖partialModByMonic i f P z‖ ≤
      (∑ j ∈ Finset.range P.natDegree, (2 * (R + r) / (R - r)) ^ j) * M := by
  rw [partialModByMonic_eq_listRem hP, ← IsAlgClosed.card_roots_eq_natDegree,
    ← Multiset.length_toList]
  exact norm_listRem_le hf (fun ζ hζ ↦ hroots ζ (Multiset.mem_toList.1 hζ)) hrR hM hz

/-- *Size of the quotient, Waldschmidt's form.* If {lean}`f` is entire, the roots of {lean}`P` lie
in the closed disc of radius {lean}`r`, $`5 r \le R` and $`\|f\| \le M` on the closed polydisc of
radius $`R > 0`, then the quotient of {lean}`f` by $`P(z_i)` is bounded by $`(3 / R)^p M` there,
where $`p = \operatorname{natDegree}(P)`. -/
theorem norm_partialDivByMonic_le_of_five_mul_le (hf : Differentiable ℂ f)
    (hroots : ∀ ζ ∈ P.roots, ‖ζ‖ ≤ r) (hR : 0 < R) (hrR : 5 * r ≤ R)
    (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) (hz : ‖z‖ ≤ R) :
    ‖partialDivByMonic i f P z‖ ≤ (3 / R) ^ P.natDegree * M := by
  have hr : 3 * r ≤ R ∧ r < R := by
    rcases le_or_gt 0 r with _ | _ <;> constructor <;> linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR.le))
  refine (norm_partialDivByMonic_le hf hroots hr.2 hM hz).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := sub_pos.2 hr.2; positivity) ?_ _)
      hM0)
  rw [div_le_div_iff₀ (sub_pos.2 hr.2) hR]
  linarith [hr.1]

/-- *Size of the remainder, Waldschmidt's form.* If {lean}`P` is monic, {lean}`f` is entire, the
roots of {lean}`P` lie in the closed disc of radius {lean}`r`, $`5 r \le R` and $`\|f\| \le M` on
the closed polydisc of radius $`R > 0`, then the remainder of {lean}`f` modulo $`P(z_i)` is bounded
by $`3^p M` there, where $`p = \operatorname{natDegree}(P)`. -/
theorem norm_partialModByMonic_le_of_five_mul_le (hP : P.Monic) (hf : Differentiable ℂ f)
    (hroots : ∀ ζ ∈ P.roots, ‖ζ‖ ≤ r) (hR : 0 < R) (hrR : 5 * r ≤ R)
    (hM : ∀ w : ι → ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ M) (hz : ‖z‖ ≤ R) :
    ‖partialModByMonic i f P z‖ ≤ 3 ^ P.natDegree * M := by
  have hlt : r < R := by rcases le_or_gt 0 r with _ | _ <;> linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR.le))
  refine (norm_partialModByMonic_le hP hf hroots hlt hM hz).trans
    (mul_le_mul_of_nonneg_right ?_ hM0)
  rcases P.roots.empty_or_exists_mem with h | ⟨ζ, hζ⟩
  · -- Without roots `P` has degree `0` and the sum is empty.
    rw [← IsAlgClosed.card_roots_eq_natDegree, h]
    simp
  -- With a root, `0 ≤ r`, so the ratio `2 (R + r) / (R - r)` lies in `[0, 3]`.
  have hr : 0 ≤ r := (norm_nonneg ζ).trans (hroots ζ hζ)
  have ha : 2 * (R + r) / (R - r) ≤ 3 := by
    rw [div_le_iff₀ (sub_pos.2 hlt)]
    linarith
  calc ∑ j ∈ Finset.range P.natDegree, (2 * (R + r) / (R - r)) ^ j
      ≤ ∑ j ∈ Finset.range P.natDegree, (3 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (by have := sub_pos.2 hlt; positivity) ha j
    _ ≤ 3 ^ P.natDegree := by
        rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
        have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) P.natDegree
        linarith

end Bounds

end TauCeti
