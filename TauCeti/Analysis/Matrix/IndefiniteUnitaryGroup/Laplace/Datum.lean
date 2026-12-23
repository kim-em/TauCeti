/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Steep
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace data

Let $`\varepsilon : n \to \mathbb{Z}^x` and $`\eta : m \to \mathbb{Z}^x` be signs and
$`l : n \to \mathbb{Z}`, $`k : m \to \mathbb{Z}` doubled Harish-Chandra parameters for them, with
lowest $`K`-types $`\operatorname{lowestKType}(\varepsilon, l)` and
$`\operatorname{lowestKType}(\eta, k)`. This file sets up the data of Laplace's method for the
period of a product of two discrete series coefficients over a group $`S` with a monoid
homomorphism $`j : S \to U(\varepsilon) \times U(\eta)`, where
$`U(\varepsilon)` is {name}`Matrix.unitaryGroupOf` of the diagonal sign matrix of $`\varepsilon`.
The phase a monoid homomorphism $`\varphi` from $`S` to
{name}`Multiplicative` $`\mathbb{C}` enters through the factor $`\exp(-\varphi(s))`, which
multiplies the product $`c_l(g) \cdot \operatorname{conj}(c_k(g'))` of the two Flensted-Jensen
coefficients in the Laplace integrand.

## Main definitions

* {forward}`TauCeti.DiscreteSeries.phaseDiff`: the $`\mathbb{C}`-linear phase difference
  $`tr(\mu(Y)) - tr(\mu'(Y'))` at $`(Y, Y')`, where $`\mu`, $`\mu'` are the lowest $`K`-types of
  $`l`, $`k` as diagonal matrices.
* {forward}`TauCeti.DiscreteSeries.subOnePair`: the pair $`(g - 1, g' - 1)` for $`j(s) = (g, g')`.
* {forward}`TauCeti.DiscreteSeries.IsLaplaceDatum`: the properties of $`j`,
  $`\tau : X \hookrightarrow m` and $`\varphi` that Laplace's method uses, including steepness
  ({name}`TauCeti.DiscreteSeries.IsSteep`) of $`l`.

## Main results

* {forward}`TauCeti.DiscreteSeries.phaseDiff_apply`,
  {forward (full := TauCeti.DiscreteSeries.phaseDiff_eq_trace)}`phaseDiff_eq_trace`,
  {forward (full := TauCeti.DiscreteSeries.subOnePair_mul)}`subOnePair_mul`: evaluation.
* {forward}`TauCeti.DiscreteSeries.IsLaplaceDatum.norm_cexp_neg_phase`: $`\exp(-\varphi(s))` has
  norm $`1`.
* {forward}`TauCeti.DiscreteSeries.IsLaplaceDatum.exists_subOnePair_eq_and_phase_eq_zero`: diagonal
  lifts.

## References

* {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from the source's phase of a Harish-Chandra
  parameter, the source's version of {forward}`TauCeti.DiscreteSeries.subOnePair` and the source's
  version of {forward}`TauCeti.DiscreteSeries.IsLaplaceDatum`
  ([src/New/Appendix/DiscreteSeries/SteepParameters.lean][SteepParameters]), with the source's
  unitary group $`U(\varepsilon)` of the sign $`\varepsilon` replaced by
  {name}`Matrix.unitaryGroupOf` of the diagonal sign matrix,
  $`\operatorname{inclMatrix}(\mathbb{C}, \sigma)` by the {name}`Matrix.submatrix` of the identity
  matrix $`1 \in \mathbb{C}^{n \times n}` along $`(\mathrm{id}, \sigma)`, the map
  $`\tau : X \to m` by an embedding and the additive phase by a bundled homomorphism.

[SteepParameters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/SteepParameters.lean
-/

public section

open Matrix

namespace TauCeti.DiscreteSeries

variable {n m X S : Type*} [Fintype n] [Fintype m]

section phaseDiff

variable (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)

/-- The difference $`tr(\mu(Y)) - tr(\mu'(Y'))` of the two phases at $`x = (Y, Y')`, where $`\mu`
and $`\mu'` are the lowest $`K`-types of {lean}`l` and {lean}`k`, read as diagonal matrices
({forward}`phaseDiff_eq_trace`). It is $`\mathbb{C}`-linear, so {name}`map_add`, {name}`map_sub`,
{name}`map_neg`, {name}`map_smul` and {name}`map_zero` apply. -/
def phaseDiff : (Matrix n n ℂ × Matrix m m ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, (lowestKType ε l i : ℂ) * x.1 i i - ∑ i, (lowestKType η k i : ℂ) * x.2 i i
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, Finset.mul_sum, mul_left_comm c]

/-- Unfold the phase difference as a difference of weighted diagonal sums. -/
theorem phaseDiff_apply (x : Matrix n n ℂ × Matrix m m ℂ) : phaseDiff ε l η k x =
    ∑ i, (lowestKType ε l i : ℂ) * x.1 i i - ∑ i, (lowestKType η k i : ℂ) * x.2 i i := (rfl)

/-- The phase difference is a difference of traces of diagonal multiples. -/
theorem phaseDiff_eq_trace [DecidableEq n] [DecidableEq m] (x : Matrix n n ℂ × Matrix m m ℂ) :
    phaseDiff ε l η k x = (diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * x.1).trace -
      (diagonal (fun i ↦ (lowestKType η k i : ℂ)) * x.2).trace := by
  simp [phaseDiff_apply, trace, diagonal_mul]

end phaseDiff

variable [DecidableEq n] [DecidableEq m] {ε : n → ℤˣ} {η : m → ℤˣ}

section Monoid

variable [Monoid S]

variable (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ)))

/-- The pair $`(g - 1, g' - 1)` for the two components $`(g, g')` of {lean}`j s`. -/
def subOnePair (s : S) : Matrix n n ℂ × Matrix m m ℂ :=
  ((((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1, (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1)

/-- The first component of {lean}`subOnePair j s` is $`g - 1`. -/
@[simp] theorem subOnePair_fst (s : S) :
    (subOnePair j s).1 = (((j s).1 : GL n ℂ) : Matrix n n ℂ) - 1 := (rfl)

/-- The second component of {lean}`subOnePair j s` is $`g' - 1`. -/
@[simp] theorem subOnePair_snd (s : S) :
    (subOnePair j s).2 = (((j s).2 : GL m ℂ) : Matrix m m ℂ) - 1 := (rfl)

/-- The shifted pair of $`1` is $`0`. -/
@[simp] theorem subOnePair_one : subOnePair j 1 = 0 := by ext <;> simp

/-- The shifted pair of $`s \cdot t` is $`x + y + x \cdot y` for the shifted pairs $`x`, $`y` of
{lean}`s`, {lean}`t`. -/
theorem subOnePair_mul (s t : S) :
    subOnePair j (s * t) = subOnePair j s + subOnePair j t + subOnePair j s * subOnePair j t := by
  ext : 1 <;> simp [mul_sub, sub_mul] <;> abel

end Monoid

variable [Group S] [Fintype X] [DecidableEq X]

/-- The properties of a monoid homomorphism $`j` from $`S` to $`U(\varepsilon) \times U(\eta)`,
$`\tau : X \hookrightarrow m` and {lean}`φ : S →* Multiplicative ℂ` that Laplace's method uses:
{lean}`l` is steep for {lean}`B` and {lean}`e`; {lean}`φ` is the phase difference at $`j(s) - 1` and
purely imaginary; the two components of $`j(s) - 1` have the same trace; $`\eta = +1` and the lowest
$`K`-type of {lean}`k` vanishes on the image of {lean}`τ`; that lowest $`K`-type is nonnegative, and
at most {lean}`3 * B` at every index whose sign differs from that of another; and the image of
{lean}`j` contains a diagonal copy of $`U(X)`, placed by {lean}`e ∘ Sum.inl` in the first factor and
by {lean}`τ` in the second. -/
structure IsLaplaceDatum (ε : n → ℤˣ) (l : n → ℤ) (η : m → ℤˣ) (k : m → ℤ)
    (j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
      unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ)))
    (τ : X ↪ m) (B : ℝ) {M : ℕ} (e : X ⊕ Fin M ≃ n) (φ : S →* Multiplicative ℂ) : Prop
    extends IsSteep ε l B e where
  /-- {lean}`φ s` is the phase difference at $`j(s) - 1`. -/
  phase_eq (s : S) : phaseDiff ε l η k (subOnePair j s) = (φ s).toAdd
  /-- The two components of $`j(s) - 1` have the same trace. -/
  trace_eq (s : S) : (subOnePair j s).1.trace = (subOnePair j s).2.trace
  /-- The phase is purely imaginary. -/
  re_phase_eq_zero (s : S) : (φ s).toAdd.re = 0
  /-- On the image of {lean}`τ` the sign {lean}`η` is $`+1` and the lowest $`K`-type of {lean}`k` is
  $`0`. -/
  sign_weight_right (x : X) : η (τ x) = 1 ∧ lowestKType η k (τ x) = 0
  /-- The lowest $`K`-type of {lean}`k` is nonnegative, and at most {lean}`3 * B` at each index
  whose sign differs from that of some other index. -/
  weight_nonneg_and_le (i i' : m) :
    0 ≤ lowestKType η k i ∧ (η i ≠ η i' → (lowestKType η k i : ℝ) ≤ 3 * B)
  /-- For every unitary {lean}`u` on $`\mathbb{C}^X` some $`s` has $`j(s) - 1` equal to $`u - 1` on
  $`e(\operatorname{inl}(X))` in the first factor and on $`\tau X` in the second, and $`0`
  elsewhere. -/
  exists_diagonal : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
    subOnePair j s =
      ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl) * (u - 1) *
          ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl))ᴴ,
        (1 : Matrix m m ℂ).submatrix id ⇑τ * (u - 1) * ((1 : Matrix m m ℂ).submatrix id ⇑τ)ᴴ)

namespace IsLaplaceDatum

variable {l : n → ℤ} {k : m → ℤ}
  {j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))}
  {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n} {φ : S →* Multiplicative ℂ}

/-- Since the phase is purely imaginary, $`\exp(-\varphi(s))` has norm $`1`. -/
theorem norm_cexp_neg_phase (h : IsLaplaceDatum ε l η k j τ B e φ) (s : S) :
    ‖Complex.exp (-(φ s).toAdd)‖ = 1 := by
  rw [Complex.norm_exp, Complex.neg_re, h.re_phase_eq_zero, neg_zero, Real.exp_zero]

/-- The diagonal lifts of {name}`exists_diagonal` can be chosen in the kernel of the phase, since
both lowest $`K`-types vanish on the coordinates they move. -/
theorem exists_subOnePair_eq_and_phase_eq_zero (h : IsLaplaceDatum ε l η k j τ B e φ)
    (u : Matrix X X ℂ) (hu : u ∈ unitaryGroup X ℂ) : ∃ s : S,
    subOnePair j s =
      ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl) * (u - 1) *
          ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl))ᴴ,
        (1 : Matrix m m ℂ).submatrix id ⇑τ * (u - 1) * ((1 : Matrix m m ℂ).submatrix id ⇑τ)ᴴ) ∧
      (φ s).toAdd = 0 := by
  obtain ⟨s, hs⟩ := h.exists_diagonal u hu
  refine ⟨s, hs, ?_⟩
  rw [← h.phase_eq, hs, phaseDiff_eq_trace, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    diagonal_mul_submatrix_one_eq_zero (fun x ↦ by simp [h.weight_inl x]), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc,
    diagonal_mul_submatrix_one_eq_zero (fun x ↦ by simp [(h.sign_weight_right x).2])]
  simp

end IsLaplaceDatum

end TauCeti.DiscreteSeries
