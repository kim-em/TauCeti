/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import TauCeti.Algebra.TemperleyLieb.Trace.Radical
public import TauCeti.Algebra.TemperleyLieb.Trace.Star

import TauCeti.Algebra.Ring.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign isomorphism of Temperley–Lieb algebras

Over every commutative ring $`R` and for every loop parameter $`\delta : R`, negating each generator
$`e \delta i \mapsto -e (-\delta) i` reverses the sign of the loop parameter while preserving all
three families of Temperley–Lieb relations:
* $`(-e(-\delta, i)) \cdot (-e(-\delta, i)) = (-\delta) \cdot e(-\delta, i) = \delta \cdot (-e(-\delta, i))`;
* {forward_lean (ns := TauCeti.TemperleyLieb.IsMarkovTrace)}`(-e (-δ) i) * (-e (-δ) j) * (-e (-δ) i) = -e (-δ) i`
  for adjacent indices $`i` and $`j`;
* $`(-e (-\delta) i)` and $`(-e (-\delta) j)` commute for distant indices $`i` and $`j`.

By the universal property {name}`TauCeti.TemperleyLieb.lift`, this defines an $`R`-algebra
isomorphism $`\operatorname{signEquiv}(\delta, n)`, that is
{forward}`TauCeti.TemperleyLieb.signEquiv`, from $`\operatorname{TemperleyLieb}(R, \delta, n)` to
$`\operatorname{TemperleyLieb}(R, -\delta, n)` whose inverse is the same sign-reversal construction
at $`-\delta`. By contrast, any $`R`-algebra homomorphism from
$`\operatorname{TemperleyLieb}(R, \delta, 2)` to $`\operatorname{TemperleyLieb}(R, -\delta, 2)` over
$`R` fixing the generator forces $`2 \cdot \delta = 0`
({forward}`TauCeti.TemperleyLieb.two_mul_eq_zero_of_algHom_e_two`), since distinct scalar multiples
of the two-strand generator are distinct ({name}`TauCeti.TemperleyLieb.smul_left_injective_e_two`).

The sign isomorphism commutes with adding a straight strand
({forward (full := TauCeti.TemperleyLieb.signEquiv_strandIncl)}`signEquiv_strandIncl`), preserves
the augmentation ({forward (full := TauCeti.TemperleyLieb.aug_signEquiv)}`aug_signEquiv`), sends
Jones–Wenzl projections to Jones–Wenzl projections
({forward (full := TauCeti.TemperleyLieb.signEquiv_jonesWenzl)}`signEquiv_jonesWenzl`), and, when
both $`\delta` and $`-\delta` are self-adjoint, commutes with the analytic adjoint
({forward (full := TauCeti.TemperleyLieb.signEquiv_star)}`signEquiv_star`), giving a star-algebra
isomorphism {forward}`TauCeti.TemperleyLieb.signStarAlgEquiv`.

On unnormalized Markov traces, uniqueness ({name}`TauCeti.TemperleyLieb.IsMarkovTrace.unique`)
forces the parity relation
$`\operatorname{tr}'(n, \operatorname{signEquiv}(\delta, n, x)) = (-1)^n \cdot \operatorname{tr}(n, x)`
({forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_signEquiv`), specializing on the spin-model trace
to
$`\operatorname{markovTrace}(-q, \_, \operatorname{signEquiv}(\delta, n, x)) = (-1)^n \cdot \operatorname{markovTrace}(q, \mathit{hq}, x)`
({forward}`TauCeti.TemperleyLieb.markovTrace_neg_signEquiv`). Scaling by the
{name}`Ring.inverse` of $`\delta^n` cancels the $`(-1)^n` factor, so the normalized traces agree
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.inverse_pow_mul_map_signEquiv)}`inverse_pow_mul_map_signEquiv`),
and the trace radicals correspond
({forward (full := TauCeti.TemperleyLieb.IsMarkovTrace.comap_traceRadical_signEquiv)}`comap_traceRadical_signEquiv`),
inducing algebra isomorphisms {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignEquiv`
between the trace-radical quotients that intertwine the quotient strand inclusions.

To avoid transporting types along $`-(-\delta) = \delta` or {forward_lean}`(↑(-δ) : ℂ) = -(↑δ : ℂ)`,
the construction is carried out for any pair of loop parameters with $`\delta + \delta' = 0`
({forward}`TauCeti.TemperleyLieb.signEquivOfAddEqZero`), whose inverse is definitionally the same
construction with $`\delta` and $`\delta'` swapped;
{forward (full := TauCeti.TemperleyLieb.signEquiv)}`signEquiv` is its specialization to
$`\delta' = -\delta`. The compatibilities above hold for
{forward (full := TauCeti.TemperleyLieb.signEquivOfAddEqZero)}`signEquivOfAddEqZero` as well,
together with the induced $`\star`-algebra equivalences
{forward}`TauCeti.TemperleyLieb.signStarAlgEquivOfAddEqZero` and
{forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignStarAlgEquivOfAddEqZero` on the algebras
and on their star-stable trace-radical quotients.

## Main definitions

* {forward}`TauCeti.TemperleyLieb.signEquivOfAddEqZero`: the algebra isomorphism over $`R` from
  $`\operatorname{TemperleyLieb}(R, \delta, n)` to $`\operatorname{TemperleyLieb}(R, \delta', n)`
  sending $`e \delta i` to $`-e \delta' i` when $`\delta + \delta' = 0`.
* $`\operatorname{signEquiv}(\delta, n)` ({forward}`TauCeti.TemperleyLieb.signEquiv`): the algebra
  isomorphism over $`R` from $`\operatorname{TemperleyLieb}(R, \delta, n)` to
  $`\operatorname{TemperleyLieb}(R, -\delta, n)` sending $`e \delta i` to $`-e (-\delta) i`.
* $`\operatorname{signStarAlgEquiv}(\delta, n)` ({forward}`TauCeti.TemperleyLieb.signStarAlgEquiv`):
  {forward (full := TauCeti.TemperleyLieb.signEquiv)}`signEquiv` bundled as a star-algebra
  isomorphism over $`R` from $`\operatorname{TemperleyLieb}(R, \delta, n)` to
  $`\operatorname{TemperleyLieb}(R, -\delta, n)` for self-adjoint $`\delta` and $`-\delta`.
* {forward}`TauCeti.TemperleyLieb.signStarAlgEquivOfAddEqZero`:
  {forward (full := TauCeti.TemperleyLieb.signEquivOfAddEqZero)}`signEquivOfAddEqZero` bundled as a
  star-algebra isomorphism for self-adjoint $`\delta` and $`\delta'`.
* {forward}`TauCeti.TemperleyLieb.signTraceOfAddEqZero`: the signed transport of trace families, a
  linear equivalence preserving Markov traces.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignEquiv`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignEquivOfAddEqZero`: the induced algebra
  isomorphisms between the trace-radical quotients at $`\delta` and $`-\delta` (respectively
  $`\delta'`).
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignStarAlgEquiv`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignStarAlgEquivOfAddEqZero`: the induced
  $`\star`-algebra isomorphisms between star-stable trace-radical quotients.

## Main results

* {forward}`TauCeti.TemperleyLieb.signEquiv_e`, {forward}`TauCeti.TemperleyLieb.signEquiv_symm_e`:
  action on generators.
* {forward}`TauCeti.TemperleyLieb.two_mul_eq_zero_of_algHom_e_two`: an algebra map from
  $`\operatorname{TemperleyLieb}(R, \delta, 2)` to $`\operatorname{TemperleyLieb}(R, -\delta, 2)`
  over $`R` fixing the generator forces $`2 \cdot \delta = 0`.
* {forward}`TauCeti.TemperleyLieb.signEquiv_strandIncl`,
  {forward}`TauCeti.TemperleyLieb.aug_signEquiv`,
  {forward}`TauCeti.TemperleyLieb.signEquiv_jonesWenzl`,
  {forward}`TauCeti.TemperleyLieb.signEquiv_star`: compatibility with strand inclusion,
  augmentation, Jones–Wenzl projections, and the adjoint.
* {forward}`TauCeti.TemperleyLieb.algEquivOfLeOne_signEquiv`,
  {forward}`TauCeti.TemperleyLieb.signEquiv_crossing`: compatibility with the identification with
  $`R` on at most one strand, and negation of the $`e`-coefficient of a Kauffman crossing.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_signEquivOfAddEqZero`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.inverse_pow_mul_map_signEquivOfAddEqZero`: the trace
  transformation laws for
  {forward (full := TauCeti.TemperleyLieb.signEquivOfAddEqZero)}`signEquivOfAddEqZero`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_signEquiv`,
  {forward}`TauCeti.TemperleyLieb.markovTrace_signEquiv`,
  {forward}`TauCeti.TemperleyLieb.markovTrace_neg_signEquiv`: Markov traces transform by $`(-1)^n`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.inverse_pow_mul_map_signEquiv`: invariance of the
  normalized trace $`\operatorname{Ring.inverse}(\delta^n) \cdot \operatorname{tr}(n, x)`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientSignEquiv_quotientStrandIncl`,
  {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientTrace_quotientSignEquiv`: compatibility of
  the quotient sign isomorphism with the tower inclusions and quotient traces.

## References

* V. F. R. Jones, _Index for subfactors_, Invent. Math. 72 (1983), 1–25.
* L. H. Kauffman and S. L. Lins, *Temperley–Lieb Recoupling Theory and Invariants of
  3-Manifolds*, Annals of Mathematics Studies 134, Princeton University Press, 1994.
* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, Facts 4.4.14 (TB6).
-/

public section

namespace TauCeti.TemperleyLieb

section Algebra

variable {R : Type*} [CommRing R]

/-- Auxiliary {lean}`R`-algebra map sending each generator $`e \delta i` to $`-e \delta' i` when
$`\delta + \delta' = 0`. -/
private def signHomOfAddEqZero {δ δ' : R} (h : δ + δ' = 0) (n : ℕ) :
    TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ' n :=
  lift (fun i ↦ -e δ' i)
    (fun i ↦ by
      rw [neg_mul_neg, e_mul_self, smul_neg, eq_neg_of_add_eq_zero_left h, neg_smul, neg_neg])
    (fun hadj ↦ by
      rw [neg_mul_neg, mul_neg, e_mul_e_mul_e hadj])
    (fun hdist ↦ by
      rw [neg_mul_neg, neg_mul_neg, (commute_e hdist).eq])

/-- The *sign isomorphism* between Temperley–Lieb algebras at opposite loop parameters
$`\delta + \delta' = 0`: the {lean}`R`-algebra equivalence sending every generator $`e \delta i` to
$`-e \delta' i`. -/
def signEquivOfAddEqZero {δ δ' : R} (h : δ + δ' = 0) (n : ℕ) :
    TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ' n :=
  AlgEquiv.ofAlgHom (signHomOfAddEqZero h n) (signHomOfAddEqZero (by rwa [add_comm]) n)
    (hom_ext fun i ↦ by simp [signHomOfAddEqZero])
    (hom_ext fun i ↦ by simp [signHomOfAddEqZero])

/-- {name}`signEquivOfAddEqZero` sends each generator {lean}`e δ i` to {lean}`-e δ' i`. -/
@[simp]
theorem signEquivOfAddEqZero_e {δ δ' : R} (h : δ + δ' = 0) {n : ℕ} (i : Fin (n - 1)) :
    signEquivOfAddEqZero h n (e δ i) = -e δ' i := by
  simp [signEquivOfAddEqZero, signHomOfAddEqZero]

/-- The inverse of {name}`signEquivOfAddEqZero` is {name}`signEquivOfAddEqZero` with the parameters
swapped. -/
theorem signEquivOfAddEqZero_symm {δ δ' : R} (h : δ + δ' = 0) (n : ℕ) :
    (signEquivOfAddEqZero h n).symm = signEquivOfAddEqZero (by rwa [add_comm]) n :=
  (rfl)

/-- {lean}`(signEquivOfAddEqZero h n).symm` sends each generator {lean}`e δ' i` to {lean}`-e δ i`.
-/
@[simp]
theorem signEquivOfAddEqZero_symm_e {δ δ' : R} (h : δ + δ' = 0) {n : ℕ} (i : Fin (n - 1)) :
    (signEquivOfAddEqZero h n).symm (e δ' i) = -e δ i :=
  signEquivOfAddEqZero_e (by rwa [add_comm]) i

/-- Applying {name}`signEquivOfAddEqZero` across opposite fibers and back is the identity. -/
@[simp]
theorem signEquivOfAddEqZero_apply_self {δ δ' : R} (h₁ : δ + δ' = 0) (h₂ : δ' + δ = 0)
    {n : ℕ} (x : TemperleyLieb R δ n) :
    signEquivOfAddEqZero h₂ n (signEquivOfAddEqZero h₁ n x) = x :=
  (signEquivOfAddEqZero h₁ n).symm_apply_apply x

/-- The *sign isomorphism* of Temperley–Lieb algebras: negating every generator
$`e \delta i \mapsto -e (-\delta) i` identifies the Temperley–Lieb algebra at loop parameter
{lean}`δ` with that at $`-\delta`. -/
def signEquiv (δ : R) (n : ℕ) : TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R (-δ) n :=
  signEquivOfAddEqZero (add_neg_cancel δ) n

/-- Unfolding {name}`signEquiv` as {lean}`signEquivOfAddEqZero (add_neg_cancel δ)`. -/
theorem signEquiv_def (δ : R) (n : ℕ) :
    signEquiv δ n = signEquivOfAddEqZero (add_neg_cancel δ) n :=
  (rfl)

/-- The sign isomorphism sends each generator {lean}`e δ i` to $`-e (-\delta) i`. -/
@[simp]
theorem signEquiv_e (δ : R) {n : ℕ} (i : Fin (n - 1)) :
    signEquiv δ n (e δ i) = -e (-δ) i :=
  signEquivOfAddEqZero_e (add_neg_cancel δ) i

/-- The inverse sign isomorphism sends each generator {lean}`e (-δ) i` to {lean}`-e δ i`. -/
@[simp]
theorem signEquiv_symm_e (δ : R) {n : ℕ} (i : Fin (n - 1)) :
    (signEquiv δ n).symm (e (-δ) i) = -e δ i :=
  signEquivOfAddEqZero_symm_e (add_neg_cancel δ) i

/-- The sign isomorphism is the unique {lean}`R`-algebra homomorphism negating every generator. -/
theorem eq_signEquiv_of_map_e {δ : R} {n : ℕ}
    {F : TemperleyLieb R δ n →ₐ[R] TemperleyLieb R (-δ) n}
    (hF : ∀ i, F (e δ i) = -e (-δ) i) :
    F = (signEquiv δ n).toAlgHom :=
  hom_ext fun i ↦ by simp [hF]

/-- Already on two strands, an {lean}`R`-homogeneous multiplicative map sending {lean}`e δ i` to
{lean}`e (-δ) i` without negating it forces $`\delta = -\delta`. -/
theorem eq_neg_self_of_map_e_two {δ : R}
    {f : TemperleyLieb R δ 2 → TemperleyLieb R (-δ) 2}
    (hsmul : ∀ (r : R) x, f (r • x) = r • f x)
    (hmul : ∀ x y, f (x * y) = f x * f y)
    (i : Fin (2 - 1)) (he : f (e δ i) = e (-δ) i) : δ = -δ := by
  apply smul_left_injective_e_two (δ := -δ) i
  have h := hmul (e δ i) (e δ i)
  rw [e_mul_self, hsmul, he, e_mul_self] at h
  exact h

/-- Any {lean}`R`-algebra homomorphism {lean}`TemperleyLieb R δ 2 →ₐ[R] TemperleyLieb R (-δ) 2`
fixing the two-strand generator forces $`2 \cdot \delta = 0`. In particular, when
$`2 \cdot \delta \ne 0`, no {lean}`R`-algebra homomorphism
{lean}`TemperleyLieb R δ 2 →ₐ[R] TemperleyLieb R (-δ) 2` fixes the two-strand generator. -/
theorem two_mul_eq_zero_of_algHom_e_two {δ : R}
    (F : TemperleyLieb R δ 2 →ₐ[R] TemperleyLieb R (-δ) 2)
    (i : Fin (2 - 1)) (he : F (e δ i) = e (-δ) i) : 2 * δ = 0 := by
  have h := eq_neg_self_of_map_e_two (map_smul F) (map_mul F) i he
  linear_combination h

/-- The sign isomorphism commutes with adding a straight strand, as algebra homomorphisms. -/
theorem signEquiv_comp_strandIncl (δ : R) (n : ℕ) :
    (signEquiv δ (n + 2)).toAlgHom.comp strandIncl =
      strandIncl.comp (signEquiv δ (n + 1)).toAlgHom :=
  hom_ext fun i ↦ by simp

/-- The sign isomorphism commutes with adding a straight strand. -/
@[simp]
theorem signEquiv_strandIncl (δ : R) {n : ℕ} (x : TemperleyLieb R δ (n + 1)) :
    signEquiv δ (n + 2) (strandIncl x) = strandIncl (signEquiv δ (n + 1) x) :=
  DFunLike.congr_fun (signEquiv_comp_strandIncl δ n) x

/-- The sign isomorphism commutes with {name}`strandInclAll` at every level $`n \ge 0`. -/
@[simp]
theorem signEquiv_strandInclAll (δ : R) (n : ℕ) (x : TemperleyLieb R δ n) :
    signEquiv δ (n + 1) (strandInclAll n x) = strandInclAll n (signEquiv δ n x) := by
  cases n with
  | zero => rw [eq_algebraMap_aug_of_le_one (Nat.zero_le 1) x]; simp
  | succ n => simp

/-- The inverse sign isomorphism commutes with adding a straight strand. -/
@[simp]
theorem signEquiv_symm_strandIncl (δ : R) {n : ℕ} (x : TemperleyLieb R (-δ) (n + 1)) :
    (signEquiv δ (n + 2)).symm (strandIncl x) = strandIncl ((signEquiv δ (n + 1)).symm x) := by
  apply (signEquiv δ (n + 2)).injective
  simp

/-- Composing the augmentation with the sign isomorphism recovers the augmentation. -/
theorem aug_comp_signEquiv (δ : R) (n : ℕ) :
    aug.comp (signEquiv δ n).toAlgHom = aug :=
  hom_ext fun i ↦ by simp

/-- The sign isomorphism preserves the augmentation. -/
@[simp]
theorem aug_signEquiv (δ : R) {n : ℕ} (x : TemperleyLieb R δ n) :
    aug (signEquiv δ n x) = aug x :=
  DFunLike.congr_fun (aug_comp_signEquiv δ n) x

/-- The inverse sign isomorphism preserves the augmentation. -/
@[simp]
theorem aug_signEquiv_symm (δ : R) {n : ℕ} (x : TemperleyLieb R (-δ) n) :
    aug ((signEquiv δ n).symm x) = aug x := by
  simpa using (aug_signEquiv δ ((signEquiv δ n).symm x)).symm

/-- The sign isomorphism sends the Jones–Wenzl projection at {lean}`δ` to the Jones–Wenzl projection
at $`-\delta`, over every commutative ring and with no invertibility assumption on the quantum
integers. -/
@[simp]
theorem signEquiv_jonesWenzl (δ : R) :
    ∀ n : ℕ, signEquiv δ n (jonesWenzl δ n) = jonesWenzl (-δ) n
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have hneg_sq : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
      rw [← mul_pow]
      simp
    have hcoeff :
        qInt R (-δ) (m + 1) * Ring.inverse (qInt R (-δ) (m + 2)) =
          -(qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) := by
      rw [qInt_neg δ (m + 1), qInt_neg δ (m + 2), ringInverse_neg_one_pow_mul]
      simp only [pow_succ]
      linear_combination -(qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) * hneg_sq
    simp [jonesWenzl_add_two, signEquiv_jonesWenzl δ (m + 1), hcoeff]

/-- The inverse sign isomorphism sends the Jones–Wenzl projection at $`-\delta` to that at
{lean}`δ`. -/
@[simp]
theorem signEquiv_symm_jonesWenzl (δ : R) (n : ℕ) :
    (signEquiv δ n).symm (jonesWenzl (-δ) n) = jonesWenzl δ n :=
  (signEquiv δ n).symm_apply_eq.2 (signEquiv_jonesWenzl δ n).symm

/-- On at most one strand, {name}`signEquiv` commutes with the identification with {lean}`R`. -/
theorem algEquivOfLeOne_signEquiv (δ : R) {n : ℕ} (hn : n ≤ 1) (x : TemperleyLieb R δ n) :
    algEquivOfLeOne (-δ) hn (signEquiv δ n x) = algEquivOfLeOne δ hn x := by
  simp

/-- {name}`signEquiv` negates the second coefficient of a Kauffman crossing. -/
theorem signEquiv_crossing (δ α β : R) {n : ℕ} (i : Fin (n - 1)) :
    signEquiv δ n (crossing δ α β i) = crossing (-δ) α (-β) i := by
  simp [crossing_def]

/-! ### Opposite loop parameters $`\delta + \delta' = 0` -/

/-- {name}`signEquivOfAddEqZero` commutes with adding a straight strand. -/
@[simp]
theorem signEquivOfAddEqZero_strandIncl {δ δ' : R} (h : δ + δ' = 0) {n : ℕ}
    (x : TemperleyLieb R δ (n + 1)) :
    signEquivOfAddEqZero h (n + 2) (strandIncl x) =
      strandIncl (signEquivOfAddEqZero h (n + 1) x) := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact signEquiv_strandIncl δ x

/-- {name}`signEquivOfAddEqZero` commutes with {name}`strandInclAll` at every level $`n \ge 0`. -/
@[simp]
theorem signEquivOfAddEqZero_strandInclAll {δ δ' : R} (h : δ + δ' = 0) (n : ℕ)
    (x : TemperleyLieb R δ n) :
    signEquivOfAddEqZero h (n + 1) (strandInclAll n x) =
      strandInclAll n (signEquivOfAddEqZero h n x) := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact signEquiv_strandInclAll δ n x

/-- {name}`signEquivOfAddEqZero` preserves the augmentation. -/
@[simp]
theorem aug_signEquivOfAddEqZero {δ δ' : R} (h : δ + δ' = 0) {n : ℕ}
    (x : TemperleyLieb R δ n) :
    aug (signEquivOfAddEqZero h n x) = aug x := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact aug_signEquiv δ x

/-- On at most one strand, {name}`signEquivOfAddEqZero` commutes with the identification with
{lean}`R`. -/
theorem algEquivOfLeOne_signEquivOfAddEqZero {δ δ' : R} (h : δ + δ' = 0) {n : ℕ} (hn : n ≤ 1)
    (x : TemperleyLieb R δ n) :
    algEquivOfLeOne δ' hn (signEquivOfAddEqZero h n x) = algEquivOfLeOne δ hn x := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact algEquivOfLeOne_signEquiv δ hn x

/-- {name}`signEquivOfAddEqZero` negates the second coefficient of a Kauffman crossing. -/
theorem signEquivOfAddEqZero_crossing {δ δ' : R} (h : δ + δ' = 0) (α β : R) {n : ℕ}
    (i : Fin (n - 1)) :
    signEquivOfAddEqZero h n (crossing δ α β i) = crossing δ' α (-β) i := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact signEquiv_crossing δ α β i

/-- {name}`signEquivOfAddEqZero` carries the Jones–Wenzl projection at {lean}`δ` to the Jones–Wenzl
projection at {lean}`δ'`, with no invertibility assumption on the quantum integers. -/
@[simp]
theorem signEquivOfAddEqZero_jonesWenzl {δ δ' : R} (h : δ + δ' = 0) (n : ℕ) :
    signEquivOfAddEqZero h n (jonesWenzl δ n) = jonesWenzl δ' n := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact signEquiv_jonesWenzl δ n

end Algebra

section Star

variable {R : Type*} [CommRing R] [StarRing R] {δ : R}
  [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint (-δ))]

/-- When {lean}`δ` and $`-\delta` are self-adjoint, the sign isomorphism commutes with the analytic
adjoint: $`-e (-\delta) i` is self-adjoint for every generator $`e (-\delta) i`. -/
@[simp]
theorem signEquiv_star {n : ℕ} (x : TemperleyLieb R δ n) :
    signEquiv δ n (star x) = star (signEquiv δ n x) :=
  map_star_iff (F := (signEquiv δ n).toAlgHom) |>.mpr
    (fun i ↦ by simpa using (isSelfAdjoint_e i).neg) x

/-- When {lean}`δ` and $`-\delta` are self-adjoint, the inverse sign isomorphism commutes with the
analytic adjoint. -/
@[simp]
theorem signEquiv_symm_star {n : ℕ} (x : TemperleyLieb R (-δ) n) :
    (signEquiv δ n).symm (star x) = star ((signEquiv δ n).symm x) := by
  apply (signEquiv δ n).injective
  simp

section Apply

variable (δ)

/-- The sign isomorphism bundled as a star-algebra equivalence
{lean}`TemperleyLieb R δ n ≃⋆ₐ[R] TemperleyLieb R (-δ) n`, for self-adjoint {lean}`δ` and
$`-\delta`. -/
def signStarAlgEquiv (n : ℕ) : TemperleyLieb R δ n ≃⋆ₐ[R] TemperleyLieb R (-δ) n :=
  StarAlgEquiv.ofAlgEquiv (signEquiv δ n) fun x ↦ signEquiv_star x

/-- Applying {name}`signStarAlgEquiv` agrees with {name}`signEquiv`. -/
@[simp]
theorem signStarAlgEquiv_apply {n : ℕ} (x : TemperleyLieb R δ n) :
    signStarAlgEquiv δ n x = signEquiv δ n x := by
  rw [signStarAlgEquiv, StarAlgEquiv.ofAlgEquiv_apply]

/-- Applying the inverse of {name}`signStarAlgEquiv` agrees with {lean}`(signEquiv δ n).symm`. -/
@[simp]
theorem signStarAlgEquiv_symm_apply {n : ℕ} (x : TemperleyLieb R (-δ) n) :
    (signStarAlgEquiv δ n).symm x = (signEquiv δ n).symm x := by
  rw [StarAlgEquiv.symm_apply_eq, signStarAlgEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The underlying algebra equivalence of {name}`signStarAlgEquiv` is {name}`signEquiv`. -/
@[simp]
theorem toAlgEquiv_signStarAlgEquiv (n : ℕ) :
    (signStarAlgEquiv δ n).toAlgEquiv = signEquiv δ n := by
  rw [signStarAlgEquiv, StarAlgEquiv.toAlgEquiv_ofAlgEquiv]

end Apply

end Star

section StarAddEqZero

variable {R : Type*} [CommRing R] [StarRing R] {δ δ' : R}
  [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint δ')]

/-- At self-adjoint opposite loop parameters $`\delta + \delta' = 0`, {name}`signEquivOfAddEqZero`
commutes with the analytic adjoint. -/
@[simp]
theorem signEquivOfAddEqZero_star (h : δ + δ' = 0) {n : ℕ} (x : TemperleyLieb R δ n) :
    signEquivOfAddEqZero h n (star x) = star (signEquivOfAddEqZero h n x) := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact signEquiv_star x

/-- The *sign $`\star`-algebra isomorphism* between Temperley–Lieb algebras at self-adjoint opposite
loop parameters $`\delta + \delta' = 0`. -/
def signStarAlgEquivOfAddEqZero (h : δ + δ' = 0) (n : ℕ) :
    TemperleyLieb R δ n ≃⋆ₐ[R] TemperleyLieb R δ' n :=
  StarAlgEquiv.ofAlgEquiv (signEquivOfAddEqZero h n) (signEquivOfAddEqZero_star h)

/-- Coercing {name}`signStarAlgEquivOfAddEqZero` to an algebra equivalence recovers
{name}`signEquivOfAddEqZero`. -/
@[simp]
theorem toAlgEquiv_signStarAlgEquivOfAddEqZero (h : δ + δ' = 0) (n : ℕ) :
    (signStarAlgEquivOfAddEqZero h n).toAlgEquiv = signEquivOfAddEqZero h n :=
  (rfl)

/-- Evaluation of {name}`signStarAlgEquivOfAddEqZero` agrees with {name}`signEquivOfAddEqZero`. -/
@[simp]
theorem signStarAlgEquivOfAddEqZero_apply (h : δ + δ' = 0) (n : ℕ) (x : TemperleyLieb R δ n) :
    signStarAlgEquivOfAddEqZero h n x = signEquivOfAddEqZero h n x :=
  (rfl)

/-- The inverse of {name}`signStarAlgEquivOfAddEqZero` is {name}`signStarAlgEquivOfAddEqZero` with
the parameters swapped. -/
theorem signStarAlgEquivOfAddEqZero_symm (h : δ + δ' = 0) (n : ℕ) :
    (signStarAlgEquivOfAddEqZero h n).symm =
      signStarAlgEquivOfAddEqZero (by rwa [add_comm]) n :=
  (rfl)

end StarAddEqZero

section SignTrace

variable {R : Type*} [CommRing R]

/-- The *signed transport of trace families* between opposite loop parameters
$`\delta + \delta' = 0`: the linear equivalence sending a family $`\operatorname{tr}'` at {lean}`δ'`
to $`n \mapsto (-1)^n \cdot (tr' n \circ s)`, where $`s` is {lean}`signEquivOfAddEqZero h` evaluated
at $`n`. It carries Markov traces to Markov traces ({forward}`IsMarkovTrace.signTraceOfAddEqZero`).
-/
def signTraceOfAddEqZero {δ δ' : R} (h : δ + δ' = 0) :
    (∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R) ≃ₗ[R] (∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) where
  toFun tr n := (-1 : R) ^ n • (tr n ∘ₗ (signEquivOfAddEqZero h n).toLinearMap)
  invFun tr n := (-1 : R) ^ n • (tr n ∘ₗ (signEquivOfAddEqZero h n).symm.toLinearMap)
  left_inv tr := by ext n x; simp [← mul_assoc, ← mul_pow]
  right_inv tr := by ext n x; simp [← mul_assoc, ← mul_pow]
  map_add' tr₁ tr₂ := by ext n x; simp [mul_add]
  map_smul' r tr := by ext n x; simp [mul_left_comm]

/-- Evaluation of the signed transport of a trace family. -/
@[simp]
theorem signTraceOfAddEqZero_apply {δ δ' : R} (h : δ + δ' = 0)
    (tr : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R) {n : ℕ} (x : TemperleyLieb R δ n) :
    signTraceOfAddEqZero h tr n x = (-1 : R) ^ n * tr n (signEquivOfAddEqZero h n x) :=
  (rfl)

/-- Evaluation of the inverse signed transport of a trace family. -/
@[simp]
theorem signTraceOfAddEqZero_symm_apply {δ δ' : R} (h : δ + δ' = 0)
    (tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R) {n : ℕ} (x : TemperleyLieb R δ' n) :
    (signTraceOfAddEqZero h).symm tr n x =
      (-1 : R) ^ n * tr n ((signEquivOfAddEqZero h n).symm x) :=
  (rfl)

end SignTrace

namespace IsMarkovTrace

section Trace

variable {R : Type*} [CommRing R] {δ : R}

private theorem neg_one_pow_smul_comp_aux {δ δ' : R} (h : δ' = -δ)
    {F : ∀ n : ℕ, TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ' n}
    (he : ∀ (n : ℕ) (i : Fin (n - 1)), F n (e δ i) = -e δ' i)
    (hstrand : ∀ (n : ℕ) (x : TemperleyLieb R δ (n + 1)),
      F (n + 2) (strandIncl x) = strandIncl (F (n + 1) x))
    {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}
    (htr' : IsMarkovTrace R δ' tr') :
    IsMarkovTrace R δ (fun n ↦ (-1 : R) ^ n • (tr' n).comp (F n).toLinearMap) where
  map_one n := by
    simp [htr'.map_one, h, ← mul_pow]
  map_mul_comm n x y := by
    simp [htr'.map_mul_comm]
  map_strandIncl n x := by
    simp [hstrand, htr'.map_strandIncl, h, pow_succ]
    ring
  map_strandIncl_mul_e_last n x := by
    simp [hstrand, he, htr'.map_strandIncl_mul_e_last, pow_succ]

/-- Pulling back a Markov trace at $`-\delta` along {name}`signEquiv` and scaling level $`n` by
$`(-1)^n` produces a Markov trace at {lean}`δ`. -/
theorem neg_one_pow_smul_comp_signEquiv {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr' : IsMarkovTrace R (-δ) tr') :
    IsMarkovTrace R δ (fun n ↦ (-1 : R) ^ n • (tr' n).comp (signEquiv δ n).toLinearMap) :=
  neg_one_pow_smul_comp_aux rfl (fun _ ↦ signEquiv_e δ) (fun _ ↦ signEquiv_strandIncl δ) htr'

/-- Pushing forward a Markov trace at {lean}`δ` along {name}`signEquiv` and scaling level $`n` by
$`(-1)^n` produces a Markov trace at $`-\delta`. -/
theorem neg_one_pow_smul_comp_signEquiv_symm {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) :
    IsMarkovTrace R (-δ)
      (fun n ↦ (-1 : R) ^ n • (tr n).comp (signEquiv δ n).symm.toLinearMap) :=
  neg_one_pow_smul_comp_aux (neg_neg δ).symm (fun _ ↦ signEquiv_symm_e δ)
    (fun _ ↦ signEquiv_symm_strandIncl δ) htr

/-- *Sign transformation of Markov traces.* For Markov traces {lean}`tr` at {lean}`δ` and
{lean}`tr'` at $`-\delta`, the sign isomorphism multiplies the trace on {lean}`n` strands by
$`(-1)^n`. -/
theorem map_signEquiv {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') {n : ℕ}
    (x : TemperleyLieb R δ n) :
    tr' n (signEquiv δ n x) = (-1) ^ n * tr n x := by
  have heq := LinearMap.congr_fun
    (congrFun (htr'.unique htr.neg_one_pow_smul_comp_signEquiv_symm) n) (signEquiv δ n x)
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply, smul_eq_mul] using heq

/-- *Sign transformation of Markov traces* along the inverse sign isomorphism. -/
theorem map_signEquiv_symm {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') {n : ℕ}
    (x : TemperleyLieb R (-δ) n) :
    tr n ((signEquiv δ n).symm x) = (-1) ^ n * tr' n x := by
  have heq := LinearMap.congr_fun
    (congrFun (htr.unique htr'.neg_one_pow_smul_comp_signEquiv) n) ((signEquiv δ n).symm x)
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply, smul_eq_mul] using heq

/-- *Invariance of the normalized Markov trace* under the sign isomorphism: scaling the unnormalized
trace on {lean}`n` strands by {lean}`Ring.inverse (δ ^ n)` cancels the $`(-1)^n` sign factor, over
every commutative ring. -/
theorem inverse_pow_mul_map_signEquiv {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') {n : ℕ}
    (x : TemperleyLieb R δ n) :
    Ring.inverse ((-δ) ^ n) * tr' n (signEquiv δ n x) = Ring.inverse (δ ^ n) * tr n x := by
  rw [neg_pow, ringInverse_neg_one_pow_mul, htr.map_signEquiv htr', mul_mul_mul_comm, ← mul_pow]
  simp

end Trace

section Star

variable {R : Type*} [CommRing R] [StarRing R] {δ : R}
  [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint (-δ))]

/-- The sign isomorphism multiplies the Hermitian sesquilinear trace form on {lean}`n` strands by
$`(-1)^n`. -/
theorem traceSesqForm_signEquiv {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') {n : ℕ}
    (x y : TemperleyLieb R δ n) :
    (tr' n).traceSesqForm (signEquiv δ n x) (signEquiv δ n y) =
      (-1) ^ n * (tr n).traceSesqForm x y := by
  simp only [LinearMap.traceSesqForm_apply, ← signEquiv_star, ← map_mul,
    htr.map_signEquiv htr']

/-- The sign isomorphism preserves the normalized Hermitian square
{lean}`Ring.inverse (δ ^ n) * tr n (star x * x)`. -/
theorem inverse_pow_mul_map_star_signEquiv_mul_signEquiv
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') {n : ℕ}
    (x : TemperleyLieb R δ n) :
    Ring.inverse ((-δ) ^ n) * tr' n (star (signEquiv δ n x) * signEquiv δ n x) =
      Ring.inverse (δ ^ n) * tr n (star x * x) := by
  rw [← signEquiv_star, ← map_mul, htr.inverse_pow_mul_map_signEquiv htr']

end Star

section Radical

variable {R : Type*} [CommRing R] {δ : R}
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
  {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
  (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr')

/-- The sign isomorphism preserves and reflects membership in the trace radical, since $`(-1)^n`
is a unit in every commutative ring. -/
theorem signEquiv_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R δ n) :
    signEquiv δ n x ∈ htr'.traceRadical n ↔ x ∈ htr.traceRadical n := by
  simp only [mem_traceRadical_iff]
  rw [← (signEquiv δ n).toEquiv.forall_congr_right]
  simp only [AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_mul, htr.map_signEquiv htr',
    (isUnit_one.neg.pow n).mul_right_eq_zero]

/-- The inverse sign isomorphism preserves and reflects membership in the trace radical. -/
theorem signEquiv_symm_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R (-δ) n) :
    (signEquiv δ n).symm x ∈ htr.traceRadical n ↔ x ∈ htr'.traceRadical n := by
  simpa using (htr.signEquiv_mem_traceRadical_iff htr' ((signEquiv δ n).symm x)).symm

/-- Pulling back the trace radical at $`-\delta` along {name}`signEquiv` yields the trace radical at
{lean}`δ`. -/
theorem comap_traceRadical_signEquiv (n : ℕ) :
    Ideal.comap (signEquiv δ n : TemperleyLieb R δ n →+* TemperleyLieb R (-δ) n)
      (htr'.traceRadical n) = htr.traceRadical n :=
  Ideal.ext fun x ↦ htr.signEquiv_mem_traceRadical_iff htr' x

/-- Mapping the trace radical at {lean}`δ` forward along {name}`signEquiv` yields the trace radical
at $`-\delta`. -/
theorem map_traceRadical_signEquiv (n : ℕ) :
    Ideal.map (signEquiv δ n : TemperleyLieb R δ n →+* TemperleyLieb R (-δ) n)
      (htr.traceRadical n) = htr'.traceRadical n := by
  rw [← htr.comap_traceRadical_signEquiv htr' n,
    Ideal.map_comap_of_surjective (signEquiv δ n : TemperleyLieb R δ n →+* TemperleyLieb R (-δ) n)
      (signEquiv δ n).surjective]

/-- The algebra isomorphism between the trace-radical quotients at {lean}`δ` and $`-\delta` induced
by {name}`TauCeti.TemperleyLieb.signEquiv`. -/
def quotientSignEquiv (n : ℕ) : htr.Quotient n ≃ₐ[R] htr'.Quotient n :=
  Ideal.quotientEquivAlg _ _ (signEquiv δ n) (htr.map_traceRadical_signEquiv htr' n).symm

/-- {name}`quotientSignEquiv` acts on quotient classes by applying {name}`signEquiv` to
representatives. -/
@[simp]
theorem quotientSignEquiv_mk (n : ℕ) (x : TemperleyLieb R δ n) :
    htr.quotientSignEquiv htr' n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      Ideal.Quotient.mk (htr'.traceRadical n) (signEquiv δ n x) := by
  rw [quotientSignEquiv, Ideal.quotientEquivAlg_mk]

/-- The inverse of {name}`quotientSignEquiv` acts on quotient classes by applying
{lean}`(signEquiv δ n).symm` to representatives. -/
@[simp]
theorem quotientSignEquiv_symm_mk (n : ℕ) (x : TemperleyLieb R (-δ) n) :
    (htr.quotientSignEquiv htr' n).symm (Ideal.Quotient.mk (htr'.traceRadical n) x) =
      Ideal.Quotient.mk (htr.traceRadical n) ((signEquiv δ n).symm x) := by
  rw [quotientSignEquiv, Ideal.quotientEquivAlg_symm, Ideal.quotientEquivAlg_mk]

/-- The quotient sign isomorphisms commute with the strand maps {name}`quotientStrandIncl`
between trace-radical quotients. -/
@[simp]
theorem quotientSignEquiv_quotientStrandIncl (n : ℕ) (x : htr.Quotient n) :
    htr.quotientSignEquiv htr' (n + 1) (htr.quotientStrandIncl n x) =
      htr'.quotientStrandIncl n (htr.quotientSignEquiv htr' n x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- The inverse quotient sign isomorphisms commute with {name}`quotientStrandIncl`. -/
@[simp]
theorem quotientSignEquiv_symm_quotientStrandIncl (n : ℕ) (x : htr'.Quotient n) :
    (htr.quotientSignEquiv htr' (n + 1)).symm (htr'.quotientStrandIncl n x) =
      htr.quotientStrandIncl n ((htr.quotientSignEquiv htr' n).symm x) :=
  (htr.quotientSignEquiv htr' (n + 1)).injective (by
    rw [htr.quotientSignEquiv_quotientStrandIncl, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply])

/-- On the trace-radical quotients, {name}`quotientSignEquiv` multiplies
{name (full := LinearMap.quotientTrace)}`quotientTrace` by $`(-1)^n`. -/
@[simp]
theorem quotientTrace_quotientSignEquiv (n : ℕ) (x : htr.Quotient n) :
    (tr' n).quotientTrace (htr'.map_mul_comm n) (htr.quotientSignEquiv htr' n x) =
      (-1) ^ n * (tr n).quotientTrace (htr.map_mul_comm n) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [htr.map_signEquiv htr']

/-- On the trace-radical quotients, {name}`quotientSignEquiv` preserves the normalized trace
{lean}`Ring.inverse (δ ^ n)` times {name (full := LinearMap.quotientTrace)}`quotientTrace`. -/
theorem inverse_pow_mul_quotientTrace_quotientSignEquiv (n : ℕ) (x : htr.Quotient n) :
    Ring.inverse ((-δ) ^ n) *
        (tr' n).quotientTrace (htr'.map_mul_comm n) (htr.quotientSignEquiv htr' n x) =
      Ring.inverse (δ ^ n) * (tr n).quotientTrace (htr.map_mul_comm n) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using htr.inverse_pow_mul_map_signEquiv htr' x

end Radical

section AddEqZero

/-! #### Opposite loop parameters $`\delta + \delta' = 0` -/

variable {R : Type*} [CommRing R] {δ δ' : R}
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
  {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}

/-- Pulling a Markov trace at {lean}`δ'` back along {name}`signEquivOfAddEqZero` with the levelwise
sign $`(-1)^n` gives a Markov trace at {lean}`δ` whenever $`\delta + \delta' = 0`. -/
theorem neg_one_pow_smul_comp_signEquivOfAddEqZero (htr' : IsMarkovTrace R δ' tr')
    (h : δ + δ' = 0) :
    IsMarkovTrace R δ
      (fun n ↦ (-1 : R) ^ n • (tr' n).comp (signEquivOfAddEqZero h n).toLinearMap) := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact htr'.neg_one_pow_smul_comp_signEquiv

/-- The signed transport {name}`signTraceOfAddEqZero` of a Markov trace family is again a Markov
trace family, including at zero loop parameter. -/
theorem signTraceOfAddEqZero (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) :
    IsMarkovTrace R δ (TemperleyLieb.signTraceOfAddEqZero h tr') :=
  htr'.neg_one_pow_smul_comp_signEquivOfAddEqZero h

/-- *Sign transformation of Markov traces.* If {lean}`tr` and {lean}`tr'` are Markov traces at
opposite loop parameters $`\delta + \delta' = 0`, then
{lean}`tr' n (signEquivOfAddEqZero h n x) = (-1) ^ n * tr n x`. -/
theorem map_signEquivOfAddEqZero (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr')
    (h : δ + δ' = 0) {n : ℕ} (x : TemperleyLieb R δ n) :
    tr' n (signEquivOfAddEqZero h n x) = (-1) ^ n * tr n x := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact htr.map_signEquiv htr' x

/-- *Invariance of the normalized Markov trace* under {name}`signEquivOfAddEqZero`, over every
commutative ring and with no invertibility assumption on {lean}`δ`. -/
theorem inverse_pow_mul_map_signEquivOfAddEqZero (htr : IsMarkovTrace R δ tr)
    (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) {n : ℕ} (x : TemperleyLieb R δ n) :
    Ring.inverse (δ' ^ n) * tr' n (signEquivOfAddEqZero h n x) =
      Ring.inverse (δ ^ n) * tr n x := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact htr.inverse_pow_mul_map_signEquiv htr' x

/-- *Invariance of the normalized Hermitian trace form* under {name}`signEquivOfAddEqZero`. -/
theorem inverse_pow_mul_map_star_signEquivOfAddEqZero_mul_signEquivOfAddEqZero [StarRing R]
    [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint δ')]
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) {n : ℕ}
    (x : TemperleyLieb R δ n) :
    Ring.inverse (δ' ^ n) *
        tr' n (star (signEquivOfAddEqZero h n x) * signEquivOfAddEqZero h n x) =
      Ring.inverse (δ ^ n) * tr n (star x * x) := by
  rw [← signEquivOfAddEqZero_star, ← map_mul, htr.inverse_pow_mul_map_signEquivOfAddEqZero htr' h]

variable (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0)

/-- {name}`signEquivOfAddEqZero` preserves and reflects membership in the trace radical. -/
theorem signEquivOfAddEqZero_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R δ n) :
    signEquivOfAddEqZero h n x ∈ htr'.traceRadical n ↔ x ∈ htr.traceRadical n := by
  obtain rfl := eq_neg_of_add_eq_zero_right h
  exact htr.signEquiv_mem_traceRadical_iff htr' x

/-- Pulling back the trace radical at {lean}`δ'` along {name}`signEquivOfAddEqZero` gives the trace
radical at {lean}`δ`. -/
theorem comap_traceRadical_signEquivOfAddEqZero (n : ℕ) :
    Ideal.comap (signEquivOfAddEqZero h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n)
        (htr'.traceRadical n) = htr.traceRadical n :=
  Ideal.ext fun x ↦ htr.signEquivOfAddEqZero_mem_traceRadical_iff htr' h x

/-- Pushing forward the trace radical at {lean}`δ` along {name}`signEquivOfAddEqZero` gives the
trace radical at {lean}`δ'`. -/
theorem map_traceRadical_signEquivOfAddEqZero (n : ℕ) :
    Ideal.map (signEquivOfAddEqZero h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n)
        (htr.traceRadical n) = htr'.traceRadical n := by
  rw [← htr.comap_traceRadical_signEquivOfAddEqZero htr' h n]
  exact Ideal.map_comap_of_surjective _ (signEquivOfAddEqZero h n).surjective _

/-- The *sign isomorphism on trace-radical quotients* for opposite loop parameters
$`\delta + \delta' = 0`. -/
def quotientSignEquivOfAddEqZero (n : ℕ) : htr.Quotient n ≃ₐ[R] htr'.Quotient n :=
  Ideal.quotientEquivAlg _ _ (signEquivOfAddEqZero h n)
    (htr.map_traceRadical_signEquivOfAddEqZero htr' h n).symm

/-- {name}`quotientSignEquivOfAddEqZero` acts on quotient classes via {name}`signEquivOfAddEqZero`.
-/
@[simp]
theorem quotientSignEquivOfAddEqZero_mk (n : ℕ) (x : TemperleyLieb R δ n) :
    htr.quotientSignEquivOfAddEqZero htr' h n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      Ideal.Quotient.mk (htr'.traceRadical n) (signEquivOfAddEqZero h n x) := by
  rw [quotientSignEquivOfAddEqZero, Ideal.quotientEquivAlg_mk]

/-- {name}`quotientSignEquivOfAddEqZero` intertwines the quotient strand maps
{name}`quotientStrandIncl`. -/
@[simp]
theorem quotientSignEquivOfAddEqZero_quotientStrandIncl (n : ℕ) (q : htr.Quotient n) :
    htr.quotientSignEquivOfAddEqZero htr' h (n + 1) (htr.quotientStrandIncl n q) =
      htr'.quotientStrandIncl n (htr.quotientSignEquivOfAddEqZero htr' h n q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp

/-- {name}`quotientSignEquivOfAddEqZero` scales
{name (full := LinearMap.quotientTrace)}`quotientTrace` by $`(-1)^n`. -/
@[simp]
theorem quotientTrace_quotientSignEquivOfAddEqZero (n : ℕ) (q : htr.Quotient n) :
    (tr' n).quotientTrace (htr'.map_mul_comm n) (htr.quotientSignEquivOfAddEqZero htr' h n q) =
      (-1) ^ n * (tr n).quotientTrace (htr.map_mul_comm n) q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [htr.map_signEquivOfAddEqZero htr' h]

end AddEqZero

section QuotientStar

variable {R : Type*} [CommRing R] [StarRing R]

/-- The *sign $`\star`-algebra isomorphism on trace-radical quotients* for self-adjoint opposite
loop parameters $`\delta + \delta' = 0`. -/
def quotientSignStarAlgEquivOfAddEqZero {δ δ' : R} [Fact (IsSelfAdjoint δ)]
    [Fact (IsSelfAdjoint δ')] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar] :
    htr.Quotient n ≃⋆ₐ[R] htr'.Quotient n :=
  Ideal.quotientEquivStarAlg _ _ (signStarAlgEquivOfAddEqZero h n)
    (htr.map_traceRadical_signEquivOfAddEqZero htr' h n).symm

/-- Forgetting the star structure on {name}`quotientSignStarAlgEquivOfAddEqZero` recovers
{name}`quotientSignEquivOfAddEqZero`. -/
@[simp]
theorem toAlgEquiv_quotientSignStarAlgEquivOfAddEqZero {δ δ' : R} [Fact (IsSelfAdjoint δ)]
    [Fact (IsSelfAdjoint δ')] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar] :
    (htr.quotientSignStarAlgEquivOfAddEqZero htr' h n).toAlgEquiv =
      htr.quotientSignEquivOfAddEqZero htr' h n :=
  Ideal.toAlgEquiv_quotientEquivStarAlg _ _ _ _

/-- Evaluation of {name}`quotientSignStarAlgEquivOfAddEqZero` agrees with
{name}`quotientSignEquivOfAddEqZero`. -/
@[simp]
theorem quotientSignStarAlgEquivOfAddEqZero_apply {δ δ' : R} [Fact (IsSelfAdjoint δ)]
    [Fact (IsSelfAdjoint δ')] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : δ + δ' = 0) (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar]
    (q : htr.Quotient n) :
    htr.quotientSignStarAlgEquivOfAddEqZero htr' h n q =
      htr.quotientSignEquivOfAddEqZero htr' h n q :=
  Ideal.quotientEquivStarAlg_apply _ _ _ _ q

/-- The *sign $`\star`-algebra isomorphism on trace-radical quotients* between {lean}`δ` and
$`-\delta`.
-/
def quotientSignStarAlgEquiv {δ : R} [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint (-δ))]
    {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar] :
    htr.Quotient n ≃⋆ₐ[R] htr'.Quotient n :=
  htr.quotientSignStarAlgEquivOfAddEqZero htr' (add_neg_cancel δ) n

/-- Forgetting the star structure on {name}`quotientSignStarAlgEquiv` recovers
{name}`quotientSignEquiv`. -/
@[simp]
theorem toAlgEquiv_quotientSignStarAlgEquiv {δ : R} [Fact (IsSelfAdjoint δ)]
    [Fact (IsSelfAdjoint (-δ))] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar] :
    (htr.quotientSignStarAlgEquiv htr' n).toAlgEquiv = htr.quotientSignEquiv htr' n :=
  htr.toAlgEquiv_quotientSignStarAlgEquivOfAddEqZero htr' (add_neg_cancel δ) n

/-- Evaluation of {name}`quotientSignStarAlgEquiv` agrees with {name}`quotientSignEquiv`. -/
@[simp]
theorem quotientSignStarAlgEquiv_apply {δ : R} [Fact (IsSelfAdjoint δ)]
    [Fact (IsSelfAdjoint (-δ))] {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
    {tr' : ∀ n : ℕ, TemperleyLieb R (-δ) n →ₗ[R] R}
    (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R (-δ) tr') (n : ℕ)
    [(htr.traceRadical n).IsStar] [(htr'.traceRadical n).IsStar]
    (q : htr.Quotient n) :
    htr.quotientSignStarAlgEquiv htr' n q = htr.quotientSignEquiv htr' n q :=
  htr.quotientSignStarAlgEquivOfAddEqZero_apply htr' (add_neg_cancel δ) n q

end QuotientStar

end IsMarkovTrace

section SpinMarkovTrace

variable {R : Type*} [CommRing R] {δ : R}

/-- If a unit {lean}`q` parametrizes the loop value $`\delta = -(q + q^{-1})`, then $`-q`
parametrizes $`-\delta`. -/
theorem neg_eq_neg_unit_add_inv {q : Rˣ} (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) :
    -δ = -(((-q : Rˣ) : R) + (((-q)⁻¹ : Rˣ) : R)) := by
  rw [hq, inv_neg, Units.val_neg, Units.val_neg]
  ring

/-- *Sign transformation of the spin-model Markov trace.* For any units {lean}`q` and {lean}`q'`
parametrizing {lean}`δ` and $`-\delta`, the sign isomorphism multiplies {name}`markovTrace` on
{lean}`n` strands by $`(-1)^n`. -/
theorem markovTrace_signEquiv (q q' : Rˣ)
    (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))
    (hq' : -δ = -((q' : R) + ((q'⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) :
    markovTrace q' hq' (signEquiv δ n x) = (-1) ^ n * markovTrace q hq x :=
  (isMarkovTrace_markovTrace q hq).map_signEquiv (isMarkovTrace_markovTrace q' hq') x

/-- *Sign transformation of the spin-model Markov trace* at the negated unit $`-q`:
{lean}`markovTrace (-q) _ (signEquiv δ n x) = (-1) ^ n * markovTrace q hq x`. -/
theorem markovTrace_neg_signEquiv (q : Rˣ)
    (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) :
    markovTrace (-q) (neg_eq_neg_unit_add_inv hq) (signEquiv δ n x) =
      (-1) ^ n * markovTrace q hq x :=
  markovTrace_signEquiv q (-q) hq (neg_eq_neg_unit_add_inv hq) x

/-- *Sign transformation of the spin-model Markov trace* for opposite loop parameters
$`\delta + \delta' = 0` and any units {lean}`q`, {lean}`q'` realizing them. -/
theorem markovTrace_signEquivOfAddEqZero {δ' : R} (h : δ + δ' = 0) (q q' : Rˣ)
    (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) (hq' : δ' = -((q' : R) + ((q'⁻¹ : Rˣ) : R)))
    {n : ℕ} (x : TemperleyLieb R δ n) :
    markovTrace q' hq' (signEquivOfAddEqZero h n x) = (-1) ^ n * markovTrace q hq x :=
  (isMarkovTrace_markovTrace q hq).map_signEquivOfAddEqZero (isMarkovTrace_markovTrace q' hq') h x

/-- *Invariance of the normalized spin-model Markov trace* under {name}`signEquiv`. -/
theorem inverse_pow_mul_markovTrace_signEquiv (q q' : Rˣ)
    (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))
    (hq' : -δ = -((q' : R) + ((q'⁻¹ : Rˣ) : R))) {n : ℕ}
    (x : TemperleyLieb R δ n) :
    Ring.inverse ((-δ) ^ n) * markovTrace q' hq' (signEquiv δ n x) =
      Ring.inverse (δ ^ n) * markovTrace q hq x :=
  (isMarkovTrace_markovTrace q hq).inverse_pow_mul_map_signEquiv
    (isMarkovTrace_markovTrace q' hq') x

end SpinMarkovTrace

end TauCeti.TemperleyLieb
