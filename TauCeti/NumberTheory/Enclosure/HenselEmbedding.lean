/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Algebra.Hom.Rat
public import TauCeti.NumberTheory.Enclosure.Padic
public import TauCeti.NumberTheory.Padics.Hensel
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-adic embeddings of a number field pinned by Hensel data

Let $`K` be a field over $`\mathbb{Q}` with a power basis $`pb` whose generator $`\theta` is
integral over $`\mathbb{Z}`, so that its minimal polynomial
$`f = \operatorname{minpoly}(\mathbb{Z}, \theta)` is a monic integer polynomial, and let $`p` be
prime. A ring homomorphism $`\sigma \colon K \to \mathbb{Q}_p` is determined by the root
$`\sigma \theta` of $`f`. A *$`p`-adic embedding datum* ({forward}`TauCeti.PadicEmbeddingDatum` of
$`pb` and $`p`) records such a root exactly by an integer $`a` passing the Hensel check

$`f'(a) \ne 0` and ($`f(a) = 0` or $`2 \cdot v_p(f'(a)) < v_p(f(a))`),

a finite test on two integers. Here $`v_p` is Mathlib's {name}`padicValInt`, whose value at $`0` is
$`0`; an exact zero residual is handled by the explicit disjunction. The check says
$`\|f(a)\| < \|f'(a)\|^2` in $`\mathbb{Z}_p`, so Hensel's lemma gives a unique root
$`z \in \mathbb{Z}_p` of $`f` with $`\|z - a\| < \|f'(a)\|`
({forward}`TauCeti.PadicEmbeddingDatum.root`). The embedding $`\sigma_a` of the datum is
{name}`PowerBasis.lift` applied to $`pb` and $`z`, the unique embedding with $`\sigma_a \theta = z`;
it is also the only embedding sending $`\theta` into the open disc of radius $`\|f'(a)\|` about
$`a`. Every embedding of $`K` into $`\mathbb{Q}_p` is pinned by a datum.

The root is approximated by integers with certified precision: if an integer $`b` lies in the Hensel
disc and $`f(b) = 0` or $`N + v_p(f'(a)) \le v_p(f(b))`, then $`\|z - b\| \le p^{-N}`, and such a
$`b` exists for every $`N`. For $`\alpha \in K` with power-basis coordinates
$`(a_0, \ldots, a_{d-1})` and an integer $`e` with $`-e \le v_p(a_j)` for every nonzero $`a_j`, the
pair $`(\Sigma_j a_j b^j, N - e)` is then a {name}`TauCeti.PadicEnclosure` of $`\sigma_a \alpha`.
Hence $`\sigma_a \alpha` has enclosures of every absolute precision whose centres are computed from
the coordinates of $`\alpha` and one integer $`b`.

## Main definitions

* {forward}`TauCeti.PadicEmbeddingDatum` of $`pb` and $`p`: an integer $`a` passing the Hensel check
  for the integral minimal polynomial of the generator {name}`PowerBasis.gen` of $`pb`.
* {forward}`TauCeti.PadicEmbeddingDatum.ofNormAevalLtSq`,
  {forward}`TauCeti.PadicEmbeddingDatum.ofDvd`: an integer $`a` with $`\|f(a)\| < \|f'(a)\|^2`, and
  a simple root of $`f` modulo $`p`, are data.
* {forward}`TauCeti.PadicEmbeddingDatum.root`, {forward}`TauCeti.PadicEmbeddingDatum.embedding`: the
  Hensel root $`z \in \mathbb{Z}_p` of a datum and the embedding {name}`PowerBasis.lift` of $`pb`
  and $`z`, a ring homomorphism $`K \to \mathbb{Q}_p`.
* {forward}`TauCeti.PadicEmbeddingDatum.enclosure`: the enclosure $`(\Sigma_j a_j b^j, N - e)` of
  $`\sigma_a \alpha`.

## Main results

* {forward}`TauCeti.PadicEmbeddingDatum.norm_aeval_lt_sq`: the point of a datum satisfies
  $`\|f(a)\| < \|f'(a)\|^2`, by {name}`Polynomial.norm_aeval_intCast_lt_sq_iff`.
* {forward}`TauCeti.PadicEmbeddingDatum.eq_embedding_iff`: an embedding
  $`\sigma \colon K \to \mathbb{Q}_p` is $`\sigma_a` exactly when
  $`\|\sigma \theta - a\| < \|f'(a)\|`.
* {forward}`TauCeti.PadicEmbeddingDatum.exists_embedding_eq`: every embedding of $`K` into
  $`\mathbb{Q}_p` is pinned by a datum.
* {forward}`TauCeti.PadicEmbeddingDatum.embedding_ne_embedding`: data $`a`, $`a'` with
  $`\max (\|f'(a)\|, \|f'(a')\|) \le \|a - a'\|` pin different embeddings.
* {forward}`TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le_iff`: an integer $`b` in the Hensel
  disc satisfies $`\|z - b\| \le p^{-N}` exactly when $`f(b) = 0` or
  $`N + v_p(f'(a)) \le v_p(f(b))`; {forward}`TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le`
  is the converse direction.
* {forward}`TauCeti.PadicEmbeddingDatum.exists_intCast_approx`: such an integer exists for every
  $`N`.
* {forward}`TauCeti.PadicEmbeddingDatum.norm_embedding_sub_sum_le`: the error bound
  $`\|\sigma_a \alpha - \Sigma_j a_j b^j\| \le p^{-(N - e)}`.
* {forward}`TauCeti.PadicEmbeddingDatum.exists_enclosure_prec_eq`: $`\sigma_a \alpha` has enclosures
  of every absolute precision with centres $`\Sigma_j a_j b^j` for integers $`b`.

The examples at the end check the data $`a = 3` and $`a = 4` of the two embeddings of
$`\mathbb{Q}(\sqrt{2})` into $`\mathbb{Q}_7`, the congruences
$`\sigma_3(\theta) \equiv 10 (\operatorname{mod}(49))` and
$`\sigma_3(\theta) \equiv 108 (\operatorname{mod}(343))`, and that no datum exists at $`p = 5`.

## References

* N. Tzanakis, B. M. M. de Weger, _How to explicitly solve a Thue–Mahler equation_, Compositio
  Math. 84 (1992), §3, printed p. 226.
* B. M. M. de Weger, _Algorithms for Diophantine equations_, CWI Tract 65, 1989, §3.13, printed
  p. 66.
-/

public section

open Polynomial

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A _{lean}`p`-adic embedding datum_ for a power basis {lean}`pb` of {lean}`K` over $`\mathbb{Q}`:
an integer {forward (full := TauCeti.PadicEmbeddingDatum.point)}`point` passing the Hensel check for
the integral minimal polynomial $`f` = {lean}`minpoly ℤ pb.gen`, namely $`f'(\mathrm{point}) \ne 0`
and either $`f(\mathrm{point}) = 0` or $`2 \cdot v_p(f'(\mathrm{point})) < v_p(f(\mathrm{point}))`.
It pins down the embedding of {lean}`K` into $`\mathbb{Q}_p` sending {lean}`pb.gen` to the root of
$`f` given by Hensel's lemma ({forward}`TauCeti.PadicEmbeddingDatum.embedding`). A datum exists only
when {lean}`pb.gen` is integral over $`\mathbb{Z}`
({forward}`TauCeti.PadicEmbeddingDatum.isIntegral_gen`). -/
@[ext]
structure PadicEmbeddingDatum (pb : PowerBasis ℚ K) (p : ℕ) [Fact p.Prime] where
  /-- The integer approximating the root. -/
  point : ℤ
  /-- The derivative of the integral minimal polynomial does not vanish at the point. -/
  eval_derivative_ne_zero : (minpoly ℤ pb.gen).derivative.eval point ≠ 0
  /-- The residual vanishes or has valuation more than twice that of the derivative. -/
  eval_eq_zero_or_lt : (minpoly ℤ pb.gen).eval point = 0 ∨
    2 * padicValInt p ((minpoly ℤ pb.gen).derivative.eval point) <
      padicValInt p ((minpoly ℤ pb.gen).eval point)

namespace PadicEmbeddingDatum

variable {pb : PowerBasis ℚ K} {p : ℕ} [hp : Fact p.Prime] (c c' : PadicEmbeddingDatum pb p)

/-! ### Integer checks and $`p`-adic norms -/

/-- The Hensel check of a datum is the hypothesis $`\|f(a)\| < \|f'(a)\|^2` of Hensel's lemma in
$`\mathbb{Z}_p`. -/
theorem norm_aeval_lt_sq :
    ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2 :=
  (norm_aeval_intCast_lt_sq_iff _ c.point).mpr ⟨c.eval_derivative_ne_zero, c.eval_eq_zero_or_lt⟩

/-- The datum given by an integer {lean}`a` satisfying the Hensel hypothesis
$`\|f(a)\| < \|f'(a)\|^2`. -/
def ofNormAevalLtSq (a : ℤ)
    (h : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2) :
    PadicEmbeddingDatum pb p where
  point := a
  eval_derivative_ne_zero := ((norm_aeval_intCast_lt_sq_iff _ a).mp h).1
  eval_eq_zero_or_lt := ((norm_aeval_intCast_lt_sq_iff _ a).mp h).2

@[simp]
theorem ofNormAevalLtSq_point (a : ℤ)
    (h : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ <
      ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ^ 2) :
    (ofNormAevalLtSq a h).point = a :=
  (rfl)

/-- A simple root of the integral minimal polynomial $`f` modulo {lean}`p` is a datum: if
$`p \mid f(a)` and $`p \nmid f'(a)`, then {lean}`a` passes the Hensel check. -/
def ofDvd (a : ℤ) (h : (p : ℤ) ∣ (minpoly ℤ pb.gen).eval a)
    (h' : ¬(p : ℤ) ∣ (minpoly ℤ pb.gen).derivative.eval a) : PadicEmbeddingDatum pb p where
  point := a
  eval_derivative_ne_zero := by
    rintro h0
    exact h' (h0 ▸ dvd_zero _)
  eval_eq_zero_or_lt := by
    rw [padicValInt.eq_zero_of_not_dvd h', mul_zero]
    simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using
      (padicValInt_dvd_iff 1 ((minpoly ℤ pb.gen).eval a)).mp (by simpa using h)

@[simp]
theorem ofDvd_point (a : ℤ) (h : (p : ℤ) ∣ (minpoly ℤ pb.gen).eval a)
    (h' : ¬(p : ℤ) ∣ (minpoly ℤ pb.gen).derivative.eval a) : (ofDvd a h h').point = a :=
  (rfl)

include c in
/-- The generator of a power basis carrying a datum is integral over $`\mathbb{Z}`: otherwise its
integral minimal polynomial is $`0` and so is its derivative. -/
theorem isIntegral_gen : IsIntegral ℤ pb.gen := by
  by_contra h
  exact c.eval_derivative_ne_zero (by simp [minpoly.eq_zero h])

/-! ### The Hensel root -/

private theorem exists_root :
    ∃ z : ℤ_[p], aeval z (minpoly ℤ pb.gen) = 0 ∧
      ‖z - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
      (∀ b : ℤ_[p], aeval b (minpoly ℤ pb.gen) = 0 →
        ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ → b = z) ∧
      ∀ b : ℤ_[p], ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ →
        ‖aeval b (minpoly ℤ pb.gen).derivative‖ =
            ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
          ‖z - b‖ = ‖aeval b (minpoly ℤ pb.gen)‖ /
            ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  hensels_lemma_with_dist (minpoly ℤ pb.gen) c.norm_aeval_lt_sq

/-- The Hensel root $`z \in \mathbb{Z}_p` of a datum: the unique root of {lean}`minpoly ℤ pb.gen`
with $`\|z - a\| < \|f'(a)\|`. -/
noncomputable def root : ℤ_[p] :=
  c.exists_root.choose

/-- The root of a datum is a root of the integral minimal polynomial {lean}`minpoly ℤ pb.gen`. -/
@[simp]
theorem aeval_root : aeval c.root (minpoly ℤ pb.gen) = 0 :=
  c.exists_root.choose_spec.1

/-- The root of a datum lies in the open Hensel disc of radius $`\|f'(a)\|` about the point. -/
theorem norm_root_sub_lt :
    ‖c.root - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  c.exists_root.choose_spec.2.1

/-- Every root of {lean}`minpoly ℤ pb.gen` in $`\mathbb{Z}_p` lying in the open Hensel disc is the
root of the datum. -/
theorem eq_root_of_norm_sub_lt {z : ℤ_[p]} (hz : aeval z (minpoly ℤ pb.gen) = 0)
    (h : ‖z - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    z = c.root :=
  c.exists_root.choose_spec.2.2.1 z hz h

/-- *The distance to the root.* For every {lean}`b` in the open Hensel disc, the distance from
{lean}`b` to the root is $`\|f(b)\| / \|f'(a)\|`. -/
theorem norm_root_sub_eq {b : ℤ_[p]}
    (hb : ‖b - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    ‖c.root - b‖ = ‖aeval b (minpoly ℤ pb.gen)‖ /
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
  (c.exists_root.choose_spec.2.2.2 b hb).2

/-- The radius $`\|f'(a)\|` of the Hensel disc is $`p^{-v_p(f'(a))}`. -/
private theorem norm_aeval_derivative_point :
    ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ =
      (p : ℝ) ^ (-(padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) : ℤ)) := by
  rw [aeval_intCast_eq_intCast_eval, PadicInt.norm_intCast_eq_padic_norm,
    Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr c.eval_derivative_ne_zero),
    Padic.valuation_intCast]

/-- *Certified integer approximations, characterised.* For an integer {lean}`b` in the open Hensel
disc, $`\|z - b\| \le p^{-N}` holds exactly when $`f(b) = 0` or $`N + v_p(f'(a)) \le v_p(f(b))`. -/
theorem norm_root_sub_intCast_le_iff {b N : ℤ}
    (hb : ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖) :
    ‖c.root - b‖ ≤ (p : ℝ) ^ (-N) ↔ ((minpoly ℤ pb.gen).eval b = 0 ∨
      N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
        padicValInt p ((minpoly ℤ pb.gen).eval b)) := by
  have hpos : 0 < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
    (norm_nonneg _).trans_lt c.norm_root_sub_lt
  rw [c.norm_root_sub_eq hb, div_le_iff₀ hpos, c.norm_aeval_derivative_point,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), ← neg_add, aeval_intCast_eq_intCast_eval,
    PadicInt.norm_intCast_le_zpow_neg_iff]

/-- *Certified integer approximations.* If an integer {lean}`b` lies in the open Hensel disc and
either $`f(b) = 0` or $`N + v_p(f'(a)) \le v_p(f(b))`, then $`\|z - b\| \le p^{-N}`, that is,
$`z \equiv b(\operatorname{mod}(p)^N)` when $`N \ge 0`. -/
theorem norm_root_sub_intCast_le {b N : ℤ}
    (hb : ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖)
    (hN : (minpoly ℤ pb.gen).eval b = 0 ∨
      N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
        padicValInt p ((minpoly ℤ pb.gen).eval b)) :
    ‖c.root - b‖ ≤ (p : ℝ) ^ (-N) :=
  (c.norm_root_sub_intCast_le_iff hb).mpr hN

/-- *Integer approximations of every precision.* For every {lean}`N` some integer $`b` in the open
Hensel disc satisfies $`f(b) = 0` or $`N + v_p(f'(a)) \le v_p(f(b))`, so that
$`\|z - b\| \le p^{-N}` ({name}`TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le`). -/
theorem exists_intCast_approx (N : ℤ) :
    ∃ b : ℤ, ‖(b : ℤ_[p]) - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ∧
      ((minpoly ℤ pb.gen).eval b = 0 ∨
        N + padicValInt p ((minpoly ℤ pb.gen).derivative.eval c.point) ≤
          padicValInt p ((minpoly ℤ pb.gen).eval b)) := by
  obtain ⟨b, hb⟩ := PadicInt.denseRange_intCast.exists_dist_lt c.root
    (lt_min ((norm_nonneg _).trans_lt c.norm_root_sub_lt)
      (zpow_pos (Nat.cast_pos.mpr hp.out.pos) (-N)))
  rw [dist_eq_norm, lt_min_iff] at hb
  have hdisc : ‖(b : ℤ_[p]) - c.point‖ <
      ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ :=
    calc ‖(b : ℤ_[p]) - c.point‖ = ‖(b - c.root) + (c.root - c.point)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖(b : ℤ_[p]) - c.root‖ ‖c.root - c.point‖ := PadicInt.nonarchimedean _ _
      _ < _ := max_lt (by rw [norm_sub_rev]; exact hb.1) c.norm_root_sub_lt
  exact ⟨b, hdisc, (c.norm_root_sub_intCast_le_iff hdisc).mp hb.2.le⟩

/-! ### The embedding -/

/-- For {lean}`pb.gen` integral over $`\mathbb{Z}` and {lean}`σ : K →+* ℚ_[p]` with
{lean}`‖σ pb.gen‖ ≤ 1`, the element {lean}`σ pb.gen` of $`\mathbb{Z}_p` is a root of
{lean}`minpoly ℤ pb.gen`. -/
private theorem aeval_mk_gen (hθ : IsIntegral ℤ pb.gen) (σ : K →+* ℚ_[p]) (h : ‖σ pb.gen‖ ≤ 1) :
    aeval (⟨σ pb.gen, h⟩ : ℤ_[p]) (minpoly ℤ pb.gen) = 0 :=
  -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so the element coerces back to
  -- `σ pb.gen`
  (PadicInt.aeval_coe_minpoly_eq_zero_iff hθ _).mp
    (minpoly.aeval_algHom (f := σ.toRatAlgHom) (x := pb.gen))

/-- The embedding $`\sigma_a` = {lean}`PowerBasis.lift pb (c.root : ℚ_[p])`, a ring homomorphism
from {lean}`K` to $`\mathbb{Q}_p` pinned by a datum: the unique ring homomorphism sending
{lean}`pb.gen` to the Hensel root of the datum. -/
noncomputable def embedding : K →+* ℚ_[p] :=
  (pb.lift (c.root : ℚ_[p])
    ((PadicInt.aeval_coe_minpoly_eq_zero_iff c.isIntegral_gen c.root).mpr
      c.aeval_root)).toRingHom

/-- The embedding of a datum sends the power-basis generator {lean}`pb.gen` to the root of the
datum. -/
@[simp]
theorem embedding_gen : c.embedding pb.gen = c.root :=
  pb.lift_gen _ _

/-- The image of {lean}`α` under the embedding of a datum, in terms of the power-basis coordinates
$`a_j` of {lean}`α` and the root $`z` of the datum: $`\sigma_a \alpha = \Sigma_j a_j z^j`. -/
theorem embedding_apply (α : K) :
    c.embedding α = ∑ j : Fin pb.dim, (pb.basis.repr α j : ℚ_[p]) * (c.root : ℚ_[p]) ^ (j : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr α]
  simp [embedding, PowerBasis.coe_basis, Rat.smul_def]

/-- The embedding of a datum is the only one sending {lean}`pb.gen` into the open disc of radius
$`\|f'(a)\|` about the point $`a` of the datum. -/
theorem eq_embedding_iff {σ : K →+* ℚ_[p]} :
    σ = c.embedding ↔
      ‖σ pb.gen - c.point‖ < ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, embedding_gen, PadicInt.norm_coe_sub_intCast]
    exact c.norm_root_sub_lt
  · have hle : ‖σ pb.gen‖ ≤ 1 :=
      calc ‖σ pb.gen‖ = ‖(σ pb.gen - c.point) + ((c.point : ℤ_[p]) : ℚ_[p])‖ := by simp
        _ ≤ max ‖σ pb.gen - c.point‖ ‖((c.point : ℤ_[p]) : ℚ_[p])‖ := Padic.nonarchimedean _ _
        _ ≤ 1 := max_le (h.le.trans (PadicInt.norm_le_one _)) (PadicInt.norm_le_one _)
    set z : ℤ_[p] := ⟨σ pb.gen, hle⟩
    -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so `z` coerces back to `σ pb.gen`
    have hz : (z : ℚ_[p]) = σ pb.gen := rfl
    have hzr : z = c.root := c.eq_root_of_norm_sub_lt (aeval_mk_gen c.isIntegral_gen σ hle) (by
      rw [← PadicInt.norm_coe_sub_intCast, hz]
      exact h)
    refine (RingHom.equivRatAlgHom K ℚ_[p]).injective (pb.algHom_ext ?_)
    simp [← hz, hzr]

/-- Two data define the same embedding exactly when they have the same root. -/
theorem embedding_eq_embedding_iff : c.embedding = c'.embedding ↔ c.root = c'.root :=
  ⟨fun h => PadicInt.ext (by rw [← embedding_gen, h, embedding_gen]),
    fun h => (RingHom.equivRatAlgHom K ℚ_[p]).injective (pb.algHom_ext (by simp [h]))⟩

/-- *Distinct data.* Two data whose points $`a`, $`a'` satisfy
$`\max (\|f'(a)\|, \|f'(a')\|) \le \|a - a'\|` pin different embeddings. -/
theorem embedding_ne_embedding
    (h : max ‖aeval (c.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖
      ‖aeval (c'.point : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ ≤
        ‖(c.point : ℤ_[p]) - c'.point‖) :
    c.embedding ≠ c'.embedding := by
  rw [Ne, embedding_eq_embedding_iff]
  intro hroot
  refine h.not_gt ?_
  calc ‖(c.point : ℤ_[p]) - c'.point‖ = ‖(c.point - c.root) + (c'.root - c'.point)‖ := by
        rw [hroot, sub_add_sub_cancel]
    _ ≤ max ‖(c.point : ℤ_[p]) - c.root‖ ‖c'.root - c'.point‖ := PadicInt.nonarchimedean _ _
    _ < _ := max_lt_max (by rw [norm_sub_rev]; exact c.norm_root_sub_lt) c'.norm_root_sub_lt

variable (pb p) in
/-- Every embedding of {lean}`K` into $`\mathbb{Q}_p` is pinned by a datum, when {lean}`pb.gen` is
integral over $`\mathbb{Z}`: an integer close enough to the root $`\sigma`({lean}`pb.gen`), which
lies in $`\mathbb{Z}_p`, passes the Hensel check. -/
theorem exists_embedding_eq (hθ : IsIntegral ℤ pb.gen) (σ : K →+* ℚ_[p]) :
    ∃ c : PadicEmbeddingDatum pb p, c.embedding = σ := by
  -- `σ pb.gen` is integral over `ℤ`, so it lies in `ℤ_[p]`.
  have hle : ‖σ pb.gen‖ ≤ 1 := IsUltrametricDist.norm_le_one_of_isIntegral
    (fun _ _ _ ↦ norm_pow _ _) (hθ.map σ.toIntAlgHom)
  set z : ℤ_[p] := ⟨σ pb.gen, hle⟩
  -- `ℤ_[p]` is the subtype of `ℚ_[p]` cut out by `‖x‖ ≤ 1`, so `z` coerces back to `σ pb.gen`
  have hz : (z : ℚ_[p]) = σ pb.gen := rfl
  have hroot : aeval z (minpoly ℤ pb.gen) = 0 := aeval_mk_gen hθ σ hle
  -- The root `z` is simple, since the minimal polynomial is separable.
  have hderiv : aeval z (minpoly ℤ pb.gen).derivative ≠ 0 := by
    have hsep := (minpoly.irreducible pb.isIntegral_gen).separable.aeval_derivative_ne_zero
      ((PadicInt.aeval_coe_minpoly_eq_zero_iff hθ z).mpr hroot)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ, derivative_map,
      PadicInt.aeval_coe_map, Ne, PadicInt.coe_eq_zero] at hsep
  have hpos : 0 < ‖aeval z (minpoly ℤ pb.gen).derivative‖ := norm_pos_iff.mpr hderiv
  -- Any integer `a` with `‖a - z‖ < ‖f′(z)‖` passes the Hensel check.
  obtain ⟨a, ha⟩ := PadicInt.denseRange_intCast.exists_dist_lt z hpos
  rw [dist_comm, dist_eq_norm] at ha
  have hda : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative‖ =
      ‖aeval z (minpoly ℤ pb.gen).derivative‖ := by
    have hdiff := (padic_polynomial_dist (minpoly ℤ pb.gen).derivative (a : ℤ_[p]) z).trans_lt ha
    rw [← sub_add_cancel (aeval (a : ℤ_[p]) (minpoly ℤ pb.gen).derivative)
      (aeval z (minpoly ℤ pb.gen).derivative), PadicInt.norm_add_eq_max_of_ne hdiff.ne,
      max_eq_right hdiff.le]
  have hfa : ‖aeval (a : ℤ_[p]) (minpoly ℤ pb.gen)‖ =
      ‖aeval z (minpoly ℤ pb.gen).derivative‖ * ‖(a : ℤ_[p]) - z‖ := by
    simpa [hroot] using (minpoly ℤ pb.gen).norm_aeval_sub_eq_of_lt ha
  let c : PadicEmbeddingDatum pb p := ofNormAevalLtSq a (by
    rw [hda, hfa, sq]
    exact mul_lt_mul_of_pos_left ha hpos)
  refine ⟨c, (c.eq_embedding_iff.mpr ?_).symm⟩
  rw [ofNormAevalLtSq_point, hda, ← hz, PadicInt.norm_coe_sub_intCast, norm_sub_rev]
  exact ha

/-! ### Enclosures of the embedded values -/

/-- *Error bound.* Let {lean}`b` be an integer with $`\|z - b\| \le p^{-N}`, and {lean}`e` an
integer with $`-e \le v_p(a_j)` for every nonzero power-basis coordinate $`a_j` of {lean}`α`. Then
$`\|\sigma_a \alpha - \Sigma_j a_j b^j\| \le p^{-(N - e)}`. -/
theorem norm_embedding_sub_sum_le (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    ‖c.embedding α - ((∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(N - e)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [embedding_apply, Rat.cast_sum, ← Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    zpow_add₀ hp0.ne']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, ← mul_sub, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (zpow_nonneg hp0.le _)
  · rw [← neg_neg e, Padic.norm_ratCast_le_zpow_neg_iff]
    exact he j
  · refine (norm_pow_sub_pow_le_norm_sub (by rw [← PadicInt.norm_def]; exact c.root.norm_le_one)
      (Padic.norm_int_le_one b) _).trans ?_
    rwa [PadicInt.norm_coe_sub_intCast]

/-- The enclosure $`(\Sigma_j a_j b^j, N - e)` of $`\sigma_a \alpha`, for an integer {lean}`b` with
$`\|z - b\| \le p^{-N}` (certified by {name}`TauCeti.PadicEmbeddingDatum.norm_root_sub_intCast_le`)
and an integer {lean}`e` with $`-e \le v_p(a_j)` for every nonzero power-basis coordinate $`a_j` of
{lean}`α`. -/
noncomputable def enclosure (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    PadicEnclosure p (c.embedding α) where
  center := ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ)
  prec := N - e
  norm_sub_le := c.norm_embedding_sub_sum_le α hb he

@[simp]
theorem enclosure_center (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    (c.enclosure α hb he).center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) :=
  (rfl)

@[simp]
theorem enclosure_prec (α : K) {b N e : ℤ} (hb : ‖c.root - b‖ ≤ (p : ℝ) ^ (-N))
    (he : ∀ j, pb.basis.repr α j = 0 ∨ -e ≤ padicValRat p (pb.basis.repr α j)) :
    (c.enclosure α hb he).prec = N - e :=
  (rfl)

/-- *Enclosures of every precision.* For every $`\alpha \in K` and every integer {lean}`n`, some
integer $`b` gives an enclosure of $`\sigma_a \alpha` of absolute precision {lean}`n` with centre
$`\Sigma_j a_j b^j`. -/
theorem exists_enclosure_prec_eq (α : K) (n : ℤ) :
    ∃ (b : ℤ) (E : PadicEnclosure p (c.embedding α)),
      E.center = ∑ j : Fin pb.dim, pb.basis.repr α j * (b : ℚ) ^ (j : ℕ) ∧ E.prec = n := by
  set e : ℕ := Finset.univ.sup fun j : Fin pb.dim => (-padicValRat p (pb.basis.repr α j)).toNat
  have he : ∀ j, pb.basis.repr α j = 0 ∨ -(e : ℤ) ≤ padicValRat p (pb.basis.repr α j) :=
    fun j => Or.inr (by
      have : (-padicValRat p (pb.basis.repr α j)).toNat ≤ e :=
        Finset.le_sup (f := fun j : Fin pb.dim => (-padicValRat p (pb.basis.repr α j)).toNat)
          (Finset.mem_univ j)
      omega)
  obtain ⟨b, hb, hN⟩ := c.exists_intCast_approx (n + e)
  exact ⟨b, c.enclosure α (c.norm_root_sub_intCast_le hb hN) he, rfl, by simp⟩

/-! ### Examples

In $`\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[X]/(X^2 - 2)`, with the power basis $`1, \theta` of
{name}`AdjoinRoot`, the integral minimal polynomial of $`\theta` is $`f = X^2 - 2`. At $`p = 7` the
integers $`3` and $`4` are simple roots of $`f` modulo $`7`, so they are data; they pin the two
embeddings of $`\mathbb{Q}(\sqrt{2})` into $`\mathbb{Q}_7`. Since
$`10 \equiv 3 (\operatorname{mod}(7))` and $`f(10) = 98 = 2 \cdot 7^2`, the root pinned by $`3` is
$`\equiv 10 (\operatorname{mod}(49))`, and likewise $`\equiv 108 (\operatorname{mod}(343))`. At
$`p = 5` no integer is a datum, since $`2` is not a square modulo $`5`. -/

section Examples

private local instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
  ⟨by simpa using Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two⟩

private local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The power basis $`1, \theta` of $`\mathbb{Q}(\sqrt{2}) = \mathbb{Q}[X]/(X^2 - 2)`. -/
private noncomputable def pbSqrtTwo : PowerBasis ℚ (AdjoinRoot (X ^ 2 - C 2 : ℚ[X])) :=
  AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)

/-- The integral minimal polynomial of $`\theta` is $`X^2 - 2`. It is stated for the
$`\mathbb{Z}`-algebra structure {name}`Ring.toIntAlgebra` that {name}`TauCeti.PadicEmbeddingDatum`
uses; {name}`AdjoinRoot` carries its own $`\mathbb{Z}`-algebra structure, equal to it because
$`\mathbb{Z}`-algebra structures are unique. -/
private theorem minpoly_int_pbSqrtTwo_gen :
    @minpoly ℤ _ _ _ (Ring.toIntAlgebra _) pbSqrtTwo.gen = X ^ 2 - C 2 := by
  rw [Subsingleton.elim (Ring.toIntAlgebra _) (AdjoinRoot.instAlgebra (X ^ 2 - C 2 : ℚ[X]))]
  have hmin : minpoly ℚ pbSqrtTwo.gen = X ^ 2 - C 2 :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C 2 two_ne_zero)
  have hsq : pbSqrtTwo.gen ^ 2 - 2 = 0 := by
    simpa [hmin] using minpoly.aeval ℚ pbSqrtTwo.gen
  have hint : IsIntegral ℤ pbSqrtTwo.gen :=
    ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 two_ne_zero, by simpa using hsq⟩
  apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hmin]
  simp [C_ofNat]

/-- The datum $`a = 3` of $`\mathbb{Q}(\sqrt{2})` at $`p = 7`: $`f(3) = 7` and $`f'(3) = 6`. -/
private noncomputable def datumThree : PadicEmbeddingDatum pbSqrtTwo 7 :=
  ofDvd 3 (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)
    (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)

/-- The datum $`a = 4` of $`\mathbb{Q}(\sqrt{2})` at $`p = 7`: $`f(4) = 14` and $`f'(4) = 8`. -/
private noncomputable def datumFour : PadicEmbeddingDatum pbSqrtTwo 7 :=
  ofDvd 4 (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)
    (by rw [minpoly_int_pbSqrtTwo_gen]; norm_num)

/-- The data `3` and `4` pin different embeddings of `ℚ(√2)` into `ℚ_[7]`. -/
example : datumThree.embedding ≠ datumFour.embedding := by
  refine embedding_ne_embedding _ _ ((max_le (PadicInt.norm_le_one _)
    (PadicInt.norm_le_one _)).trans_eq ?_)
  simp only [datumThree, datumFour, ofDvd_point, Int.cast_ofNat]
  rw [show (3 : ℤ_[7]) - 4 = -1 by ring, norm_neg, norm_one]

/-- The root pinned by $`3` is $`\equiv b(\operatorname{mod}(7)^N)` for every integer {lean}`b` with
$`7 \mid b - 3` and $`7^N \mid b^2 - 2`, since $`f'(3) = 6` is prime to $`7`. -/
private theorem norm_datumThree_embedding_gen_sub_le {b : ℤ} {N : ℕ} (h7 : (7 : ℤ) ∣ b - 3)
    (hN : (7 : ℤ) ^ N ∣ b ^ 2 - 2) :
    ‖datumThree.embedding pbSqrtTwo.gen - b‖ ≤ (7 : ℝ) ^ (-(N : ℤ)) := by
  rw [embedding_gen, PadicInt.norm_coe_sub_intCast]
  -- `f′(3) = 6` is prime to `7`.
  have hd : padicValInt 7 ((X ^ 2 - C 2 : ℤ[X]).derivative.eval 3) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by norm_num)
  have h := datumThree.norm_root_sub_intCast_le (b := b) (N := N) ?_ ?_
  · exact_mod_cast h
  · rw [datumThree, ofDvd_point, aeval_intCast_eq_intCast_eval, ← Int.cast_sub,
      PadicInt.norm_intCast_lt_norm_intCast_iff, minpoly_int_pbSqrtTwo_gen, hd]
    exact ⟨by norm_num, (padicValInt_dvd_iff (p := 7) 1 (b - 3)).mp (by simpa using h7)⟩
  · rw [datumThree, ofDvd_point, minpoly_int_pbSqrtTwo_gen, hd, Nat.cast_zero, add_zero]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    exact_mod_cast (padicValInt_dvd_iff (p := 7) N (b ^ (2 : ℕ) - 2)).mp (by simpa using hN)

/-- The root pinned by `3` is `≡ 10 (mod 49)`. -/
example : ‖datumThree.embedding pbSqrtTwo.gen - 10‖ ≤ (7 : ℝ) ^ (-2 : ℤ) := by
  exact_mod_cast norm_datumThree_embedding_gen_sub_le (b := 10) (N := 2) (by norm_num)
    (by norm_num)

/-- The root pinned by `3` is `≡ 108 (mod 343)`: `108 ≡ 3 (mod 7)` and
`f(108) = 11662 = 34 · 7³`. -/
example : ‖datumThree.embedding pbSqrtTwo.gen - 108‖ ≤ (7 : ℝ) ^ (-3 : ℤ) := by
  exact_mod_cast norm_datumThree_embedding_gen_sub_le (b := 108) (N := 3) (by norm_num)
    (by norm_num)

/-- The embedding pinned by a datum restricts to the canonical map `ℚ → ℚ_[7]`. -/
example (q : ℚ) : datumThree.embedding (algebraMap ℚ _ q) = q := by
  simp

/-- No integer is a datum of `ℚ(√2)` at `p = 5`: `a² - 2` is never divisible by `5`. -/
example : IsEmpty (PadicEmbeddingDatum pbSqrtTwo 5) := by
  refine ⟨fun c => ?_⟩
  have h := c.eval_eq_zero_or_lt
  rw [minpoly_int_pbSqrtTwo_gen] at h
  have hndvd : ¬(5 : ℤ) ∣ c.point ^ 2 - 2 := by
    rw [Int.dvd_iff_emod_eq_zero]
    rcases (by omega : c.point % 5 = 0 ∨ c.point % 5 = 1 ∨ c.point % 5 = 2 ∨ c.point % 5 = 3 ∨
      c.point % 5 = 4) with h5 | h5 | h5 | h5 | h5 <;>
      simp [pow_two, Int.sub_emod, Int.mul_emod, h5]
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  rcases h with h | h
  · exact hndvd (h ▸ dvd_zero _)
  · have h0 := padicValInt.eq_zero_of_not_dvd (p := 5) (by exact_mod_cast hndvd)
    omega

end Examples

end PadicEmbeddingDatum

end TauCeti
