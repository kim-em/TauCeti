/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Valuation
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.WittVector.Teichmuller.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral approximation lemma

Let $`A` be an integral perfectoid ring with tilt $`A^\flat = \operatorname{PreTilt}(A, p)` and
sharp map $`x \mapsto x^\sharp`, given by {name}`PreTilt.untilt`. Every element of $`A` is
approximated by a sharp, uniformly over all continuous valuations of $`A` bounded by $`1`: for
$`a \in A` and $`m \ge 0` there is $`a' \in A^\flat` with

$`v(a - a'^\sharp) \le v(p) \cdot \max(v(a'^\sharp), v(p)^m)`

for every valuation $`v \le 1` on $`A` continuous for the $`p`-adic topology
({forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_valuation_sub_untilt_le`). The element
$`a'` does not depend on $`v`. For $`A` with the $`\varpi`-adic topology, where $`\varpi^p \mid p`,
this gives the bound $`v(p) \cdot \max(v(a'^\sharp), v(\varpi)^{p m})` for every continuous
valuation $`v \le 1` ({forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_approximation`),
which is the integral approximation lemma of Česnavičius–Scholze.

The proof follows theirs. Write $`\ker \theta = (\xi)` with $`\xi = [P] + p u` and $`u` a unit of
$`W(A^\flat)`, so that $`P^\sharp` is a unit multiple of $`p`. Starting from a lift
$`z_0 \in W(A^\flat)` of $`a`, write $`z_n = [x_n] + p s_n` and put
$`z_{n+1} = [x_n] - [P] u^{-1} s_n`; every $`z_n` is a lift of $`a`. For a fixed valuation $`v`, the
Teichmüller coordinates of $`z_n` are bounded under $`x \mapsto v(x^\sharp)` by
$`\max(v(x_n^\sharp), v(p)^n)`: the bounds on Teichmüller coordinates are ultrametric and
submultiplicative ({name}`WittVector.valuation_teichmullerCoeff_add_le`,
{name}`WittVector.valuation_teichmullerCoeff_mul_le`), and once $`v(x_n^\sharp)` exceeds
$`v(p)^{n + 1}` it stays constant. Then $`a - x_m^\sharp = p\,\theta(s_m)`, and $`\theta` respects
such bounds for continuous $`v` ({name}`Valuation.map_fontaineTheta_le`).

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_valuation_sub_untilt_le`: the
  approximation lemma for valuations continuous for the $`p`-adic topology.
* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_approximation`: the approximation lemma
  for continuous valuations on $`A` with the $`\varpi`-adic topology.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, Ann. of Math. 199 (2024),
  Lemma 2.3.1 and its proof.
* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), Corollary 6.7 (i), the
  corresponding statement for perfectoid Tate rings.
-/

public section

open Ideal WittVector

universe u

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- One step of the approximation: from a lift $`z = [x] + p s` of an element of {lean}`A`, the lift
$`z' = [x] - [P] u^{-1} s` has Teichmüller coordinates bounded by $`\max(v^\flat(x), v(p) \gamma)`
whenever those of {lean}`z` are bounded by $`\gamma`, and its zeroth coordinate differs from $`x` by
at most $`v(p) \gamma`. -/
private theorem exists_fontaineTheta_eq (z : WittVector p (PreTilt A p)) :
    ∃ z' : WittVector p (PreTilt A p), fontaineTheta A p z' = fontaineTheta A p z ∧
      ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
        (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b),
        (∀ x, v x ≤ 1) → ∀ γ : Γ₀, (∀ n, v.preTilt hv (z.teichmullerCoeff n) ≤ γ) →
          (∀ n, v.preTilt hv (z'.teichmullerCoeff n) ≤
            max (v.preTilt hv (z.teichmullerCoeff 0)) (v p * γ)) ∧
          v.preTilt hv (z'.teichmullerCoeff 0 - z.teichmullerCoeff 0) ≤ v p * γ := by
  obtain ⟨ξ, hξ, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set P := ξ.coeff 0
  have hξker : ξ ∈ RingHom.ker (fontaineTheta A p) := hker ▸ mem_span_singleton_self ξ
  obtain ⟨s, hzs, hs⟩ := exists_eq_teichmuller_add_natCast_mul z
  set t := -(↑u⁻¹ : WittVector p (PreTilt A p)) * s
  refine ⟨teichmuller p (z.teichmullerCoeff 0) + teichmuller p P * t, ?_,
    fun Γ₀ _ v hv hle γ hz ↦ ?_⟩
  · -- the new lift is `z - ξ u⁻¹ s`, and `θ ξ = 0`
    have hz' : teichmuller p (z.teichmullerCoeff 0) + teichmuller p P * t =
        z - ξ * (↑u⁻¹ * s) := by
      linear_combination -hzs + (↑u⁻¹ * s) * hu + (↑p * s) * u.mul_inv
    rw [hz', map_sub, map_mul, RingHom.mem_ker.mp hξker, zero_mul, sub_zero]
  set w := v.preTilt hv
  -- `P♯` is a unit multiple of `p`, so `v♭(P) = v(p)`
  have hwP : w P = v p := Valuation.preTilt_eq_of_associated hle
    (associated_untilt_coeff_zero_of_isDistinguished hξker hξ)
  have hs' (n : ℕ) : w (s.teichmullerCoeff n) ≤ γ := hs n ▸ hz (n + 1)
  have ht (n : ℕ) : w (t.teichmullerCoeff n) ≤ 1 * γ :=
    valuation_teichmullerCoeff_mul_le w (fun i _ ↦ Valuation.preTilt_le_one hle _)
      (fun i _ ↦ hs' i) n le_rfl
  have hPt (n : ℕ) : w ((teichmuller p P * t).teichmullerCoeff n) ≤ v p * γ := by
    rw [teichmullerCoeff_teichmuller_mul, map_mul, hwP, ← one_mul γ]
    exact mul_le_mul_right (ht n) _
  refine ⟨fun n ↦ valuation_teichmullerCoeff_add_le w (n := n) (fun i _ ↦ ?_)
    (fun i _ ↦ (hPt i).trans (le_max_right _ _)) n le_rfl, ?_⟩
  · rw [teichmullerCoeff_teichmuller]
    split_ifs with hi
    · exact le_max_left _ _
    · simp
  · have h0 : (teichmuller p (z.teichmullerCoeff 0) + teichmuller p P * t).teichmullerCoeff 0 =
        z.teichmullerCoeff 0 + (teichmuller p P * t).teichmullerCoeff 0 := by
      simp only [teichmullerCoeff_zero, add_coeff_zero, teichmuller_coeff_zero]
    rw [h0, add_sub_cancel_left]
    exact hPt 0

/-- The lifts of the approximation: some lift $`z` of {lean}`a` has Teichmüller coordinates bounded
by $`\max(v^\flat(z_0), v(p)^m)` for every continuous valuation $`v \le 1`. -/
private theorem exists_fontaineTheta_eq_forall_le (a : A) (m : ℕ) :
    ∃ z : WittVector p (PreTilt A p), fontaineTheta A p z = a ∧
      ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀)
        (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b),
        (∀ x, v x ≤ 1) → ∀ n, v.preTilt hv (z.teichmullerCoeff n) ≤
          max (v.preTilt hv (z.teichmullerCoeff 0)) (v p ^ m) := by
  induction m with
  | zero =>
    obtain ⟨z, rfl⟩ := surjective_fontaineTheta (p := p) a
    exact ⟨z, rfl, fun Γ₀ _ v hv hle n ↦
      (Valuation.preTilt_le_one hle _).trans (by rw [pow_zero]; exact le_max_right _ _)⟩
  | succ m ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    obtain ⟨z', hθ, hz'⟩ := exists_fontaineTheta_eq z
    refine ⟨z', hθ, fun Γ₀ _ v hv hle ↦ ?_⟩
    set w := v.preTilt hv
    obtain ⟨hbound, hdiff⟩ := hz' Γ₀ v hv hle _ (hz Γ₀ v hv hle)
    have hp1 : v p < 1 := Valuation.map_natCast_lt_one hv
    rcases le_or_gt (w (z.teichmullerCoeff 0)) (v p ^ (m + 1)) with h | h
    · -- the zeroth coordinate is small: the bound improves by a factor `v(p)`
      intro n
      refine (hbound n).trans (le_max_of_le_right (max_le h ?_))
      rw [pow_succ']
      refine mul_le_mul_right (max_le ?_ le_rfl) _
      exact h.trans (pow_le_pow_right_of_le_one hp1.le m.le_succ)
    · -- the zeroth coordinate is large: its value no longer changes
      have hlt : v p * max (w (z.teichmullerCoeff 0)) (v p ^ m) < w (z.teichmullerCoeff 0) := by
        rcases max_cases (w (z.teichmullerCoeff 0)) (v p ^ m) with ⟨hM, -⟩ | ⟨hM, -⟩ <;>
          rw [hM]
        · exact mul_lt_of_lt_one_left (zero_le.trans_lt h) hp1
        · rwa [← pow_succ']
      have hx : w (z'.teichmullerCoeff 0) = w (z.teichmullerCoeff 0) :=
        w.map_eq_of_sub_lt (hdiff.trans_lt hlt)
      intro n
      refine (hbound n).trans ?_
      rw [max_eq_left hlt.le, ← hx]
      exact le_max_left _ _

/-- *The integral approximation lemma*, for valuations continuous for the {lean}`p`-adic topology
(Česnavičius–Scholze, Lemma 2.3.1). Let {lean}`A` be integral perfectoid, $`a \in A` and $`m \ge 0`.
There is $`a' \in A^\flat` such that every valuation $`v \le 1` on {lean}`A` continuous for the
{lean}`p`-adic topology (for every $`b` with $`v b \ne 0` some $`n` has $`v(p^n \cdot c) < v(b)` for
all $`c`) satisfies $`v(a - a'^\sharp) \le v(p) \cdot \max(v(a'^\sharp), v(p)^m)`. -/
theorem exists_valuation_sub_untilt_le (a : A) (m : ℕ) :
    ∃ a' : PreTilt A p, ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation A Γ₀), (∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) →
        (∀ x, v x ≤ 1) → v (a - a'.untilt) ≤ v p * max (v a'.untilt) (v p ^ m) := by
  obtain ⟨z, rfl, hz⟩ := exists_fontaineTheta_eq_forall_le (p := p) (A := A) a m
  obtain ⟨s, hzs, hs⟩ := exists_eq_teichmuller_add_natCast_mul z
  refine ⟨z.teichmullerCoeff 0, fun Γ₀ _ v hv hle ↦ ?_⟩
  -- `a - a'♯ = p θ(s)`, and the Teichmüller coordinates of `s` are those of `z`, shifted
  have hθz : fontaineTheta A p z = (z.teichmullerCoeff 0).untilt + p * fontaineTheta A p s := by
    rw [← fontaineTheta_teichmuller_add_natCast_mul, ← hzs]
  rw [hθz, add_sub_cancel_left, map_mul]
  refine mul_le_mul_right (Valuation.map_fontaineTheta_le hv fun n ↦ ?_) _
  simpa only [Valuation.preTilt_apply, hs] using hz Γ₀ v hv hle (n + 1)

/-- *The integral approximation lemma* (Česnavičius–Scholze, Lemma 2.3.1). Let {lean}`A` be integral
perfectoid with the {lean}`ϖ`-adic topology, where $`\varpi^p \mid p`, and let $`a \in A` and
$`m \ge 0`. There is $`a' \in A^\flat` such that every continuous valuation $`v \le 1` on {lean}`A`
satisfies $`v(a - a'^\sharp) \le v(p) \cdot \max(v(a'^\sharp), v(\varpi)^{p m})`. -/
theorem exists_approximation [TopologicalSpace A] {ϖ : A} (hϖ : ϖ ^ p ∣ (p : A))
    (hadic : IsAdic (span {ϖ})) (a : A) (m : ℕ) :
    ∃ a' : PreTilt A p, ∀ (Γ₀ : Type u) [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation A Γ₀), v.IsContinuous → (∀ x, v x ≤ 1) →
        v (a - a'.untilt) ≤ v p * max (v a'.untilt) (v ϖ ^ (p * m)) := by
  obtain ⟨a', ha'⟩ := exists_valuation_sub_untilt_le (p := p) a m
  refine ⟨a', fun Γ₀ _ v hvc hle ↦ (ha' Γ₀ v (fun b hb ↦ hvc.exists_pow_mul_lt hadic
    (mem_span_singleton.mpr ((dvd_pow_self ϖ hp.out.ne_zero).trans hϖ)) hb) hle).trans ?_⟩
  -- `v(p) ≤ v(ϖ) ^ p`, as `ϖ ^ p ∣ p` and `v ≤ 1`
  obtain ⟨c, hc⟩ := hϖ
  refine mul_le_mul_right (max_le_max le_rfl ?_) _
  rw [pow_mul]
  refine pow_le_pow_left ?_ m
  rw [hc, map_mul, map_pow]
  exact mul_le_of_le_one_right' (hle c)

end TauCeti.Perfectoid.IsIntegralPerfectoid
