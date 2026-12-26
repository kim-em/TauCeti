/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Valuation.Continuous.Adic
import scripts.DocRoles

set_option doc.verso true

/-!
# The tilt of a continuous valuation

Let $`A` be a $`p`-adically complete ring in which $`p` is not a unit, with tilt
$`A^\flat = \operatorname{PreTilt}(A, p)` and multiplicative sharp map $`x \mapsto x^\sharp`
({name}`PreTilt.untilt`). A valuation $`v` on $`A` which is continuous for the $`p`-adic topology,
in the sense that for every $`b` with $`v b \ne 0` some $`n` has $`v(p^n \cdot c) < v(b)` for all
$`c` ({name}`Valuation.isContinuous_iff_of_isAdic_span_singleton`), pulls back along the sharp map
to a valuation $`v^\flat = v \circ \sharp` on $`A^\flat` ({forward}`Valuation.preTilt`).

The sharp map is multiplicative, so only the ultrametric inequality needs proof. It comes from the
congruence

$`(x + y)^\sharp \equiv \left((x^{1/p^n})^\sharp + (y^{1/p^n})^\sharp\right)^{p^n} \pmod{p^{n+1}}`

({name}`PreTilt.untilt_add_sModEq`), which holds because the right side is the $`p^n`-th power of a
lift of the $`n`-th coordinate of $`x + y`. When $`v((x + y)^\sharp) \ne 0`, continuity makes the
error term smaller than $`v((x + y)^\sharp)` for large $`n`, so $`v((x + y)^\sharp)` is the value of
the right side, which is at most $`\max(v(x^\sharp), v(y^\sharp))`.

No perfectoid hypothesis is needed for the construction. It is used for an integral perfectoid ring
$`A`, $`\varpi`-adically complete with $`\varpi^p \mid p`, carrying the $`\varpi`-adic topology, and
$`\varpi^\flat \in A^\flat` with $`(\varpi^\flat)^\sharp` associated to $`\varpi`. A continuous
valuation $`v` is then $`p`-adically continuous, as $`p \in (\varpi)`
({name}`Valuation.IsContinuous.exists_pow_mul_lt`). If $`v \le 1`, it tilts to a valuation
$`v^\flat \le 1` with $`v^\flat(\varpi^\flat) = v(\varpi)` that is continuous for the
$`\varpi^\flat`-adic topology of $`A^\flat` ({forward}`Valuation.isContinuous_preTilt`), and tilting
is natural in $`A` ({forward}`Valuation.preTilt_comap`).

Mathlib's {name}`PreTilt.val` is a valuation on the tilt of the ring of integers $`O` of a field
with a real valuation, defined through the coordinates of $`O^\flat` in $`O / p` and without
completeness of $`O`. Here $`A` is any $`p`-adically complete ring and the value group is arbitrary.

## Main definitions

* {forward}`Valuation.preTilt`: the valuation $`x \mapsto v(x^\sharp)` on $`A^\flat`, for a
  $`p`-adically continuous valuation $`v` on $`A`.

## Main results

* {forward}`Valuation.preTilt_apply`: $`\operatorname{preTilt}(v, hv)(x) = v(x^\sharp)`.
* {forward}`Valuation.preTilt_le_one`, {forward}`Valuation.preTilt_eq_of_associated`: if $`v \le 1`,
  then $`v^\flat \le 1`, and $`v^\flat(t) = v(\varpi)` whenever $`t^\sharp` is associated to
  $`\varpi`.
* {forward}`Valuation.isContinuous_preTilt`: if $`v` is continuous for an $`I`-adic topology on $`A`
  and $`t^\sharp \in I`, then $`v^\flat` is continuous for the $`t`-adic topology on $`A^\flat`.
* {forward}`Valuation.preTilt_comap`: tilting commutes with pulling back along ring homomorphisms.
* {forward}`Valuation.map_natCast_lt_one`: a $`p`-adically continuous valuation has $`v(p) < 1`.
* {forward}`Valuation.map_fontaineTheta_le`: for $`v` continuous for the $`p`-adic topology, a bound
  on the values of the sharps of the Teichmüller coordinates of $`z \in W(A^\flat)` bounds
  $`v(\theta z)`.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, proof of Lemma 2.3.1 and footnote 10.
* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §6, proof of Theorem 6.3.
-/

public section

open Ideal

namespace Valuation

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

/-- The ultrametric inequality for $`x \mapsto v(x^\sharp)`, for a valuation {lean}`v` continuous
for the {lean}`p`-adic topology. -/
private theorem map_untilt_add_le (v : Valuation A Γ₀)
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) (x y : PreTilt A p) :
    v (x + y).untilt ≤ max (v x.untilt) (v y.untilt) := by
  rcases eq_or_ne (v (x + y).untilt) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn⟩ := hv _ h0
  set F := (frobeniusEquiv (PreTilt A p) p).symm
  set s := (F^[n] x).untilt + (F^[n] y).untilt
  -- the error term `(x + y)♯ - s ^ p ^ n` is a multiple of `p ^ (n + 1)`, hence of `p ^ n`
  obtain ⟨c, hc⟩ : (p : A) ^ (n + 1) ∣ (x + y).untilt - s ^ p ^ n := by
    simpa [span_singleton_pow, mem_span_singleton] using
      SModEq.sub_mem.mp (PreTilt.untilt_add_sModEq x y n)
  have hval : v (s ^ p ^ n) = v (x + y).untilt := by
    refine v.map_eq_of_sub_lt ?_
    rw [v.map_sub_swap, hc, pow_succ, mul_assoc]
    exact hn _
  rw [← hval, map_pow, ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n,
    ← PreTilt.untilt_iterate_frobeniusEquiv_symm_pow y n, map_pow, map_pow, ← max_pow]
  exact pow_le_pow_left (v.map_add _ _) _

/-- *The tilt of a valuation.* A valuation {lean}`v` on a {lean}`p`-adically complete ring {lean}`A`
that is continuous for the {lean}`p`-adic topology (for every $`b` with $`v b \ne 0` some $`n` has
$`v(p^n \cdot c) < v(b)` for all $`c`) pulls back along the sharp map to the valuation
$`x \mapsto v(x^\sharp)` on the tilt $`A^\flat = \operatorname{PreTilt}(A, p)`. For {lean}`v`
continuous for an $`I`-adic topology with $`p \in I`, the hypothesis is the function obtained by
applying {name}`Valuation.IsContinuous.exists_pow_mul_lt` to the continuity hypothesis hv, the adic
hypothesis hI and the membership hypothesis hp ({name}`Valuation.IsContinuous.exists_pow_mul_lt`).
-/
noncomputable def preTilt (v : Valuation A Γ₀)
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) :
    Valuation (PreTilt A p) Γ₀ where
  toFun x := v x.untilt
  map_zero' := by simp [PreTilt.untilt_zero]
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' := map_untilt_add_le v hv

variable {v : Valuation A Γ₀} {hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b}

/-- The tilted valuation is {lean}`v` applied to the sharp. -/
@[simp]
theorem preTilt_apply (x : PreTilt A p) : v.preTilt hv x = v x.untilt :=
  (rfl)

/-- If $`v \le 1` on {lean}`A`, then $`v^\flat \le 1` on $`A^\flat`. -/
theorem preTilt_le_one (hle : ∀ a : A, v a ≤ 1) (x : PreTilt A p) : v.preTilt hv x ≤ 1 :=
  (preTilt_apply x).trans_le (hle _)

/-- If $`v \le 1` on {lean}`A` and $`t^\sharp` is a unit multiple of {lean}`ϖ`, then
$`v^\flat(t) = v(\varpi)`. -/
theorem preTilt_eq_of_associated (hle : ∀ a : A, v a ≤ 1) {t : PreTilt A p} {ϖ : A}
    (h : Associated t.untilt ϖ) : v.preTilt hv t = v ϖ := by
  obtain ⟨u, hu⟩ := h
  -- a valuation bounded by `1` takes the value `1` on units
  have hu1 : v u = 1 := le_antisymm (hle _) <| by
    simpa [← map_mul] using mul_le_of_le_one_right' (a := v u) (hle (u⁻¹ : Aˣ))
  rw [preTilt_apply, ← hu, map_mul, hu1, mul_one]

/-- *Continuity of the tilted valuation.* Let {lean}`A` carry an {lean}`I`-adic topology for which
{lean}`v` is continuous, and let $`t \in A^\flat` have $`t^\sharp \in I`. Then $`v^\flat` is
continuous for the {lean}`t`-adic topology of $`A^\flat`. For {lean}`A` integral perfectoid with the
$`\varpi`-adic topology, take $`I = (\varpi)` and $`t = \varpi^\flat`. -/
theorem isContinuous_preTilt [TopologicalSpace A] {I : Ideal A} (hI : IsAdic I)
    (hvc : v.IsContinuous) {t : PreTilt A p} (ht : t.untilt ∈ I)
    [TopologicalSpace (PreTilt A p)] (htop : IsAdic (span {t})) :
    (v.preTilt hv).IsContinuous := by
  rw [isContinuous_iff_of_isAdic_span_singleton htop]
  intro b hb
  obtain ⟨n, hn⟩ := hvc.exists_pow_mul_lt hI ht hb
  exact ⟨n, fun c ↦ by simpa using hn c.untilt⟩

/-- *Naturality of tilting.* For a ring homomorphism {lean}`f : A →+* B` of {lean}`p`-adically
complete rings and a {lean}`p`-adically continuous valuation {lean}`w` on {lean}`B`, tilting the
pullback of {lean}`w` along {lean}`f` is pulling back the tilt of {lean}`w` along
$`f^\flat` = {lean}`PreTilt.map p f`. -/
theorem preTilt_comap {B : Type*} [CommRing B] [Fact ¬IsUnit (p : B)]
    [IsAdicComplete (span {(p : B)}) B] (f : A →+* B) (w : Valuation B Γ₀)
    (hw : ∀ b : B, w b ≠ 0 → ∃ n : ℕ, ∀ c : B, w ((p : B) ^ n * c) < w b)
    (hwf : ∀ b : A, w.comap f b ≠ 0 → ∃ n : ℕ, ∀ c : A, w.comap f ((p : A) ^ n * c) < w.comap f b) :
    (w.comap f).preTilt hwf = (w.preTilt hw).comap (PreTilt.map p f) := by
  ext x
  simp

omit [Fact p.Prime] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] in
/-- A valuation continuous for the {lean}`p`-adic topology has $`v(p) < 1`. -/
theorem map_natCast_lt_one [Nontrivial Γ₀]
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b) : v p < 1 := by
  obtain ⟨n, hn⟩ := hv 1 (by simp)
  have hpn : v p ^ n < 1 := by simpa using hn 1
  by_contra! h
  exact (one_le_pow_of_one_le h n).not_gt hpn

open WittVector in
/-- *$`\theta` respects bounds on Teichmüller coordinates.* Let {lean}`v` be a valuation on
{lean}`A` continuous for the {lean}`p`-adic topology. If the Teichmüller coordinates $`z_n` of
$`z \in W(A^\flat)` satisfy $`v(z_n^\sharp) \le \gamma` for all $`n`, then
$`v(\theta z) \le \gamma`. -/
theorem map_fontaineTheta_le
    (hv : ∀ b : A, v b ≠ 0 → ∃ n : ℕ, ∀ c : A, v ((p : A) ^ n * c) < v b)
    {z : WittVector p (PreTilt A p)} {γ : Γ₀} (hz : ∀ n, v (z.teichmullerCoeff n).untilt ≤ γ) :
    v (fontaineTheta A p z) ≤ γ := by
  by_contra! hlt
  -- `θ z` is a finite sum of terms `zᵢ♯ pⁱ` of value at most `γ`, up to a multiple of `p ^ n`
  -- whose value is smaller than `v (θ z)`
  obtain ⟨n, hn⟩ := hv _ (zero_le.trans_lt hlt).ne'
  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul z n
  refine (max_lt hlt (hn (fontaineTheta A p b))).not_ge ?_
  conv_lhs => rw [hb]
  rw [map_add, map_sum, map_mul, map_pow, map_natCast]
  refine (v.map_add _ _).trans (max_le_max (v.map_sum_le fun i _ ↦ ?_) le_rfl)
  rw [map_mul, map_pow, map_natCast, fontaineTheta_teichmuller, map_mul, map_pow]
  have : Nontrivial Γ₀ := nontrivial_of_lt _ _ hlt
  exact (mul_le_of_le_one_right' (pow_le_one (map_natCast_lt_one hv).le _)).trans (hz i)

end Valuation
