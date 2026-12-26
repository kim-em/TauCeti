/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Integral
public import TauCeti.RingTheory.FormalGroup.Height.Ideal
public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.FormalGroup.Hazewinkel.NSMul
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Height ideals, primality, and regular sequences for Hazewinkel's formal group law

Let $`p` be a prime and let $`F_v` ({name}`TauCeti.hazewinkelIntegralFormalGroup` applied to $`p`
and $`v`) be Hazewinkel's integral formal group law specialized at $`v = (v_1, v_2, \ldots)` in a
commutative ring $`R`. Because the nonlinear coefficients of $`[p]_{F_v}(X)` below degree $`p^n` lie
in $`(v_1, \ldots, v_{n - 1})` and
$`\operatorname{coeff}(p^n, [p]_{F_v}) \equiv (1 - p^{p^n - 1}) v_n` modulo
$`(v_1, \ldots, v_{n - 1})`, Landweber's height ideals $`I_n(F_v)` ({name}`FormalGroup.heightIdeal`)
satisfy $`I_n(F_v) = (p, v_1, \ldots, v_{n - 1})` for $`n \ge 1`,
$`\operatorname{coeff}(p^n, [p]_{F_v}) \equiv v_n \pmod{I_n(F_v)}`, and
$`\bigsqcup_n I_n(F_v) = (p, v_1, v_2, \ldots)`.

Over a commutative ring of characteristic $`p`, $`I_n(F_v) = (v_1, \ldots, v_{n - 1})`, and over a
field of characteristic $`p` this characterizes the height of $`F_v` in terms of $`v`. Over
$`R[v_1, v_2, \ldots]`, each $`I_n(F_X)` ($`n \ge 1`) and $`\bigsqcup_n I_n(F_X)` is prime when
$`(p)` is prime in $`R`, both $`v_n` and $`\operatorname{coeff}(p^n, [p]_{F_X})` are regular on
$`R[v_1, v_2, \ldots] / I_n(F_X)`, and
$`(p, \operatorname{coeff}(p, [p]_{F_X}), \ldots, \operatorname{coeff}(p^n, [p]_{F_X}))` is a
regular sequence when $`p` is regular and non-unit on $`R`. Pulling back to
{name}`TauCeti.LazardRing` shows that the universal height ideals are strictly increasing with
proper union.

## Main results

* {forward}`TauCeti.heightIdeal_hazewinkelIntegralFormalGroup`,
  {forward}`TauCeti.heightIdeal_hazewinkelIntegralFormalGroup_of_charP`:
  $`I_n(F_v) = (p) \sqcup (v_1, \ldots, v_{n - 1})` for $`n \ge 1`, and $`(v_1, \ldots, v_{n - 1})`
  in characteristic $`p`.
* {forward}`TauCeti.coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_heightIdeal`:
  $`\operatorname{coeff}(p^n, [p]_{F_v}) - v_n \in I_n(F_v)` for $`n \ge 1`.
* {forward}`TauCeti.height_hazewinkelIntegralFormalGroup_eq_natCast_iff`,
  {forward}`TauCeti.height_hazewinkelIntegralFormalGroup_eq_top_iff`
* {forward}`TauCeti.isPrime_heightIdeal_hazewinkelIntegralFormalGroup_X`,
  {forward}`TauCeti.isPrime_heightIdeal_universalHazewinkelIntegralFormalGroup`
* {forward}`TauCeti.isSMulRegular_X_quotient_heightIdeal_hazewinkelIntegralFormalGroup_X`,
  {forward}`TauCeti.isRegular_coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_X`
* {forward}`TauCeti.LazardRing.strictMono_heightIdeal_formalGroup`,
  {forward}`TauCeti.LazardRing.iSup_heightIdeal_formalGroup_ne_top`

## References

* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_], Chapter I, §5.
* P. S. Landweber, _Homological properties of comodules over $`MU_*(MU)` and $`BP_*(BP)`_,
  Amer. J. Math. 98 (1976), 591–610.
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Chapter 4 and
  Appendix A2.
-/

public section

noncomputable section

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

private theorem coeff_pow_nsmulSeries_sub_mem_span_sup (v : ℕ+ → R) (n : ℕ+) :
    PowerSeries.coeff (p ^ (n : ℕ)) ((hazewinkelIntegralFormalGroup p v).nsmulSeries p) - v n ∈
      Ideal.span {(p : R)} ⊔ Ideal.span (v '' {i : ℕ+ | (i : ℕ) < n}) := by
  have hsub := Ideal.mem_sup_right (S := Ideal.span {(p : R)})
    (coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_span p v n)
  have hpow : (p : R) ^ (p ^ (n : ℕ) - 1) * v n ∈
      Ideal.span {(p : R)} ⊔ Ideal.span (v '' {i : ℕ+ | (i : ℕ) < n}) := by
    refine Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨(p : R) ^ (p ^ (n : ℕ) - 2) * v n, ?_⟩)
    have := Nat.one_lt_pow n.ne_zero hp.out.one_lt
    rw [← mul_assoc, ← pow_succ']; congr 2; omega
  convert Ideal.sub_mem _ hsub hpow using 1; ring

/-- *Generators of the height ideals of Hazewinkel's formal group law.* For $`n \ge 1`, the
{lean}`n`-th height ideal of {lean}`hazewinkelIntegralFormalGroup p v` is
$`(p, v_1, \ldots, v_{n - 1})`. -/
theorem heightIdeal_hazewinkelIntegralFormalGroup (v : ℕ+ → R) {n : ℕ} (hn : 0 < n) :
    (hazewinkelIntegralFormalGroup p v).heightIdeal p n =
      Ideal.span {(p : R)} ⊔ Ideal.span (v '' {i : ℕ+ | (i : ℕ) < n}) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · have hempty : {i : ℕ+ | (i : ℕ) < 1} = ∅ := by ext; simp
      rw [(hazewinkelIntegralFormalGroup p v).heightIdeal_one hp.out, hempty,
        Set.image_empty, Ideal.span_empty, sup_bot_eq]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      let k' : ℕ+ := k.succPNat
      have hk' : (k' : ℕ) = k + 1 := Nat.succPNat_coe k
      have hmem : v k' - PowerSeries.coeff (p ^ (k + 1))
          ((hazewinkelIntegralFormalGroup p v).nsmulSeries p) ∈
          (hazewinkelIntegralFormalGroup p v).heightIdeal p (k + 1) := by
        rw [ih k.succ_pos, ← neg_sub, Ideal.neg_mem_iff]
        simpa only [hk'] using coeff_pow_nsmulSeries_sub_mem_span_sup p v k'
      have hset : {i : ℕ+ | (i : ℕ) < k + 2} = insert k' {i : ℕ+ | (i : ℕ) < k + 1} := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, ← PNat.coe_inj, hk']; omega
      rw [(hazewinkelIntegralFormalGroup p v).heightIdeal_succ_eq_sup_of_sub_mem hp.out hmem,
        ih k.succ_pos, hset, Set.image_insert_eq, Ideal.span_insert, sup_assoc,
        sup_comm (Ideal.span {v k'})]

/-- *Hazewinkel's generator $`v_n` modulo $`I_n`.* For every $`n \ge 1`, the coefficient of
$`X^{p^n}` in $`[p]_{F_v}(X)` agrees with $`v_n` modulo the {lean}`n`-th height ideal $`I_n(F_v)`.
-/
theorem coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_heightIdeal
    (v : ℕ+ → R) (n : ℕ+) :
    PowerSeries.coeff (p ^ (n : ℕ)) ((hazewinkelIntegralFormalGroup p v).nsmulSeries p) - v n ∈
      (hazewinkelIntegralFormalGroup p v).heightIdeal p n := by
  rw [heightIdeal_hazewinkelIntegralFormalGroup p v n.pos]
  exact coeff_pow_nsmulSeries_sub_mem_span_sup p v n

/-- For $`n \ge 1`, adjoining $`v_n` to $`I_n(F_v)` gives $`I_{n + 1}(F_v)`. -/
theorem heightIdeal_hazewinkelIntegralFormalGroup_succ (v : ℕ+ → R) (n : ℕ+) :
    (hazewinkelIntegralFormalGroup p v).heightIdeal p ((n : ℕ) + 1) =
      (hazewinkelIntegralFormalGroup p v).heightIdeal p n ⊔ Ideal.span {v n} := by
  refine (hazewinkelIntegralFormalGroup p v).heightIdeal_succ_eq_sup_of_sub_mem hp.out ?_
  rw [← neg_sub, Ideal.neg_mem_iff]
  exact coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_heightIdeal p v n

/-- The supremum of all height ideals of {lean}`hazewinkelIntegralFormalGroup p v` is
$`(p, v_1, v_2, \ldots)`. -/
theorem iSup_heightIdeal_hazewinkelIntegralFormalGroup (v : ℕ+ → R) :
    ⨆ n, (hazewinkelIntegralFormalGroup p v).heightIdeal p n =
      Ideal.span {(p : R)} ⊔ Ideal.span (Set.range v) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (sup_le ?_ ?_)
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [heightIdeal_hazewinkelIntegralFormalGroup p v hn]
      exact sup_le_sup_left (Ideal.span_mono (Set.image_subset_range _ _)) _
  · rw [← (hazewinkelIntegralFormalGroup p v).heightIdeal_one hp.out]
    exact le_iSup (fun n ↦ (hazewinkelIntegralFormalGroup p v).heightIdeal p n) 1
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    refine IsMemLE.le_iff_mem_imp_mem.mp
      (le_iSup (fun n ↦ (hazewinkelIntegralFormalGroup p v).heightIdeal p n) ((i : ℕ) + 1)) ?_
    rw [heightIdeal_hazewinkelIntegralFormalGroup_succ p v i]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- For $`n \ge 1`, the {lean}`n`-th height ideal of
{lean}`universalHazewinkelIntegralFormalGroup p` over $`\mathbb{Z}[v_1, v_2, \ldots]` is
$`(p, v_1, \ldots, v_{n - 1})`. -/
theorem heightIdeal_universalHazewinkelIntegralFormalGroup {n : ℕ} (hn : 0 < n) :
    (universalHazewinkelIntegralFormalGroup p).heightIdeal p n =
      Ideal.span {(p : MvPolynomial ℕ+ ℤ)} ⊔
        Ideal.span ((MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ) '' {i : ℕ+ | (i : ℕ) < n}) := by
  rw [← hazewinkelIntegralFormalGroup_X, heightIdeal_hazewinkelIntegralFormalGroup p _ hn]

/-- The supremum of the height ideals of {lean}`universalHazewinkelIntegralFormalGroup p` is the
maximal graded ideal $`(p, v_1, v_2, \ldots)` of $`\mathbb{Z}[v_1, v_2, \ldots]`. -/
theorem iSup_heightIdeal_universalHazewinkelIntegralFormalGroup :
    ⨆ n, (universalHazewinkelIntegralFormalGroup p).heightIdeal p n =
      Ideal.span {(p : MvPolynomial ℕ+ ℤ)} ⊔
        Ideal.span (Set.range (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ)) := by
  rw [← hazewinkelIntegralFormalGroup_X, iSup_heightIdeal_hazewinkelIntegralFormalGroup]

/-- Over $`\mathbb{Z}[v_1, v_2, \ldots]`, the coefficient of $`X^{p^n}` in $`[p]` agrees with $`v_n`
modulo $`I_n`. -/
theorem coeff_pow_nsmulSeries_universalHazewinkelIntegralFormalGroup_sub_mem_heightIdeal (n : ℕ+) :
    PowerSeries.coeff (p ^ (n : ℕ)) ((universalHazewinkelIntegralFormalGroup p).nsmulSeries p) -
        MvPolynomial.X n ∈
      (universalHazewinkelIntegralFormalGroup p).heightIdeal p n := by
  rw [← hazewinkelIntegralFormalGroup_X]
  exact coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_heightIdeal p _ n

/-- Over a commutative ring of characteristic {lean}`p`, the {lean}`n`-th height ideal of $`F_v` is
generated by $`v_1, \ldots, v_{n - 1}` for every $`n : \mathbb{N}`. -/
theorem heightIdeal_hazewinkelIntegralFormalGroup_of_charP [CharP R p] (v : ℕ+ → R) (n : ℕ) :
    (hazewinkelIntegralFormalGroup p v).heightIdeal p n =
      Ideal.span (v '' {i : ℕ+ | (i : ℕ) < n}) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [heightIdeal_hazewinkelIntegralFormalGroup p v hn, CharP.cast_eq_zero R p,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]

end Ring

/-! ### Height over fields of characteristic $`p` -/

section Field

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Over a field of characteristic {lean}`p`, {lean}`hazewinkelIntegralFormalGroup p v` has height
at least {lean}`n` if and only if $`v_i = 0` for all $`1 \le i < n`. -/
theorem le_height_hazewinkelIntegralFormalGroup_iff (v : ℕ+ → K) {n : ℕ} :
    (n : ℕ∞) ≤ (hazewinkelIntegralFormalGroup p v).height p ↔
      ∀ i : ℕ+, (i : ℕ) < n → v i = 0 := by
  rw [← (hazewinkelIntegralFormalGroup p v).heightIdeal_eq_bot_iff_le_height,
    heightIdeal_hazewinkelIntegralFormalGroup_of_charP, Ideal.span_eq_bot]
  exact ⟨fun h i hi ↦ h (v i) ⟨i, hi, rfl⟩, by rintro h _ ⟨i, hi, rfl⟩; exact h i hi⟩

/-- Over a field of characteristic {lean}`p`, {lean}`hazewinkelIntegralFormalGroup p v` has finite
height $`n \ge 1` if and only if $`v_1 = \cdots = v_{n - 1} = 0` and $`v_n \ne 0`. -/
theorem height_hazewinkelIntegralFormalGroup_eq_natCast_iff (v : ℕ+ → K) (n : ℕ+) :
    (hazewinkelIntegralFormalGroup p v).height p = (n : ℕ) ↔
      (∀ i < n, v i = 0) ∧ v n ≠ 0 := by
  constructor
  · intro hh
    have hle := (le_height_hazewinkelIntegralFormalGroup_iff p v).mp hh.ge
    have hnle : ¬ (((n : ℕ) + 1 : ℕ) : ℕ∞) ≤ (hazewinkelIntegralFormalGroup p v).height p := by
      rw [hh, Nat.cast_le]; omega
    rw [le_height_hazewinkelIntegralFormalGroup_iff] at hnle
    refine ⟨hle, fun hvn ↦ hnle fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | heq
    exacts [hle i hlt, PNat.coe_inj.mp heq ▸ hvn]
  · rintro ⟨hle, hvn⟩
    have hle' := (le_height_hazewinkelIntegralFormalGroup_iff p v).mpr hle
    have hlt : (hazewinkelIntegralFormalGroup p v).height p < (((n : ℕ) + 1 : ℕ) : ℕ∞) := by
      rw [← not_le, le_height_hazewinkelIntegralFormalGroup_iff]
      exact fun hall ↦ hvn (hall n (Nat.lt_succ_self _))
    cases hh : (hazewinkelIntegralFormalGroup p v).height p with
    | top => simp [hh] at hlt
    | coe m =>
      rw [hh] at hle' hlt
      exact_mod_cast le_antisymm (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)) (Nat.cast_le.mp hle')

/-- Over a field of characteristic {lean}`p`, {lean}`hazewinkelIntegralFormalGroup p v` has infinite
height if and only if $`v = 0`. -/
theorem height_hazewinkelIntegralFormalGroup_eq_top_iff (v : ℕ+ → K) :
    (hazewinkelIntegralFormalGroup p v).height p = ⊤ ↔ v = 0 := by
  rw [← top_le_iff, ← ENat.forall_natCast_le_iff_le]
  simp only [le_top, forall_true_left, le_height_hazewinkelIntegralFormalGroup_iff, funext_iff,
    Pi.zero_apply]
  exact ⟨fun h i ↦ h ((i : ℕ) + 1) i (Nat.lt_succ_self _), fun h _ i _ ↦ h i⟩

end Field

/-! ### Primality, regularity, and the universal height filtration -/

section Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- If $`(p)` is a prime ideal of {lean}`R` (for instance $`R = \mathbb{Z}` or $`R = \mathbb{Z}_p`),
then for every $`n \ge 1` the {lean}`n`-th height ideal of
{lean}`hazewinkelIntegralFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)` over
$`R[v_1, v_2, \ldots]` is prime. -/
theorem isPrime_heightIdeal_hazewinkelIntegralFormalGroup_X {R : Type*} [CommRing R]
    (hprime : (Ideal.span {(p : R)}).IsPrime) {n : ℕ} (hn : 0 < n) :
    ((hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n).IsPrime := by
  have := hprime
  rw [heightIdeal_hazewinkelIntegralFormalGroup p _ hn,
    ← map_natCast (MvPolynomial.C (σ := ℕ+)), ← Set.image_singleton, ← Ideal.map_span,
    ← MvPolynomial.comap_map_quotient_mk_span_X_image]
  exact (MvPolynomial.span_X_image_isPrime _).comap _

/-- If $`(p)` is a prime ideal of {lean}`R`, then the union $`\bigsqcup_n I_n` of the height ideals
over $`R[v_1, v_2, \ldots]` is prime. -/
theorem isPrime_iSup_heightIdeal_hazewinkelIntegralFormalGroup_X {R : Type*} [CommRing R]
    (hprime : (Ideal.span {(p : R)}).IsPrime) :
    (⨆ n, (hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n).IsPrime := by
  have := hprime
  rw [iSup_heightIdeal_hazewinkelIntegralFormalGroup, ← Set.image_univ,
    ← map_natCast (MvPolynomial.C (σ := ℕ+)), ← Set.image_singleton, ← Ideal.map_span,
    ← MvPolynomial.comap_map_quotient_mk_span_X_image]
  exact (MvPolynomial.span_X_image_isPrime _).comap _

/-- For every $`n \ge 1`, the {lean}`n`-th height ideal $`(p, v_1, \ldots, v_{n - 1})` of
{lean}`universalHazewinkelIntegralFormalGroup p` over $`\mathbb{Z}[v_1, v_2, \ldots]` is prime. -/
theorem isPrime_heightIdeal_universalHazewinkelIntegralFormalGroup {n : ℕ} (hn : 0 < n) :
    ((universalHazewinkelIntegralFormalGroup p).heightIdeal p n).IsPrime := by
  rw [← hazewinkelIntegralFormalGroup_X]
  exact isPrime_heightIdeal_hazewinkelIntegralFormalGroup_X p
    (Int.ideal_span_isMaximal_of_prime p).isPrime hn

/-- The supremum $`\bigsqcup_n I_n = (p, v_1, v_2, \ldots)` of the height ideals of
{lean}`universalHazewinkelIntegralFormalGroup p` over $`\mathbb{Z}[v_1, v_2, \ldots]` is prime. -/
theorem isPrime_iSup_heightIdeal_universalHazewinkelIntegralFormalGroup :
    (⨆ n, (universalHazewinkelIntegralFormalGroup p).heightIdeal p n).IsPrime := by
  rw [← hazewinkelIntegralFormalGroup_X]
  exact isPrime_iSup_heightIdeal_hazewinkelIntegralFormalGroup_X p
    (Int.ideal_span_isMaximal_of_prime p).isPrime

/-- If $`(p) \ne \top` in {lean}`R`, then the supremum $`\bigsqcup_n I_n` of the height ideals over
$`R[v_1, v_2, \ldots]` is a proper ideal. -/
theorem iSup_heightIdeal_hazewinkelIntegralFormalGroup_X_ne_top {R : Type*} [CommRing R]
    (hptop : Ideal.span {(p : R)} ≠ ⊤) :
    ⨆ n, (hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n ≠ ⊤ := by
  have : Nontrivial (R ⧸ Ideal.span {(p : R)}) := Ideal.Quotient.nontrivial_iff.mpr hptop
  rw [iSup_heightIdeal_hazewinkelIntegralFormalGroup, ← Set.image_univ,
    ← map_natCast (MvPolynomial.C (σ := ℕ+)), ← Set.image_singleton, ← Ideal.map_span,
    ← MvPolynomial.comap_map_quotient_mk_span_X_image]
  intro htop
  rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, ← Ideal.eq_top_iff_one] at htop
  have hle : Ideal.span ((MvPolynomial.X :
      ℕ+ → MvPolynomial ℕ+ (R ⧸ Ideal.span {(p : R)})) '' Set.univ) ≤
      RingHom.ker MvPolynomial.constantCoeff := by
    rw [Ideal.span_le]; rintro _ ⟨i, -, rfl⟩; simp
  exact RingHom.ker_ne_top MvPolynomial.constantCoeff (top_le_iff.mp (htop ▸ hle))

/-- If $`(p) \ne \top` in {lean}`R`, then every height ideal $`I_n` over $`R[v_1, v_2, \ldots]` is a
proper ideal. -/
theorem heightIdeal_hazewinkelIntegralFormalGroup_X_ne_top {R : Type*} [CommRing R]
    (hptop : Ideal.span {(p : R)} ≠ ⊤) (n : ℕ) :
    (hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n ≠ ⊤ :=
  ne_top_of_le_ne_top (iSup_heightIdeal_hazewinkelIntegralFormalGroup_X_ne_top p hptop)
    (le_iSup (fun m ↦ (hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p m) n)

/-- If $`(p : R) \ne 0` and $`(p) \ne \top` in {lean}`R`, then the height ideals
$`I_0 < I_1 < I_2 < \cdots` over $`R[v_1, v_2, \ldots]` are strictly increasing. -/
theorem strictMono_heightIdeal_hazewinkelIntegralFormalGroup_X {R : Type*} [CommRing R]
    (hp0 : (p : R) ≠ 0) (hptop : Ideal.span {(p : R)} ≠ ⊤) :
    StrictMono ((hazewinkelIntegralFormalGroup p
      (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p) := by
  have : Nontrivial (R ⧸ Ideal.span {(p : R)}) := Ideal.Quotient.nontrivial_iff.mpr hptop
  refine strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne
    ((hazewinkelIntegralFormalGroup p _).heightIdeal_mono n.le_succ) fun heq ↦ ?_
  rcases n with _ | m
  · rw [FormalGroup.heightIdeal_zero,
      (hazewinkelIntegralFormalGroup p _).heightIdeal_one hp.out] at heq
    have hmem : (p : MvPolynomial ℕ+ R) ∈ (⊥ : Ideal (MvPolynomial ℕ+ R)) :=
      heq.symm ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_bot, ← map_natCast MvPolynomial.C] at hmem
    exact hp0 (by simpa using congrArg MvPolynomial.constantCoeff hmem)
  · let m' : ℕ+ := m.succPNat
    have hm' : (m' : ℕ) = m + 1 := Nat.succPNat_coe m
    have hin : (MvPolynomial.X m' : MvPolynomial ℕ+ R) ∈
        (hazewinkelIntegralFormalGroup p
          (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p (m + 2) := by
      have hm2 : m + 2 = (m' : ℕ) + 1 := by rw [hm']
      rw [hm2, heightIdeal_hazewinkelIntegralFormalGroup_succ]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [← heq, heightIdeal_hazewinkelIntegralFormalGroup p _ m.succ_pos,
      ← map_natCast (MvPolynomial.C (σ := ℕ+)), ← Set.image_singleton, ← Ideal.map_span,
      ← MvPolynomial.comap_map_quotient_mk_span_X_image, Ideal.mem_comap, MvPolynomial.map_X] at hin
    classical
    rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker, RingHom.coe_coe,
      MvPolynomial.aeval_X] at hin
    simp [hm'] at hin

/-- For every commutative ring {lean}`R` and $`n : \mathbb{N}+`, the generator
{lean}`(MvPolynomial.X n : MvPolynomial ℕ+ R)` is regular on the quotient
$`R[v_1, v_2, \ldots] / I_n`. -/
theorem isSMulRegular_X_quotient_heightIdeal_hazewinkelIntegralFormalGroup_X
    (R : Type*) [CommRing R] (n : ℕ+) :
    IsSMulRegular
      (MvPolynomial ℕ+ R ⧸ (hazewinkelIntegralFormalGroup p
        (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n)
      (MvPolynomial.X n : MvPolynomial ℕ+ R) := by
  rw [heightIdeal_hazewinkelIntegralFormalGroup p _ n.pos,
    ← map_natCast (MvPolynomial.C (σ := ℕ+)), ← Set.image_singleton, ← Ideal.map_span]
  exact MvPolynomial.isSMulRegular_X_quotient_map_C_sup_span_X_image _ _ (by simp)

/-- For every commutative ring {lean}`R` and $`n : \mathbb{N}+`, the $`p^n`-th coefficient of
$`[p]_{F_X}` is regular on the quotient $`R[v_1, v_2, \ldots] / I_n`. -/
theorem isSMulRegular_coeff_nsmulSeries_quotient_heightIdeal_hazewinkelIntegralFormalGroup_X
    (R : Type*) [CommRing R] (n : ℕ+) :
    IsSMulRegular
      (MvPolynomial ℕ+ R ⧸ (hazewinkelIntegralFormalGroup p
        (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n)
      (PowerSeries.coeff (p ^ (n : ℕ)) ((hazewinkelIntegralFormalGroup p
        (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).nsmulSeries p)) := by
  set I := (hazewinkelIntegralFormalGroup p
    (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).heightIdeal p n
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  have hsub := Ideal.sub_mem I hf (Ideal.mul_mem_right f I
    (coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_sub_mem_heightIdeal p _ n))
  rw [smul_eq_mul, sub_mul, sub_sub_cancel, ← smul_eq_mul] at hsub
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem I (MvPolynomial.X n)).mp
    (isSMulRegular_X_quotient_heightIdeal_hazewinkelIntegralFormalGroup_X p R n) f hsub

/-- *Landweber's regular sequence of $`[p]`-series coefficients.* If $`(p : R)` is regular on
{lean}`R` and $`(p) \ne \top`, then
$`(p, \operatorname{coeff}(p, [p]_{F_X}), \ldots, \operatorname{coeff}(p^n, [p]_{F_X}))` is a
regular sequence on $`R[v_1, v_2, \ldots]`. -/
theorem isRegular_coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_X {R : Type*} [CommRing R]
    (hpreg : IsSMulRegular R (p : R)) (hptop : Ideal.span {(p : R)} ≠ ⊤) (n : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial ℕ+ R)
      ((List.range (n + 1)).map fun i ↦
        PowerSeries.coeff (p ^ i) ((hazewinkelIntegralFormalGroup p
          (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)).nsmulSeries p)) := by
  set F := hazewinkelIntegralFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ R)
  set rs := (List.range (n + 1)).map fun i ↦ PowerSeries.coeff (p ^ i) (F.nsmulSeries p)
  have htake (j : ℕ) (hj : j ≤ n + 1) : (List.range (n + 1)).take j = List.range j :=
    List.ext_getElem (by simp; omega) fun i _ _ ↦ by simp
  have hspan (j : ℕ) (hj : j ≤ n + 1) : Ideal.ofList (rs.take j) = F.heightIdeal p j := by
    rw [F.heightIdeal_eq_span hp.out j, Ideal.ofList]
    simp only [rs, ← List.map_take, htake j hj]
    congr 1; ext x; simp [Set.mem_image]
  refine ⟨⟨fun j hj ↦ ?_⟩, ?_⟩
  · have hj' : j < n + 1 := by simpa [rs] using hj
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hspan j hj'.le]
    rcases j with _ | k
    · rw [FormalGroup.heightIdeal_zero, isSMulRegular_quotient_iff_mem_of_smul_mem]
      simp only [rs, List.getElem_map, List.getElem_range, pow_zero, F.coeff_one_nsmulSeries]
      intro f hf; rw [Ideal.mem_bot] at hf ⊢
      have hreg : IsSMulRegular (MvPolynomial ℕ+ R) (p : MvPolynomial ℕ+ R) := by
        simpa only [map_natCast] using
          (MvPolynomial.isSMulRegular_C_iff (σ := ℕ+) (r := (p : R))).mpr hpreg
      exact hreg (hf.trans (smul_zero _).symm)
    · simp only [rs, List.getElem_map, List.getElem_range]
      have hreg :=
        isSMulRegular_coeff_nsmulSeries_quotient_heightIdeal_hazewinkelIntegralFormalGroup_X
          p R k.succPNat
      rwa [Nat.succPNat_coe, Nat.succ_eq_add_one] at hreg
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm,
      ← List.take_of_length_le (i := n + 1) (l := rs) (by simp [rs]), hspan (n + 1) le_rfl]
    exact heightIdeal_hazewinkelIntegralFormalGroup_X_ne_top p hptop (n + 1)

/-- Over $`\mathbb{Z}[v_1, v_2, \ldots]`, the $`[p]`-series coefficients
$`(p, \operatorname{coeff}(p, [p]_F), \ldots, \operatorname{coeff}(p^n, [p]_F))` of
{lean}`universalHazewinkelIntegralFormalGroup p` form a regular sequence for every
$`n : \mathbb{N}`. -/
theorem isRegular_coeff_pow_nsmulSeries_universalHazewinkelIntegralFormalGroup (n : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial ℕ+ ℤ)
      ((List.range (n + 1)).map fun i ↦
        PowerSeries.coeff (p ^ i)
          ((universalHazewinkelIntegralFormalGroup p).nsmulSeries p)) := by
  rw [← hazewinkelIntegralFormalGroup_X]
  exact isRegular_coeff_pow_nsmulSeries_hazewinkelIntegralFormalGroup_X p
    (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) h)
    (Int.ideal_span_isMaximal_of_prime p).ne_top n

end Polynomial

namespace LazardRing

variable (p : ℕ) [hp : Fact p.Prime]

/-- The supremum $`\bigsqcup_n I_n` of the height ideals of the universal formal group law over
{name}`LazardRing` is a proper ideal. -/
theorem iSup_heightIdeal_formalGroup_ne_top :
    ⨆ n, formalGroup.heightIdeal p n ≠ ⊤ := by
  intro htop
  have hmap := congrArg (Ideal.map (lift
    ⟨hazewinkelIntegralFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ),
      inferInstance⟩)) htop
  rw [Ideal.map_iSup, Ideal.map_top] at hmap
  simp only [FormalGroup.map_heightIdeal, map_lift] at hmap
  exact iSup_heightIdeal_hazewinkelIntegralFormalGroup_X_ne_top p
    (Int.ideal_span_isMaximal_of_prime p).ne_top hmap

/-- Every height ideal $`I_n` of the universal formal group law over {name}`LazardRing` is proper.
-/
theorem heightIdeal_formalGroup_ne_top (n : ℕ) :
    formalGroup.heightIdeal p n ≠ ⊤ :=
  ne_top_of_le_ne_top (iSup_heightIdeal_formalGroup_ne_top p)
    (le_iSup (fun m ↦ formalGroup.heightIdeal p m) n)

/-- The height ideals $`I_0 < I_1 < I_2 < \cdots` of the universal formal group law over
{name}`LazardRing` are strictly increasing. -/
theorem strictMono_heightIdeal_formalGroup :
    StrictMono (formalGroup.heightIdeal p) := by
  have hstrict := strictMono_heightIdeal_hazewinkelIntegralFormalGroup_X p (R := ℤ)
    (Nat.cast_ne_zero.mpr hp.out.ne_zero) (Int.ideal_span_isMaximal_of_prime p).ne_top
  intro m n hmn
  refine lt_of_le_of_ne (formalGroup.heightIdeal_mono hmn.le) fun heq ↦ (hstrict hmn).ne ?_
  simpa only [FormalGroup.map_heightIdeal, map_lift] using congrArg (Ideal.map (lift
    ⟨hazewinkelIntegralFormalGroup p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ),
      inferInstance⟩)) heq

end LazardRing

end TauCeti
