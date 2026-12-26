/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization
import TauCeti.RingTheory.PowerSeries.Dvd
import scripts.DocRoles

set_option doc.verso true

/-!
# The completion at a single order as a power series ring

Let $`\zeta` be a root of the cyclotomic polynomial $`\Phi_n` in an $`R`-algebra $`B`. The Taylor
expansion of $`\Phi_n` at $`\zeta` is $`X` times a unit of $`B[\![X]\!]`, that is $`\Phi_n` is a
uniformizer, exactly when $`\Phi_n'(\zeta)` is a unit of $`B`. Let $`R[q]^n` be the completion of
$`R[q]` at the single order $`n`. If $`\Phi_n` divides every polynomial vanishing at $`\zeta` and
$`\Phi_n'(\zeta)` is a non-zero-divisor, then $`X^k` divides the Taylor expansion at $`\zeta` of
$`x \in R[q]^n` exactly when $`\Phi_n^k` divides $`x`, so the expansion is injective. If
$`\Phi_n'(\zeta)` is a unit and $`\zeta` generates $`B`, every power series is an expansion. In
particular, if all three hold, the expansion at $`\zeta` is an isomorphism
$`R[q]^n \simeq B[\![X]\!]`.

For $`n \in S`, if $`\Phi_n` is coprime to the cyclotomic polynomials of the other orders of $`S`,
the restriction from $`R[q]^S` to $`R[q]^n` is surjective. So if moreover $`\Phi_n'(\zeta)` is a
unit and $`\zeta` generates $`B`, the Taylor expansion of $`R[q]^S` at $`\zeta` is surjective. If
$`R` is nonzero and $`S` contains a positive order $`m \ne n` whose cyclotomic polynomial is coprime
to those of the other orders of $`S`, the expansion is not injective. Both apply over every
$`\mathbb{Q}`-algebra $`R`, where $`\Phi_n` is separable and distinct cyclotomic polynomials are
coprime, and for instance to $`\mathbb{Z}[q]^{1, 6}`, as $`\Phi_1` and $`\Phi_6` are coprime over
$`\mathbb{Z}`. Over $`\mathbb{Q}` itself, $`\Phi_n` is irreducible, so it divides every polynomial
vanishing at a root $`\zeta` in a nonzero $`\mathbb{Q}`-algebra $`B`. Hence, if $`\zeta` generates
$`B`, for instance if $`\zeta` is a primitive $`n`-th root of unity in $`B = \mathbb{Q}(\zeta_n)`,
the expansion at $`\zeta` is an isomorphism $`\mathbb{Q}[q]^n \simeq B[\![X]\!]`, $`X = q - \zeta`.

## Main results

* {forward}`TauCeti.CycloCompletion.associated_X_taylorAt_fromPoly_cyclotomic_iff`: the Taylor
  expansion of $`\Phi_n` at $`\zeta` is $`X` times a unit if and only if $`\Phi_n'(\zeta)` is a
  unit.
* {forward}`TauCeti.CycloCompletion.X_pow_dvd_taylorAt_iff`: $`X^k` divides the Taylor expansion of
  an element of $`R[q]^n` if and only if $`\Phi_n^k` divides the element.
* {forward}`TauCeti.CycloCompletion.taylorAt_singleton_injective`,
  {forward}`TauCeti.CycloCompletion.taylorAt_singleton_surjective`: the Taylor expansion of
  $`R[q]^n` at $`\zeta` is injective under the hypotheses of
  {forward (full := TauCeti.CycloCompletion.X_pow_dvd_taylorAt_iff)}`X_pow_dvd_taylorAt_iff`, and it
  is surjective if $`\Phi_n'(\zeta)` is a unit and $`\zeta` generates $`B`.
* {forward}`TauCeti.CycloCompletion.taylorAt_surjective`,
  {forward}`TauCeti.CycloCompletion.taylorAt_not_injective`: under coprimality of the cyclotomic
  polynomials, the Taylor expansion of $`R[q]^S` is surjective at a root of $`\Phi_n` generating
  $`B` with $`\Phi_n'(\zeta)` a unit, and it is not injective if $`R` is nonzero and $`S` contains
  another positive order.
* {forward}`TauCeti.CycloCompletion.taylorAt_surjective_of_algebraRat`,
  {forward}`TauCeti.CycloCompletion.taylorAt_not_injective_of_algebraRat`: the same over a
  $`\mathbb{Q}`-algebra, without the coprimality and unit hypotheses.
* {forward}`TauCeti.CycloCompletion.taylorAt_singleton_bijective_rat`: the Taylor expansion of
  $`\mathbb{Q}[q]^n` at a root $`\zeta` of $`\Phi_n` generating a nonzero $`\mathbb{Q}`-algebra $`B`
  is a bijection onto $`B[\![X]\!]`.

## References

* K. Habiro, _Cyclotomic completions of polynomial rings_, Publ. Res. Inst. Math. Sci. *40* (2004),
  1127–1146, §1, p. 1128, and §7.5, pp. 1145–1146: over $`\mathbb{Q}` the completion at a set $`S`
  of positive orders is the product of the completions at the single orders of $`S`, and the
  restrictions to proper subsets of $`S` are surjective but not injective.
-/

public section

open Polynomial

open scoped PowerSeries nonZeroDivisors

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [CommRing B] [Algebra R B] {ζ : B}

/-- *$`\Phi_n` is a uniformizer at a simple root*: the Taylor expansion of $`\Phi_n` at its root
{lean}`ζ` is {name}`X` times a unit of {lean}`B⟦X⟧` if and only if $`\Phi_n'(\zeta)` is a unit. -/
theorem associated_X_taylorAt_fromPoly_cyclotomic_iff {S : Set ℕ} (hn : n ∈ S)
    (hζ : aeval ζ (cyclotomic n R) = 0) :
    Associated PowerSeries.X (taylorAt hn ζ hζ (fromPoly R S (cyclotomic n R))) ↔
      IsUnit (aeval ζ (derivative (cyclotomic n R))) := by
  rw [PowerSeries.associated_X_iff, coeff_taylorAt_fromPoly, hasseDeriv_one,
    and_iff_right (by rw [constantCoeff_taylorAt, evalRoot_fromPoly, hζ])]

section Singleton

variable (hζ : aeval ζ (cyclotomic n R) = 0)

section Injective

variable (hdvd : ∀ p : R[X], aeval ζ p = 0 → cyclotomic n R ∣ p)
include hdvd

/-- *The order of the Taylor expansion*: if $`\Phi_n` divides every polynomial vanishing at
{lean}`ζ` and $`\Phi_n'(\zeta)` is a non-zero-divisor, then $`X^k` divides the Taylor expansion at
{lean}`ζ` of an element {lean}`x` of the completion $`R[q]^n` at the single order {lean}`n` exactly
when $`\Phi_n^k` divides {lean}`x`. -/
theorem X_pow_dvd_taylorAt_iff (hd : aeval ζ (derivative (cyclotomic n R)) ∈ B⁰)
    {x : CycloCompletion R {n}} {k : ℕ} :
    PowerSeries.X ^ k ∣ taylorAt (Set.mem_singleton n) ζ hζ x ↔
      fromPoly R {n} (cyclotomic n R) ^ k ∣ x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩ : cycloIndex R {n}) x)
  have hx : fromPoly R {n} (cyclotomic n R) ^ k ∣ x ↔ cyclotomic n R ^ k ∣ p := by
    rw [← map_pow]
    exact (proj_eq_zero_iff_dvd _ x).symm.trans (by rw [← hp, AdjoinRoot.mk_eq_zero])
  rw [hx, pow_dvd_iff_forall_aeval_hasseDeriv_eq_zero hζ hdvd hd, PowerSeries.X_pow_dvd_iff]
  exact forall₂_congr fun i hi ↦ by
    rw [coeff_taylorAt_of_proj_eq_mk _ ζ hζ (pow_dvd_pow _ hi) hp.symm]

/-- If $`\Phi_n` divides every polynomial vanishing at {lean}`ζ` and $`\Phi_n'(\zeta)` is a
non-zero-divisor, the Taylor expansion at {lean}`ζ` of the completion $`R[q]^n` at the single order
{lean}`n` is injective. -/
theorem taylorAt_singleton_injective (hd : aeval ζ (derivative (cyclotomic n R)) ∈ B⁰) :
    Function.Injective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  -- Every power of `Φ_n` divides an element `x` of the kernel, and every index divides a power.
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  ext f
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_cyclotomic_dvd_pow
    (fun m hm _ ↦ ⟨1, by rw [Set.mem_singleton_iff.1 hm, pow_one]⟩) f.property
  have h0 := (proj_eq_zero_iff_dvd
    (⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩ : cycloIndex R {n}) x).2 <| by
      rw [map_pow]
      exact (X_pow_dvd_taylorAt_iff hζ hdvd hd).1 (hx ▸ dvd_zero _)
  rw [← algHomOfDvd_proj (j := ⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩) hk x,
    h0, map_zero, map_zero]

end Injective

/-- The successive approximation behind {forward}`taylorAt_singleton_surjective`: if
$`\Phi_n'(\zeta)` is a unit and {lean}`ζ` generates {lean}`B`, every power series {lean}`g` is
approximated by the expansions of polynomials $`p(N)`, with $`X^N` dividing the difference and
$`\Phi_n^N` dividing $`p(N + 1) - p(N)`. -/
private theorem exists_fromPoly_approx (hd : IsUnit (aeval ζ (derivative (cyclotomic n R))))
    (hgen : Algebra.adjoin R {ζ} = ⊤) (g : B⟦X⟧) :
    ∃ p : ℕ → R[X], ∀ N, PowerSeries.X ^ N ∣
      taylorAt (Set.mem_singleton n) ζ hζ (fromPoly R {n} (p N)) - g ∧
        cyclotomic n R ^ N ∣ p (N + 1) - p N := by
  -- The expansion of `Φ_n` is `X * u`, and `v` inverts the constant coefficient of the unit `u`.
  obtain ⟨u, hu⟩ := (associated_X_taylorAt_fromPoly_cyclotomic_iff (Set.mem_singleton n) hζ).2 hd
  obtain ⟨v, hv⟩ := (u.isUnit.map PowerSeries.constantCoeff).exists_right_inv
  set T := taylorAt (Set.mem_singleton n) ζ hζ
  -- Every element of `B` is the value at `ζ` of a polynomial.
  choose h hh using (AlgHom.range_eq_top (aeval (R := R) ζ)).1
    (by rw [← Algebra.adjoin_singleton_eq_range_aeval, hgen])
  -- `p (N + 1)` adds to `p N` a multiple of `Φ_n ^ N` that removes the coefficient of `X ^ N`.
  let p : ℕ → R[X] := fun N ↦ Nat.rec 0 (fun N q ↦ q +
    h (-PowerSeries.coeff N (T (fromPoly R {n} q) - g) * v ^ N) * cyclotomic n R ^ N) N
  have hp_succ (N : ℕ) : p (N + 1) =
      p N + h (-PowerSeries.coeff N (T (fromPoly R {n} (p N)) - g) * v ^ N) * cyclotomic n R ^ N :=
    rfl
  refine ⟨p, fun N ↦ ⟨?_, by rw [hp_succ, add_sub_cancel_left]; exact dvd_mul_left _ _⟩⟩
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨r, hr⟩ := ih
    rw [hp_succ]
    set a := PowerSeries.coeff N (T (fromPoly R {n} (p N)) - g)
    have hra : PowerSeries.constantCoeff r = a := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul r N 0,
        zero_add, ← hr]
    have hstep : T (fromPoly R {n} (p N + h (-a * v ^ N) * cyclotomic n R ^ N)) - g =
        PowerSeries.X ^ N * (r + T (fromPoly R {n} (h (-a * v ^ N))) * (u : B⟦X⟧) ^ N) := by
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hu]
      linear_combination hr
    have huv : (PowerSeries.constantCoeff (u : B⟦X⟧) * v) ^ N = 1 := by rw [hv, one_pow]
    rw [hstep, pow_succ]
    refine mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 ?_)
    rw [map_add, map_mul, map_pow, hra, constantCoeff_taylorAt, evalRoot_fromPoly, hh]
    linear_combination (-a) * huv

/-- If $`\Phi_n'(\zeta)` is a unit and {lean}`ζ` generates {lean}`B`, the Taylor expansion at
{lean}`ζ` of the completion $`R[q]^n` at the single order {lean}`n` is surjective. -/
theorem taylorAt_singleton_surjective (hd : IsUnit (aeval ζ (derivative (cyclotomic n R))))
    (hgen : Algebra.adjoin R {ζ} = ⊤) :
    Function.Surjective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  intro g
  rcases n.eq_zero_or_pos with rfl | hpos
  · -- `Φ_0 = 1` has a root only in the zero ring.
    have : Subsingleton B := subsingleton_of_zero_eq_one (by simpa using hζ.symm)
    exact ⟨0, PowerSeries.ext fun _ ↦ Subsingleton.elim _ _⟩
  -- The preimage of `g` is the limit of the approximations `p N`.
  obtain ⟨p, hp⟩ := exists_fromPoly_approx hζ hd hgen g
  -- The chain of indices of `{n}` divides the powers of `Φ_n`, so the `p N` are compatible.
  have hchain (N : ℕ) : cycloChain R {n} N ∣ p (N + 1) - p N := by
    classical
    refine Dvd.dvd.trans ?_ (hp N).2
    rw [cycloChain_def, ← Finset.prod_singleton (fun m ↦ cyclotomic m R ^ N) n]
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun m hm ↦
      Finset.mem_singleton.2 (Finset.mem_filter.1 hm).2
  obtain ⟨x, hx⟩ := exists_proj_cycloChainIndex_eq_mk hchain
  refine ⟨x, PowerSeries.ext fun k ↦ ?_⟩
  have hf : cyclotomic n R ^ (k + 1) ∣ (cycloChainIndex R {n} (k + n) : R[X]) := by
    rw [coe_cycloChainIndex]
    exact cyclotomic_pow_dvd_cycloChain (Set.mem_singleton n) hpos (by omega) (by omega)
  rw [coeff_taylorAt_of_proj_eq_mk _ ζ hζ hf (hx (k + n)),
    ← coeff_taylorAt_fromPoly (Set.mem_singleton n) ζ hζ, ← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.1 (hp (k + n)).1 k (by omega)

end Singleton

/-- If $`\Phi_n` is coprime to the cyclotomic polynomials of the other orders of {lean}`S`,
$`\Phi_n'(\zeta)` is a unit and {lean}`ζ` generates {lean}`B`, the Taylor expansion of $`R[q]^S` at
{lean}`ζ` is surjective. -/
theorem taylorAt_surjective {S : Set ℕ} (hn : n ∈ S) (hζ : aeval ζ (cyclotomic n R) = 0)
    (hT : ∀ m ∈ S \ {n}, IsCoprime (cyclotomic n R) (cyclotomic m R))
    (hd : IsUnit (aeval ζ (derivative (cyclotomic n R)))) (hgen : Algebra.adjoin R {ζ} = ⊤) :
    Function.Surjective (taylorAt hn ζ hζ) := by
  -- The expansion factors through the restriction to `{n}`, which is surjective.
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  intro g
  obtain ⟨y, rfl⟩ := taylorAt_singleton_surjective hζ hd hgen g
  obtain ⟨x, rfl⟩ :=
    restrict_surjective hnS (fun a ha m hm ↦ Set.mem_singleton_iff.1 ha ▸ hT m hm) y
  exact ⟨x, (taylorAt_restrict hnS (Set.mem_singleton n) hζ x).symm⟩

/-- If {lean}`R` is nonzero and {lean}`S` contains a positive order $`m \ne n` such that $`\Phi_m`
is coprime to the cyclotomic polynomials of the other orders of {lean}`S`, the Taylor expansion of
$`R[q]^S` at a root {lean}`ζ` of $`\Phi_n` is not injective. -/
theorem taylorAt_not_injective [Nontrivial R] {S : Set ℕ} (hn : n ∈ S) {m : ℕ} (hm : m ∈ S)
    (hmn : m ≠ n) (hm0 : 0 < m) (hT : ∀ b ∈ S \ {m}, IsCoprime (cyclotomic m R) (cyclotomic b R))
    (hζ : aeval ζ (cyclotomic n R) = 0) :
    ¬Function.Injective (taylorAt hn ζ hζ) := by
  have hmS : {m} ⊆ S := Set.singleton_subset_iff.2 hm
  have hT' : ∀ a ∈ ({m} : Set ℕ), ∀ b ∈ S \ {m}, IsCoprime (cyclotomic a R) (cyclotomic b R) :=
    fun a ha b hb ↦ Set.mem_singleton_iff.1 ha ▸ hT b hb
  -- The element restricting to `1` on `{m}` and to `0` on `S \ {m}` is nonzero, and its expansion
  -- at `ζ` is that of its restriction to `S \ {m}`, which is zero.
  have hne : restrictProjector hmS hT' ≠ 0 := by
    have := nontrivial_of_pos (R := R) (Set.mem_singleton m) hm0
    intro h
    simpa [h] using restrict_restrictProjector hmS hT'
  refine fun hinj ↦ hne (hinj ?_)
  have hnT : n ∈ S \ {m} := ⟨hn, Ne.symm hmn⟩
  rw [map_zero, ← taylorAt_restrict Set.sdiff_subset hnT hζ, restrict_sdiff_restrictProjector,
    map_zero]

section Rat

variable [Algebra ℚ R]

/-- Over a $`\mathbb{Q}`-algebra {lean}`R`, the Taylor expansion of $`R[q]^S` at a root {lean}`ζ` of
$`\Phi_n` generating {lean}`B` is surjective. -/
theorem taylorAt_surjective_of_algebraRat {S : Set ℕ} (hn : n ∈ S)
    (hζ : aeval ζ (cyclotomic n R) = 0) (hgen : Algebra.adjoin R {ζ} = ⊤) :
    Function.Surjective (taylorAt hn ζ hζ) := by
  -- Distinct cyclotomic polynomials are coprime, and `Φ_n` is separable over `ℚ`, hence over `R`.
  have hsep : (cyclotomic n R).Separable := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.2 h0⟩
      simpa using (separable_cyclotomic n ℚ).map (f := algebraMap ℚ R)
  exact taylorAt_surjective hn hζ (fun m hm ↦ isCoprime_cyclotomic fun h ↦ hm.2 h.symm)
    (isUnit_aeval_of_isCoprime hζ hsep) hgen

/-- Over a nonzero $`\mathbb{Q}`-algebra {lean}`R`, if {lean}`S` contains a positive order other
than {lean}`n`, the Taylor expansion of $`R[q]^S` at a root {lean}`ζ` of $`\Phi_n` is not injective.
-/
theorem taylorAt_not_injective_of_algebraRat [Nontrivial R] {S : Set ℕ} (hn : n ∈ S) {m : ℕ}
    (hm : m ∈ S) (hmn : m ≠ n) (hm0 : 0 < m) (hζ : aeval ζ (cyclotomic n R) = 0) :
    ¬Function.Injective (taylorAt hn ζ hζ) :=
  taylorAt_not_injective hn hm hmn hm0 (fun _ hb ↦ isCoprime_cyclotomic fun h ↦ hb.2 h.symm) hζ

end Rat

/-- *The completion of $`\mathbb{Q}[q]` at a single order is a power series ring.* If {lean}`ζ` is a
root of $`\Phi_n` generating a nonzero $`\mathbb{Q}`-algebra {lean}`B`, for instance a primitive
{lean}`n`-th root of unity in $`B = \mathbb{Q}(\zeta_n)`, the Taylor expansion at {lean}`ζ` is a
bijection $`\mathbb{Q}[q]^n \to B[\![X]\!]`, $`X = q - \zeta`. -/
theorem taylorAt_singleton_bijective_rat [Nontrivial B] [Algebra ℚ B]
    (hζ : aeval ζ (cyclotomic n ℚ) = 0) (hgen : Algebra.adjoin ℚ {ζ} = ⊤) :
    Function.Bijective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hζ
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.2 hpos.ne'⟩
  -- As `Φ_n` is irreducible over `ℚ`, it is the minimal polynomial of `ζ`, so it divides every
  -- polynomial vanishing at `ζ`; as it is separable, `Φ_n′(ζ)` is a unit.
  have hmin := minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hpos) hζ
    (cyclotomic.monic n ℚ)
  have hd := isUnit_aeval_of_isCoprime hζ (separable_cyclotomic n ℚ)
  refine ⟨taylorAt_singleton_injective hζ (fun p hp ↦ ?_) hd.mem_nonZeroDivisors,
    taylorAt_singleton_surjective hζ hd hgen⟩
  rw [hmin]
  exact minpoly.dvd ℚ ζ hp

end CycloCompletion

end TauCeti
