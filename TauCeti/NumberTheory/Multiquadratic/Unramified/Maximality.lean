/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Ramification
public import TauCeti.NumberTheory.Multiquadratic.Unramified.Basic
public import TauCeti.NumberTheory.Multiquadratic.Unramified.Subfields
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Subfactorization
import TauCeti.NumberTheory.NumberField.ExistsRamified
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximality of the candidate genus field

Let $`d` be a squarefree integer, let $`M / \mathbb{Q}` be an abelian number field extension, and
let $`y \in M` be a square root of $`d` generating the subfield $`F = \mathbb{Q}(\sqrt{d})` of $`M`.
(When $`d = 1` the subfield is $`\mathbb{Q}` and an extension unramified over it is $`\mathbb{Q}`
itself, which embeds trivially.) If $`M / F` is unramified at every finite prime, then $`M` embeds
over $`\mathbb{Q}` into the candidate genus field
{name (full := TauCeti.Multiquadratic.candidateGenusField)}`candidateGenusField` applied to $`hd`.
Since that field is itself such an extension — it is abelian over $`\mathbb{Q}`, contains a square
root of $`d`, and is unramified over $`\mathbb{Q}(\sqrt{d})` at every finite prime — this makes it
the _largest_ one, which is the maximality half of the genus-field characterisation.

The proof combines three inputs, one field-theoretic and two arithmetic.

* {name (full := TauCeti.Multiquadratic.exists_squarefree_root_adjoin_range_eq_top_of_isUnramifiedIn_over_quadratic)}`exists_squarefree_root_adjoin_range_eq_top_of_isUnramifiedIn_over_quadratic`
  presents $`M` as $`\mathbb{Q}(\sqrt{a}_1, \ldots, \sqrt{a}_n)` for square-class independent
  squarefree integers $`a_i`.
* {name (full := TauCeti.Multiquadratic.dvd_fundamentalDiscriminant_base_of_dvd_subfield)}`dvd_fundamentalDiscriminant_base_of_dvd_subfield`
  and
  {name (full := TauCeti.Multiquadratic.not_dvd_fundamentalDiscriminant_mul_of_dvd_subfield)}`not_dvd_fundamentalDiscriminant_mul_of_dvd_subfield`
  constrain each $`a_i`: every prime ramifying in $`\mathbb{Q}(\sqrt{a}_i)` ramifies in
  $`\mathbb{Q}(\sqrt{d})`, and none of them ramifies in $`\mathbb{Q}(\sqrt{a_i d})`.
* {name (full := TauCeti.Multiquadratic.subset_of_forall_prime_dvd_fundamentalDiscriminant)}`subset_of_forall_prime_dvd_fundamentalDiscriminant`
  turns those two constraints into the statement that the prime-discriminant factorization of
  {forward_lean (ns := TauCeti.Multiquadratic)}`fundamentalDiscriminant aᵢ` is a _subset_ of the
  chosen factorization
  {name (full := TauCeti.Multiquadratic.genusPrimeDiscriminants)}`genusPrimeDiscriminants` applied
  to $`hd`, whence $`\sqrt{a}_i` lies in the compositum.

An $`a_i` in the square class of $`d` is not covered by the second constraint — there
$`\mathbb{Q}(\sqrt{a_i d}) = \mathbb{Q}` — and is handled separately, by scaling the square root of
$`d` that the candidate genus field already contains.

Once every generator has a square root inside
{name (full := TauCeti.Multiquadratic.candidateGenusField)}`candidateGenusField` applied to $`hd`,
any embedding of $`M` into $`\mathbb{C}` over $`\mathbb{Q}` sends the generators to $`\pm` those
square roots, hence lands inside the candidate genus field; comparing degrees gives
$`[M : \mathbb{Q}] \le 2^t` with $`t` the number of primes ramifying in $`\mathbb{Q}(\sqrt{d})`.

This is the classical maximality argument for the genus field; see D. A. Cox, *Primes of the Form
x² + ny²*, §6.A, and F. Lemmermeyer, _Reciprocity Laws: From Euler to Eisenstein_, §2.2.

## Main results

In the namespace TauCeti.Multiquadratic:

* {forward (full := TauCeti.Multiquadratic.exists_mem_candidateGenusField_sq_eq_intCast)}`exists_mem_candidateGenusField_sq_eq_intCast`:
  a square root $`\sqrt{a}` in such an $`M` of an integer $`a` has a counterpart inside the
  candidate genus field.
* {forward (full := TauCeti.Multiquadratic.nonempty_algHom_candidateGenusField)}`nonempty_algHom_candidateGenusField`:
  $`M` embeds over $`\mathbb{Q}` into the candidate genus field.
* {forward (full := TauCeti.Multiquadratic.finrank_le_finrank_candidateGenusField)}`finrank_le_finrank_candidateGenusField`:
  hence $`[M : \mathbb{Q}] \le [K_{\mathrm{gen}} : \mathbb{Q}]`, and
  {forward (full := TauCeti.Multiquadratic.finrank_le_two_pow_card_genusPrimeDiscriminants)}`finrank_le_two_pow_card_genusPrimeDiscriminants`
  reads that bound off as $`2^t`.
* {forward (full := TauCeti.Multiquadratic.nonempty_algEquiv_candidateGenusField)}`nonempty_algEquiv_candidateGenusField`:
  an extension attaining the bound is $`\mathbb{Q}`-isomorphic to the candidate genus field.
* {forward (full := TauCeti.Multiquadratic.exists_isUnramifiedIn_and_finrank_eq_two_pow_card)}`exists_isUnramifiedIn_and_finrank_eq_two_pow_card`:
  when $`d` is not a rational square, the candidate genus field is itself such an extension, so the
  bound is attained and the uniqueness statement is not vacuous.
-/

public section

open IntermediateField NumberField

open scoped NumberField

namespace TauCeti.Multiquadratic

/-- *A subset of the chosen prime discriminants generates a square root inside the candidate genus
field.* If the prime discriminants in {lean}`u ⊆ genusPrimeDiscriminants hd` have product
{lean}`fundamentalDiscriminant a`, then {lean}`candidateGenusField hd` contains an element squaring
to {lean}`a`. -/
theorem exists_mem_candidateGenusField_sq_eq_intCast_of_subset {d a : ℤ} (hd : Squarefree d)
    {u : Finset ℤ} (huprod : ∏ P ∈ u, P = fundamentalDiscriminant a)
    (hsub : u ⊆ genusPrimeDiscriminants hd) :
    ∃ z ∈ candidateGenusField hd, z ^ 2 = ((a : ℤ) : ℂ) := by
  obtain ⟨z, hzmem, hz⟩ := exists_mem_adjoin_sq_eq_of_prod_primeDiscriminant_eq huprod
    (L := ℂ) (fun P => genusFieldRoot hd ⟨P.val, hsub P.property⟩) fun P => by simp
  refine ⟨z, adjoin_le_iff.mpr ?_ hzmem, ?_⟩
  · rintro _ ⟨P, rfl⟩
    exact genusFieldRoot_mem_candidateGenusField hd _
  · rw [hz]; simp

variable {M : Type*} [Field M] [NumberField M]

private theorem finrank_adjoin_sq_eq_intCast {d : ℤ}
    (hnsqd : ¬ IsSquare ((d : ℤ) : ℚ)) {y : M} (hy : y ^ 2 = algebraMap ℤ M d) :
    Module.finrank ℚ (adjoin ℚ {y} : IntermediateField ℚ M) = 2 :=
  TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare
    (by rw [hy, IsScalarTower.algebraMap_apply ℤ ℚ M]; norm_num) hnsqd

section IsGalois

variable [IsGalois ℚ M]

/-- The squarefree case of {forward}`exists_mem_candidateGenusField_sq_eq_intCast`. -/
private theorem exists_mem_candidateGenusField_sq_eq_intCast_of_squarefree {d a : ℤ}
    (hd : Squarefree d) (hsfa : Squarefree a)
    {x y : M} (hx : x ^ 2 = algebraMap ℤ M a) (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q) :
    ∃ z ∈ candidateGenusField hd, z ^ 2 = ((a : ℤ) : ℂ) := by
  by_cases hsqd : IsSquare ((d : ℤ) : ℚ)
  · -- `ℚ(y) = ℚ`, so `M` is unramified over `ℚ` and is `ℚ` itself: `x` is rational.
    have hF : Module.finrank ℚ (adjoin ℚ {y} : IntermediateField ℚ M) = 1 :=
      finrank_adjoin_simple_eq_one_iff.mpr <| adjoin_simple_eq_bot_iff.mp <|
        (IntermediateField.adjoin_simple_eq_bot_iff_isSquare
          (by rw [hy, IsScalarTower.algebraMap_apply ℤ ℚ M]; norm_num)).mpr hsqd
    obtain ⟨q, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn hF hunr)).2 x
    have hq : q ^ 2 = ((a : ℤ) : ℚ) := (algebraMap ℚ M).injective <| by
      rw [map_pow, hx, IsScalarTower.algebraMap_apply ℤ ℚ M]
      norm_num
    exact ⟨algebraMap ℚ ℂ q, IntermediateField.algebraMap_mem _ _, by rw [← map_pow, hq]; simp⟩
  have hdQ : ((d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
  by_cases hsq : IsSquare (((a * d : ℤ)) : ℚ)
  · -- `a` and `d` are in the same square class: rescale the square root of `d`.
    obtain ⟨r, hr⟩ := hsq
    obtain ⟨w, hwmem, hw⟩ := exists_mem_candidateGenusField_sq_eq hd
    have hkey : (r / ((d : ℤ) : ℚ)) ^ 2 * ((d : ℤ) : ℚ) = ((a : ℤ) : ℚ) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hdQ)]
      push_cast at hr ⊢
      linear_combination (-(d : ℚ)) * hr
    refine ⟨algebraMap ℚ ℂ (r / ((d : ℤ) : ℚ)) * w,
      mul_mem (IntermediateField.algebraMap_mem _ _) hwmem, ?_⟩
    rw [mul_pow, hw, ← map_pow, ← map_mul, hkey]
    simp
  · -- Otherwise the two ramification constraints apply, and cut `u` down to a subset.
    obtain ⟨e, c, hec, hsfc⟩ := exists_sq_mul_squarefree (a * d)
    have had := mul_ne_zero hsfa.ne_zero hd.ne_zero
    have he := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul (hec.trans_ne had))
    have hce : a * d = c * e ^ 2 := by rw [← hec, mul_comm]
    obtain ⟨u, hu, hue, huprod⟩ :=
      (isFundamentalDiscr_fundamentalDiscriminant hsfa).exists_finset_primeDiscriminant
    obtain ⟨hs, hse, hsprod⟩ := genusPrimeDiscriminants_spec hd
    refine exists_mem_candidateGenusField_sq_eq_intCast_of_subset hd huprod
      (subset_of_forall_prime_dvd_fundamentalDiscriminant hs hse hsprod hu hue huprod hce
        (fun p hp hpa =>
          dvd_fundamentalDiscriminant_base_of_dvd_subfield hsfa hd hx hy hunr hp hpa)
        fun h2 => ?_)
    have hdeg := finrank_adjoin_sq_eq_intCast hsqd hy
    have h := not_dvd_fundamentalDiscriminant_mul_of_dvd_subfield hsfa hsfc hx hy hdeg hunr he hce
      (p := 2) Nat.prime_two (by exact_mod_cast h2)
    exact_mod_cast h

/-- *A square root of an integer in an unramified Galois extension lies in the candidate genus
field.* Let $`M / \mathbb{Q}` be Galois, let $`y \in M` be a square root of a squarefree integer
{lean}`d`, and assume {lean}`M` is unramified over the subfield $`\mathbb{Q}(y)` it generates (which
is $`\mathbb{Q}` when $`d = 1`) at every finite prime. Then for every integer {lean}`a` with a
square root in {lean}`M`, the candidate genus field {lean}`candidateGenusField hd` contains an
element squaring to {lean}`a`.

This is the arithmetic core of maximality. -/
theorem exists_mem_candidateGenusField_sq_eq_intCast {d a : ℤ} (hd : Squarefree d)
    {x y : M} (hx : x ^ 2 = algebraMap ℤ M a) (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q) :
    ∃ z ∈ candidateGenusField hd, z ^ 2 = ((a : ℤ) : ℂ) := by
  by_cases ha : a = 0
  · exact ⟨0, zero_mem _, by simp [ha]⟩
  obtain ⟨e, c, hec, hsfc⟩ := exists_sq_mul_squarefree a
  have he := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul (hec.trans_ne ha))
  have hce : a = c * e ^ 2 := by rw [← hec, mul_comm]
  have he' : (e : M) ≠ 0 := Int.cast_ne_zero.mpr he
  have hxe : (x / e) ^ 2 = algebraMap ℤ M c := by
    rw [div_pow, hx, hce]
    simp only [map_mul, map_pow, eq_intCast]
    field_simp
  obtain ⟨z, hz, hzsq⟩ :=
    exists_mem_candidateGenusField_sq_eq_intCast_of_squarefree hd hsfc hxe hy hunr
  refine ⟨e * z, mul_mem (IntermediateField.intCast_mem _ _) hz, ?_⟩
  rw [mul_pow, hzsq, hce]
  push_cast
  ring

end IsGalois

section IsAbelianGalois

variable [IsAbelianGalois ℚ M]

/-- *Maximality of the candidate genus field.* Let $`M / \mathbb{Q}` be an abelian number-field
extension containing a square root {lean}`y` of a squarefree integer {lean}`d`, and suppose
{lean}`M` is unramified over the subfield $`\mathbb{Q}(y)` it generates (which is $`\mathbb{Q}` when
$`d = 1`) at every finite prime. Then {lean}`M` admits a $`\mathbb{Q}`-embedding into
{lean}`candidateGenusField hd`.

Together with the facts that {lean}`candidateGenusField hd` is itself abelian over $`\mathbb{Q}`,
contains a square root of {lean}`d`, and is unramified over $`\mathbb{Q}(\sqrt{d})` at every finite
prime, this says it is the largest such extension — the maximality half of the genus-field
characterisation. -/
theorem nonempty_algHom_candidateGenusField {d : ℤ} (hd : Squarefree d)
    {y : M} (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q) :
    Nonempty (M →ₐ[ℚ] candidateGenusField hd) := by
  by_cases hsq : IsSquare ((d : ℤ) : ℚ)
  · -- A rational square generates only `ℚ`, so `M` is unramified over `ℚ` and is `ℚ` itself.
    have hF : Module.finrank ℚ (adjoin ℚ {y} : IntermediateField ℚ M) = 1 :=
      finrank_adjoin_simple_eq_one_iff.mpr <| adjoin_simple_eq_bot_iff.mp <|
        (IntermediateField.adjoin_simple_eq_bot_iff_isSquare
          (by rw [hy, IsScalarTower.algebraMap_apply ℤ ℚ M]; norm_num)).mpr hsq
    have h1 := finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn hF hunr
    exact ⟨(Algebra.ofId ℚ (candidateGenusField hd)).comp
      (AlgEquiv.ofBijective (Algebra.ofId ℚ M)
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1)).symm.toAlgHom⟩
  have hdeg := finrank_adjoin_sq_eq_intCast hsq hy
  obtain ⟨n, a, root, _, hroot, _, htop, -⟩ :=
    exists_squarefree_root_adjoin_range_eq_top_of_isUnramifiedIn_over_quadratic
      (adjoin ℚ {y} : IntermediateField ℚ M) hdeg hunr
  have key : ∀ i, ∃ z ∈ candidateGenusField hd, z ^ 2 = ((a i : ℤ) : ℂ) := fun i => by
    have hxi : root i ^ 2 = algebraMap ℤ M (a i) := by
      rw [hroot i, IsScalarTower.algebraMap_apply ℤ ℚ M]
      norm_num
    exact exists_mem_candidateGenusField_sq_eq_intCast hd hxi hy hunr
  choose z hzmem hzsq using key
  set φ : M →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hle : adjoin ℚ (Set.range root) ≤ (candidateGenusField hd).comap φ := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hsqeq : φ (root i) ^ 2 = z i ^ 2 := by
      rw [← map_pow, hroot i, AlgHom.commutes, hzsq i]
      simp
    apply (Subalgebra.mem_comap (candidateGenusField hd).toSubalgebra φ (root i)).mpr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqeq with h | h
    · rw [h]; exact hzmem i
    · rw [h]; exact neg_mem (hzmem i)
  refine ⟨φ.codRestrict (candidateGenusField hd).toSubalgebra fun m => ?_⟩
  exact hle (by rw [htop]; exact IntermediateField.mem_top)

/-- *The degree bound from maximality.* Under the hypotheses of
{name}`nonempty_algHom_candidateGenusField`, the degree of {lean}`M` over $`\mathbb{Q}` is at most
the degree of the candidate genus field. -/
theorem finrank_le_finrank_candidateGenusField {d : ℤ} (hd : Squarefree d)
    {y : M} (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q) :
    Module.finrank ℚ M ≤ Module.finrank ℚ (candidateGenusField hd) := by
  obtain ⟨φ⟩ := nonempty_algHom_candidateGenusField hd hy hunr
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap)
    fun _ _ h => φ.toRingHom.injective h

/-- *$`[M : \mathbb{Q}] \le 2^t`.* An abelian extension of $`\mathbb{Q}` that is unramified at every
finite prime over the subfield $`\mathbb{Q}(\sqrt{d})` generated by a square root of {lean}`d`
(which is $`\mathbb{Q}` when $`d = 1`) has degree at most $`2^t`, where $`t` is the number of prime
discriminants dividing {lean}`fundamentalDiscriminant d`. For $`d \ne 1` this is, by
{name (scope := "TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.RamifiedPrimes")}`TauCeti.Multiquadratic.card_genusPrimeDiscriminants_eq_ncard_ramifiedPrimes`,
the number of rational primes ramifying in $`\mathbb{Q}(\sqrt{d})`; for $`d = 1`,
{name}`genusPrimeDiscriminants_eq_empty_iff` gives $`t = 0`. The bound is attained by the candidate
genus field itself. -/
theorem finrank_le_two_pow_card_genusPrimeDiscriminants {d : ℤ} (hd : Squarefree d)
    {y : M} (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q) :
    Module.finrank ℚ M ≤ 2 ^ (genusPrimeDiscriminants hd).card :=
  (finrank_le_finrank_candidateGenusField hd hy hunr).trans
    (finrank_candidateGenusField hd).le

/-- *Uniqueness at the maximal degree.* An abelian extension of $`\mathbb{Q}` that is unramified at
every finite prime over the subfield $`\mathbb{Q}(\sqrt{d})` generated by a square root of {lean}`d`
(which is $`\mathbb{Q}` when $`d = 1`) and attains the maximal degree $`2^t` is
$`\mathbb{Q}`-isomorphic to the candidate genus field: the embedding of
{name}`nonempty_algHom_candidateGenusField` is then forced to be onto. -/
theorem nonempty_algEquiv_candidateGenusField {d : ℤ} (hd : Squarefree d)
    {y : M} (hy : y ^ 2 = algebraMap ℤ M d)
    (hunr : ∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ M)), q.IsPrime → q ≠ ⊥ →
      Algebra.IsUnramifiedIn (𝓞 M) q)
    (hfr : Module.finrank ℚ M = 2 ^ (genusPrimeDiscriminants hd).card) :
    Nonempty (M ≃ₐ[ℚ] candidateGenusField hd) := by
  obtain ⟨φ⟩ := nonempty_algHom_candidateGenusField hd hy hunr
  have hrank : Module.finrank ℚ M = Module.finrank ℚ (candidateGenusField hd) := by
    rw [hfr, finrank_candidateGenusField hd]
  exact ⟨φ.algEquivOfFinrankEq hrank⟩

end IsAbelianGalois

/-- *The maximality bound is attained.* For {lean}`d` not a rational square, the candidate genus
field of $`\mathbb{Q}(\sqrt{d})` is itself an abelian extension of $`\mathbb{Q}` of the kind the
bound governs: its chosen square root of {lean}`d` generates a quadratic subfield over which it is
unramified at every finite prime, and its degree over $`\mathbb{Q}` is exactly $`2^t`. So the bound
{name}`finrank_le_two_pow_card_genusPrimeDiscriminants` is sharp, and
{name}`nonempty_algEquiv_candidateGenusField` applies to a nonempty class of extensions. -/
theorem exists_isUnramifiedIn_and_finrank_eq_two_pow_card {d : ℤ} (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    ∃ y : candidateGenusField hd,
      y ^ 2 = algebraMap ℤ (candidateGenusField hd) d ∧
        Module.finrank ℚ (adjoin ℚ {y} : IntermediateField ℚ (candidateGenusField hd)) = 2 ∧
        (∀ q : Ideal (𝓞 (adjoin ℚ {y} : IntermediateField ℚ (candidateGenusField hd))),
            q.IsPrime → q ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 (candidateGenusField hd)) q) ∧
        Module.finrank ℚ (candidateGenusField hd) = 2 ^ (genusPrimeDiscriminants hd).card := by
  refine ⟨candidateGenusFieldBaseRoot hd, ?_, ?_, ?_, finrank_candidateGenusField hd⟩
  · rw [candidateGenusFieldBaseRoot_sq hd, IsScalarTower.algebraMap_apply ℤ ℚ]
    norm_num
  · rw [← candidateGenusFieldBase_def hd]
    exact finrank_candidateGenusFieldBase hd hnsq
  · rw [← candidateGenusFieldBase_def hd]
    exact fun q _ _ => isUnramifiedIn_candidateGenusField hd q

end TauCeti.Multiquadratic
