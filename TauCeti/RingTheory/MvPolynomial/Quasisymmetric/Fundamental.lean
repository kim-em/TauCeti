/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental quasisymmetric polynomials

For a composition $`\alpha` of $`n` and a finite linearly ordered alphabet $`\sigma`, the
*fundamental quasisymmetric polynomial* $`F_{\alpha}` is the sum of the monomial quasisymmetric
polynomials $`M_{\beta}` over the compositions $`\beta` of $`n` that refine $`\alpha`, that is,
whose set of partial sums contains that of $`\alpha` ({forward}`TauCeti.fundamentalQuasisymmetric`).

It has a second description, as a sum of monomials $`x_{f 0} \cdots x_{f (n-1)}`, one for each
weakly increasing word {forward_lean}`(f : Fin n → σ)` that strictly increases at every interior
partial sum of $`\alpha`: $`f(i) < f(k)` whenever $`k = i + 1`, with $`0 < k < n`, is a partial sum
$`a_0 + \cdots + a_j` of $`\alpha` ({forward}`TauCeti.fundamentalQuasisymmetric_eq_sum_prod_X`).
Indexing $`F` by a set $`D` of zero-indexed descent positions instead, the words are those with
$`f(i) < f(i + 1)` for every $`i \in D`; this is $`F_{\alpha}` for the composition
$`\alpha` = {name}`Composition.ofDescentSet` $`n` $`D`
({forward}`TauCeti.fundamentalQuasisymmetric_ofDescentSet`). The
two descriptions are matched by cutting a weakly increasing word into its maximal constant runs
({name}`TauCeti.ascentComposition`): the run lengths form a composition $`\beta`, the run values are
a strictly increasing map {forward_lean}`Fin (β : Composition n).length → σ`
({name}`TauCeti.monomialQuasisymmetric_eq_sum_prod_X`), and $`\beta` refines $`\alpha` exactly when
the word strictly increases at every interior partial sum of $`\alpha`.

The fundamental quasisymmetric polynomials are quasisymmetric and homogeneous of degree $`n`, and
they are compatible with discarding letters, so that the $`F_{\alpha}` in the alphabets
{forward_lean}`Fin d` form compatible families, the fundamental quasisymmetric functions. Over a
commutative ring the expansion inverts by inclusion–exclusion on the sets of partial sums
({name}`Composition.sum_neg_one_pow_length_sub_length`):
$`M_{\alpha} = \sum_{\beta} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)} F_{\beta}` over the
$`\beta` refining $`\alpha`
({forward}`TauCeti.monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric`). Like $`M_{\alpha}`,
$`F_{\alpha}` vanishes when $`\alpha` has more parts than the alphabet has letters, and
$`F_{\alpha} = 1` for the composition of $`0`. Reversing the order of the alphabet turns
$`F_{\alpha}` into $`F_{\alpha^r}` for the reversed composition $`\alpha^r`
({forward}`TauCeti.rename_fundamentalQuasisymmetric_of_strictAnti`). For the composition $`(n)` the
word condition is empty, so that $`F_n` is the complete homogeneous symmetric polynomial $`h_n`, and
for the composition $`(1, \ldots, 1)` it asks the word to be strictly increasing, so that
$`F_{1, \ldots, 1}` is the elementary symmetric polynomial $`e_n`.

The $`F_{\alpha}` are the quasisymmetric functions in which Gessel's expansion of skew Schur
functions over standard tableaux and the fundamental theorem of $`P`-partitions are stated.

## Main definitions

* {forward}`TauCeti.fundamentalQuasisymmetric` σ R α: the fundamental quasisymmetric polynomial
  $`F_{\alpha}`.

## Main results

* {forward}`TauCeti.fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric`:
  $`F_{\alpha} = \sum M_{\beta}` over the $`\beta` refining $`\alpha`.
* {forward}`TauCeti.fundamentalQuasisymmetric_eq_sum_prod_X`: $`F_{\alpha}` is the sum of the
  monomials of the weakly increasing words that strictly increase at the interior partial sums of
  $`\alpha`.
* {forward}`TauCeti.fundamentalQuasisymmetric_ofDescentSet`: the same description for the
  composition {forward_lean}`Composition.ofDescentSet n D` of a set $`D` of descent positions, $`F`
  indexed by a descent set.
* {forward}`TauCeti.monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric`: the inverse expansion
  of $`M_{\alpha}` in the $`F_{\beta}`.
* {forward}`TauCeti.fundamentalQuasisymmetric_single` and
  {forward}`TauCeti.fundamentalQuasisymmetric_ones`: $`F_n = h_n` and $`F_{1, \ldots, 1} = e_n`.
* {forward}`TauCeti.isQuasisymmetric_fundamentalQuasisymmetric`,
  {forward}`TauCeti.isHomogeneous_fundamentalQuasisymmetric`,
  {forward}`TauCeti.killCompl_fundamentalQuasisymmetric` and
  {forward}`TauCeti.aeval_snoc_zero_fundamentalQuasisymmetric`.
* {forward}`TauCeti.rename_fundamentalQuasisymmetric_of_strictAnti`: reversing the order of the
  alphabet turns $`F_{\alpha}` into $`F_{\alpha^r}`.
* {forward}`TauCeti.fundamentalQuasisymmetric_eq_zero_of_card_lt` and
  {forward}`TauCeti.fundamentalQuasisymmetric_zero`: $`F_{\alpha}` vanishes when $`\alpha` has more
  parts than there are letters, and the composition of $`0` gives $`1`.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Definition 5.2.4 and
  Proposition 5.2.8.
-/

public section

namespace TauCeti

open Finset Finsupp MvPolynomial

variable (σ R : Type*) [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- The *fundamental quasisymmetric polynomial* $`F_{\alpha}` of a composition {lean}`α` of
{lean}`n`: the sum of the monomial quasisymmetric polynomials $`M_{\beta}` over the compositions
$`\beta` of {lean}`n` refining {lean}`α`, that is, whose boundaries (partial sums) contain those of
{lean}`α`. -/
noncomputable def fundamentalQuasisymmetric (α : Composition n) : MvPolynomial σ R :=
  ∑ β with α.boundaries ⊆ β.boundaries, monomialQuasisymmetric σ R β

/-- $`F_{\alpha}` is the sum of the $`M_{\beta}` over the compositions $`\beta` refining {lean}`α`.
-/
theorem fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric (α : Composition n) :
    fundamentalQuasisymmetric σ R α =
      ∑ β with α.boundaries ⊆ β.boundaries, monomialQuasisymmetric σ R β :=
  (rfl)

variable {σ R}

open Classical in
/-- *The monomial description of $`F_{\alpha}`*: $`F_{\alpha}` is the sum of the monomials
$`x_{f 0} \cdots x_{f (n-1)}` over the weakly increasing words {forward_lean}`(f : Fin n → σ)` with
$`f(i) < f(k)` whenever $`k = i + 1` is a boundary of {lean}`α`, that is, an interior partial sum of
its parts. -/
theorem fundamentalQuasisymmetric_eq_sum_prod_X (α : Composition n) :
    fundamentalQuasisymmetric σ R α =
      ∑ f with Monotone f ∧
          ∀ i k : Fin n, (k : ℕ) = i + 1 → k.castSucc ∈ α.boundaries → f i < f k,
        ∏ i, X (f i) := by
  -- The ascent compositions of these words are exactly the compositions refining `α`.
  rw [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric,
    sum_monomialQuasisymmetric_eq_sum_prod_X]
  exact sum_congr (filter_congr fun f _ =>
    and_congr_right fun _ => boundaries_subset_boundaries_ascentComposition_iff) fun _ _ => rfl

open Classical in
/-- *$`F` indexed by a descent set*: for a set {lean}`D` of zero-indexed descent positions, the
fundamental quasisymmetric polynomial of the composition {lean}`Composition.ofDescentSet n D` is the
sum of the monomials $`x_{f 0} \cdots x_{f (n-1)}` over the weakly increasing words
{forward_lean}`(f : Fin n → σ)` with $`f(i) < f(i + 1)` whenever $`i \in D`. -/
theorem fundamentalQuasisymmetric_ofDescentSet (D : Finset ℕ) :
    fundamentalQuasisymmetric σ R (Composition.ofDescentSet n D) =
      ∑ f with Monotone f ∧ ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j,
        ∏ i, X (f i) := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X]
  refine sum_congr (filter_congr fun f _ => and_congr_right fun _ => ?_) fun _ _ => rfl
  exact ⟨fun h i j hi hij =>
      h i j hij ((Composition.castSucc_mem_boundaries_ofDescentSet hij).mpr hi),
    fun h i j hij hj => h i j ((Composition.castSucc_mem_boundaries_ofDescentSet hij).mp hj) hij⟩

/-- $`F_{\alpha}` is quasisymmetric. -/
theorem isQuasisymmetric_fundamentalQuasisymmetric (α : Composition n) :
    (fundamentalQuasisymmetric σ R α).IsQuasisymmetric :=
  (mem_quasisymmetricSubalgebra _).mp <| Subalgebra.sum_mem _ fun β _ =>
    (mem_quasisymmetricSubalgebra _).mpr (isQuasisymmetric_monomialQuasisymmetric β)

/-- $`F_{\alpha}` is homogeneous of degree {lean}`n`, the sum of the parts of {lean}`α`. -/
theorem isHomogeneous_fundamentalQuasisymmetric (α : Composition n) :
    (fundamentalQuasisymmetric σ R α).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomialQuasisymmetric β

/-- $`F_{\alpha}` vanishes when {lean}`α` has more parts than the alphabet has letters: so does
every $`M_{\beta}` with $`\beta` refining {lean}`α`, since $`\beta` has at least as many parts as
{lean}`α`. -/
theorem fundamentalQuasisymmetric_eq_zero_of_card_lt (α : Composition n)
    (h : Fintype.card σ < α.length) : fundamentalQuasisymmetric σ R α = 0 := by
  refine sum_eq_zero fun β hβ => monomialQuasisymmetric_eq_zero_of_card_lt β ?_
  have hcard := card_le_card (mem_filter.mp hβ).2
  rw [α.card_boundaries_eq_succ_length, β.card_boundaries_eq_succ_length] at hcard
  omega

open Classical in
/-- The fundamental quasisymmetric polynomial of the composition of $`0` is $`1`. -/
@[simp]
theorem fundamentalQuasisymmetric_zero (α : Composition 0) :
    fundamentalQuasisymmetric σ R α = 1 := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X]
  simp [Subsingleton.monotone]

/-- *Discarding letters preserves $`F_{\alpha}`*: for a strictly increasing map of finite alphabets
$`f : \tau \to \sigma`, discarding the letters outside the range of {lean}`f`, and renaming
$`x_{f j}` to $`x_j`, turns $`F_{\alpha}` over {lean}`σ` into $`F_{\alpha}` over {lean}`τ`. -/
theorem killCompl_fundamentalQuasisymmetric {τ : Type*} [Fintype τ] [LinearOrder τ] {f : τ → σ}
    (hf : StrictMono f) (α : Composition n) :
    killCompl hf.injective (fundamentalQuasisymmetric σ R α) = fundamentalQuasisymmetric τ R α := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    killCompl_monomialQuasisymmetric hf]

/-- *Setting the last variable to zero preserves $`F_{\alpha}`*: evaluating $`F_{\alpha}` in
$`d + 1` variables at $`x_0, \ldots, x_{d-1}, 0` gives $`F_{\alpha}` in {lean}`d` variables. -/
@[simp]
theorem aeval_snoc_zero_fundamentalQuasisymmetric (d : ℕ) (α : Composition n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (fundamentalQuasisymmetric (Fin (d + 1)) R α) =
      fundamentalQuasisymmetric (Fin d) R α := by
  rw [aeval_snoc_X_zero_eq_killCompl]
  exact killCompl_fundamentalQuasisymmetric Fin.strictMono_castSucc α

/-- Changing the coefficients along a ring homomorphism fixes $`F_{\alpha}`. -/
@[simp]
theorem map_fundamentalQuasisymmetric {S : Type*} [CommSemiring S] (f : R →+* S)
    (α : Composition n) :
    map f (fundamentalQuasisymmetric σ R α) = fundamentalQuasisymmetric σ S α := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    map_monomialQuasisymmetric]

/-- *Reversing the alphabet reverses $`F_{\alpha}`*: for a strictly antitone surjection
$`f : \sigma \to \tau` of finite linearly ordered alphabets, such as {name}`Fin.rev`, renaming
$`x_a` to $`x_{f a}` turns $`F_{\alpha}` over {lean}`σ` into $`F_{\alpha^r}` over {lean}`τ`, for the
reversed composition $`\alpha^r`. -/
theorem rename_fundamentalQuasisymmetric_of_strictAnti {τ : Type*} [Fintype τ] [LinearOrder τ]
    {f : σ → τ} (hf : StrictAnti f) (hf' : Function.Surjective f) (α : Composition n) :
    rename f (fundamentalQuasisymmetric σ R α) = fundamentalQuasisymmetric τ R α.reverse := by
  simp only [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, map_sum,
    rename_monomialQuasisymmetric_of_strictAnti hf hf']
  -- The compositions refining `αʳ` are the reverses of those refining `α`.
  exact sum_equiv Composition.reverse_involutive.toPerm (by simp) (by simp)

/-! ### The compositions $`(1, \ldots, 1)` and $`(n)` -/

open Classical in
/-- *$`F_{1, \ldots, 1}` is the elementary symmetric polynomial $`e_n`*: every position is a
boundary of $`(1, \ldots, 1)`, so the words of $`F_{1, \ldots, 1}` are the strictly increasing ones,
which correspond to the {lean}`n`-element sets of letters. -/
@[simp]
theorem fundamentalQuasisymmetric_ones (n : ℕ) :
    fundamentalQuasisymmetric σ R (Composition.ones n) = esymm σ R n := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X, esymm_eq_sum_strictMono]
  refine sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl
  simp only [Composition.boundaries_ones, mem_univ, forall_const]
  refine ⟨fun ⟨_, h⟩ => ?_, fun hf => ⟨hf.monotone, fun i k hik => hf (Fin.lt_def.mpr (by omega))⟩⟩
  -- A word that strictly ascends at every step is strictly increasing.
  cases n with
  | zero => exact Subsingleton.strictMono f
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ (by simp)

open Classical in
/-- *$`F_n` is the complete homogeneous symmetric polynomial $`h_n`*: the composition $`(n)` has no
interior boundaries, so the words of $`F_n` are all the weakly increasing ones, which correspond to
the multisets of {lean}`n` letters. -/
@[simp]
theorem fundamentalQuasisymmetric_single (h : 0 < n) :
    fundamentalQuasisymmetric σ R (Composition.single n h) = hsymm σ R n := by
  rw [fundamentalQuasisymmetric_eq_sum_prod_X, hsymm_eq_sum_monotone]
  refine sum_congr (filter_congr fun f _ => ⟨And.left, fun hf => ⟨hf, fun i k hik hk => ?_⟩⟩)
    fun _ _ => rfl
  -- The only boundaries of `(n)` are its endpoints, which are not of the form `i + 1` in `Fin n`.
  simp only [Composition.boundaries_single, mem_insert, mem_singleton, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_zero, Fin.val_last] at hk
  have := k.isLt
  omega

/-! ### The inverse expansion -/

/-- *The monomial quasisymmetric polynomials in terms of the fundamental ones*: over a commutative
ring, $`M_{\alpha} = \sum_{\beta} (-1)^{\mathcal{l}(\beta) - \mathcal{l}(\alpha)} F_{\beta}`, the
sum over the compositions $`\beta` refining {lean}`α`. -/
theorem monomialQuasisymmetric_eq_sum_fundamentalQuasisymmetric {R : Type*} [CommRing R]
    (α : Composition n) :
    monomialQuasisymmetric σ R α =
      ∑ β with α.boundaries ⊆ β.boundaries,
        (-1 : ℤ) ^ (β.length - α.length) • fundamentalQuasisymmetric σ R β := by
  simp_rw [fundamentalQuasisymmetric_eq_sum_monomialQuasisymmetric, Finset.smul_sum]
  rw [sum_comm' (t' := univ.filter fun γ : Composition n => α.boundaries ⊆ γ.boundaries)
    (s' := fun γ => univ.filter fun β : Composition n =>
      α.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ γ.boundaries) fun β γ => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h₁, h₂⟩ => ⟨⟨h₁, h₂⟩, h₁.trans h₂⟩, fun ⟨h, _⟩ => h⟩]
  simp_rw [← Finset.sum_smul]
  rw [sum_eq_single_of_mem α (mem_filter.mpr ⟨mem_univ _, Finset.Subset.rfl⟩) fun γ _ hne => by
    rw [Composition.sum_neg_one_pow_length_sub_length, ite_eq_right (Ne.symm hne), zero_smul],
    Composition.sum_neg_one_pow_length_sub_length, ite_eq_left rfl, one_smul]

end TauCeti
